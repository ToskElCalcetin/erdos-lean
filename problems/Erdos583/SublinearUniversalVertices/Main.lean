import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset SimpleGraph
open scoped Classical

namespace Erdos583

def Splits {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (a b : Fin k → V) (w : ∀ i, G.Walk (a i) (b i)),
    (∀ i, (w i).IsPath ∧ 0 < (w i).length) ∧ ∀ e ∈ G.edgeSet, ∃! i, e ∈ (w i).edges

noncomputable def p {V : Type*} (G : SimpleGraph V) : ℕ := sInf {k | Splits G k}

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

theorem uninl {A B : Type*} (l : List (A ⊕ B)) (h : ∀ b, .inr b ∉ l) :
    ∃ l' : List A, l'.map .inl = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    simp only [List.mem_cons, not_or] at h
    obtain ⟨l', rfl⟩ := ih fun b => (h b).2
    rcases x with x | b
    · exact ⟨x :: l', rfl⟩
    · exact absurd rfl (h b).1

def gr (G : SimpleGraph V) (T : Finset V) (q : ℕ) : SimpleGraph (V ⊕ Fin (q + 1)) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr j => u ∈ T ∧ j ≠ Fin.last q
    | .inr j, .inl u => u ∈ T ∧ j ≠ Fin.last q
    | .inr _, .inr _ => False
  symm := ⟨by rintro (u | i) (v | j) <;> simp [G.adj_comm]⟩
  loopless := ⟨by rintro (u | i) <;> simp⟩

variable [Fintype V]

theorem pack (G : SimpleGraph V) (T : Finset V) (hT : ∀ t ∈ T, ∀ v, G.Adj t v ↔ v ≠ t)
    {N P q : ℕ} (hN : #T = N + 1) (hq : q ≤ 1) (hP : Fintype.card V + q = 2 * P + 1)
    {Γ : Type*} [Fintype Γ] (p : Γ → ℕ) (hp : ∑ g, p g = P) (K : ℕ)
    (φ : Γ → {v // v ∉ T} → ℕ) (hφ : ∀ g s, φ g s < K)
    (B : Γ → {v // v ∉ T} → {v // v ∉ T} ⊕ Bool → ℕ)
    (hB : ∀ g s s', B g s (.inl s') ≠ 0 → s' = s ∨ φ g s < φ g s')
    (hr : ∀ g s, ∑ j, B g s j ≤ p g) (hc : ∀ g j, ∑ s, B g s j ≤ p g)
    (hs : ∀ g, p g * Fintype.card {v // v ∉ T} ≤ ∑ s, ∑ j, B g s j + p g * N)
    (hd : ∀ s, ∑ g, ∑ j, B g s j + ∑ g, ∑ s', B g s' (.inl s) + (N + 1) = 2 * P)
    (hw : ∑ g, ∑ b, ∑ s, B g s (.inr b) + (N + 1) * q = 2 * P)
    (ha : ∀ s s', s ≠ s' → ∑ g, (B g s (.inl s') + B g s' (.inl s)) =
      if G.Adj s.1 s'.1 then 1 else 0) : Splits G P := by
  choose σ s1 s2 using fun g => fill (p g) (N + 2) N (B g) (hr g) (hc g) (by simp; omega) (hs g)
  have h1 : ∀ g c s s', σ g c (.inl s) = .inl (.inl s') → s' = s ∨ φ g s < φ g s' :=
    fun g c s s' h => hB g s s' fun h' => by
      rw [← s2, sum_eq_zero_iff] at h'
      simpa [h] using h' c (mem_univ c)
  let f : {v // v ∉ T} → V ⊕ Fin (q + 1) := fun s => .inl s.1
  have hf : f.Injective := fun s s' h => Subtype.ext (Sum.inl_injective h)
  choose M m0 m1 m2 m3 m4 m5 m6 using fun (i : Σ g, Fin (p g)) =>
    chains (σ i.1 i.2) (s1 i.1 i.2) (φ i.1) K (hφ i.1) (h1 i.1 i.2) f hf (.inr 0)
      (fun s => by simp [f])
  have c1 : ∀ g s, ∑ c, ∑ a, (if σ g c (.inr a) = .inl (.inl s) then 1 else 0) +
      ∑ s', B g s' (.inl s) = p g := fun g s => by
    simp only [← s2]
    rw [sum_comm (s := (univ : Finset {v // v ∉ T})), ← sum_add_distrib]
    have : ∀ c, ∑ a, (if σ g c (.inr a) = .inl (.inl s) then 1 else 0) +
        ∑ s', (if σ g c (.inl s') = .inl (.inl s) then 1 else 0) = 1 := fun c => by
      have := (s1 g c).sum_comp fun v => if v = .inl (.inl s) then 1 else 0
      rw [Fintype.sum_sum_type, sum_ite_eq', ite_eq_left (mem_univ _)] at this
      rw [add_comm]; exact this
    rw [sum_congr rfl fun c _ => this c]; simp
  have c2 : ∀ g s, ∑ c, ∑ d, (if σ g c (.inl s) = .inr d then 1 else 0) +
      ∑ j, B g s j = p g := fun g s => by
    simp only [← s2]
    rw [sum_comm (s := (univ : Finset ({v // v ∉ T} ⊕ Bool))), ← sum_add_distrib]
    have : ∀ c, ∑ d, (if σ g c (.inl s) = .inr d then 1 else 0) +
        ∑ j, (if σ g c (.inl s) = .inl j then 1 else 0) = 1 := fun c => by
      have : ∑ v, (if σ g c (.inl s) = v then 1 else 0) = 1 := by simp
      rw [Fintype.sum_sum_type] at this
      rw [add_comm]; exact this
    rw [sum_congr rfl fun c _ => this c]; simp
  have c3 : ∀ g b, ∑ c, ∑ a, (if σ g c (.inr a) = .inl (.inr b) then 1 else 0) +
      ∑ s', B g s' (.inr b) = p g := fun g b => by
    simp only [← s2]
    rw [sum_comm (s := (univ : Finset {v // v ∉ T})), ← sum_add_distrib]
    have : ∀ c, ∑ a, (if σ g c (.inr a) = .inl (.inr b) then 1 else 0) +
        ∑ s', (if σ g c (.inl s') = .inl (.inr b) then 1 else 0) = 1 := fun c => by
      have := (s1 g c).sum_comp fun v => if v = .inl (.inr b) then 1 else 0
      rw [Fintype.sum_sum_type, sum_ite_eq', ite_eq_left (mem_univ _)] at this
      rw [add_comm]; exact this
    rw [sum_congr rfl fun c _ => this c]; simp
  have hcard : Fintype.card (Σ g, Fin (p g)) = P := by simp [hp]
  let R : Finset (V ⊕ Fin (q + 1)) := T.map .inl
  have hR : #R = N + 1 := by rw [card_map, hN]
  have hR1 : ∀ v, .inl v ∈ R ↔ v ∈ T := fun v => by simp [R]
  have hR2 : ∀ j, .inr j ∉ R := fun j => by simp [R]
  have hlast : ∀ j : Fin (q + 1), j ≠ 0 → j = Fin.last q := fun j hj => by
    ext; have := j.2; have : j.1 ≠ 0 := fun h => hj (Fin.ext h); simp; omega
  have hSt : St (gr G T q) (.inr 0) M R := by
    refine ⟨fun i => ?_, ?_, m3, ?_, ?_⟩
    · have := m0 i; rw [Fintype.card_fin] at this; omega
    · rintro i (v | j)
      · by_cases hv : v ∈ T
        · rw [ite_eq_left ((hR1 v).2 hv), m1 i _ (fun s h => s.2 (Sum.inl_injective h ▸ hv)) (by simp)]
        · rw [ite_eq_right (mt (hR1 v).1 hv)]; exact m2 i ⟨v, hv⟩
      · rw [ite_eq_right (hR2 j)]
        by_cases hj : j = 0
        · subst hj; exact (m3 i).le
        · rw [m1 i _ (by simp [f]) (by simpa using hj)]; simp
    · rintro (v | j) hv
      · have hv' : v ∉ T := mt (hR1 v).2 hv
        have h2 : ({t ∈ R | (gr G T q).Adj t (.inl v)} : Finset _) = R := filter_true_of_mem (by
          rintro (t | j) ht
          · exact (hT t ((hR1 t).1 ht) v).2 fun h => hv' (h ▸ (hR1 t).1 ht)
          · exact absurd ht (hR2 j))
        rw [h2, hR, sum_congr rfl fun i _ => m4 i ⟨v, hv'⟩, sum_add_distrib, Fintype.sum_sigma,
          Fintype.sum_sigma]
        have h3 := sum_congr rfl fun g (_ : g ∈ (univ : Finset Γ)) => c1 g ⟨v, hv'⟩
        have h4 := sum_congr rfl fun g (_ : g ∈ (univ : Finset Γ)) => c2 g ⟨v, hv'⟩
        rw [sum_add_distrib, hp] at h3 h4
        have h5 := hd ⟨v, hv'⟩
        simp only at h3 h4 h5 ⊢
        omega
      · by_cases hj : j = 0
        · subst hj
          rw [sum_congr rfl fun i _ => m5 i, Fintype.sum_sigma]
          have h3 := sum_congr rfl fun g (_ : g ∈ (univ : Finset Γ)) =>
            sum_congr rfl fun b (_ : b ∈ (univ : Finset Bool)) => c3 g b
          simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_bool, smul_eq_mul,
            ← mul_sum, hp] at h3
          simp only [sum_comm (s := (univ : Finset (Fin _))) (t := (univ : Finset Bool))] 
          have h4 : #{t ∈ R | (gr G T q).Adj t (.inr 0)} = (N + 1) * q := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hq with rfl | rfl
            · rw [mul_zero, card_eq_zero, filter_eq_empty_iff]
              rintro (t | j) ht h
              · exact h.2 rfl
              · exact h
            · rw [mul_one, ← hR]
              congr 1
              refine filter_true_of_mem ?_
              rintro (t | j) ht
              · exact ⟨(hR1 t).1 ht, by simp [Fin.ext_iff]⟩
              · exact absurd ht (hR2 j)
          rw [h4]
          omega
        · rw [sum_eq_zero fun i _ => ?_, eq_comm, card_eq_zero, filter_eq_empty_iff]
          · rintro (t | j') ht h
            · exact h.2 (hlast j hj)
            · exact h
          · have h3 := tot_en_le (.inr j) (M i)
            rw [m1 i _ (by simp [f]) (by simpa using hj)] at h3
            omega
    · have hz : ∀ (x y) (i), tot (List.count x) (M i) = 0 → tot (ed s(x, y)) (M i) = 0 :=
        fun x y i h => by
          refine Multiset.sum_eq_zero fun a ha => ?_
          obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.1 ha
          by_contra h3
          have h4 := (ed_ne_zero h3).1
          exact (List.count_pos_iff.2 h4).ne' (Multiset.sum_eq_zero_iff.1 h _
            (Multiset.mem_map.2 ⟨l, hl, rfl⟩))
      have hout : ∀ x y, x ≠ .inr 0 → (∀ s, f s ≠ x) →
          ∑ i, tot (ed s(x, y)) (M i) = 0 ∧ ∑ i, tot (ed s(y, x)) (M i) = 0 := fun x y h h' => by
        have : ∑ i, tot (ed s(x, y)) (M i) = 0 := sum_eq_zero fun i _ => hz x y i (m1 i x h' h)
        exact ⟨this, by rw [Sym2.eq_swap]; exact this⟩
      intro x y hx hy
      by_cases h2 : ∃ s, f s = x
      swap
      · push Not at h2
        rw [(hout x y hx h2).1, ite_eq_right]
        rintro ⟨h3, h4, h5⟩
        rcases x with v | j
        · exact h2 ⟨v, mt (hR1 v).2 h4⟩ rfl
        · rcases y with v | j'
          · exact h5 ((hR1 v).2 h3.1)
          · exact h3
      by_cases h3 : ∃ s, f s = y
      swap
      · push Not at h3
        rw [(hout y x hy h3).2, ite_eq_right]
        rintro ⟨h2, h4, h5⟩
        rcases y with v | j
        · exact h3 ⟨v, mt (hR1 v).2 h5⟩ rfl
        · rcases x with v | j'
          · exact h4 ((hR1 v).2 h2.1)
          · exact h2
      obtain ⟨s, rfl⟩ := h2
      obtain ⟨s', rfl⟩ := h3
      simp only [m6]
      by_cases hss : s = s'
      · subst hss; simp
      · simp only [hss, ite_false]
        rw [Fintype.sum_sigma]
        simp only [sum_add_distrib, s2]
        rw [← sum_add_distrib, ha s s' hss]
        congr 1; rw [eq_iff_iff]
        exact ⟨fun h => ⟨h, mt (hR1 _).1 s.2, mt (hR1 _).1 s'.2⟩, fun h => h.1⟩
  obtain ⟨L, l1, l2⟩ := detach (gr G T q) (.inr 0) (by simp [hcard, ← hp] at *; omega) R
    (by rw [← card_pos]; omega) M (by
      rintro (t | j) ht
      · refine ⟨.inr (Fin.last q), hR2 _, ?_⟩
        have ht' := (hR1 t).1 ht
        rintro (v | j)
        · exact (hT t ht' v).trans (by simp)
        · change (t ∈ T ∧ j ≠ Fin.last q) ↔ _
          simp [ht']
      · exact absurd ht (hR2 j)) hSt
  have hin : ∀ i j, .inr j ∉ L i := fun i j => by
    by_cases hj : j = 0
    · subst hj; exact (l1 i).2.2
    refine avoid _ (l1 i).1 (l1 i).2.1 fun x => ?_
    by_cases hx : x = .inr 0
    · subst hx; by_contra h; exact (l1 i).2.2 (ed_ne_zero h).2
    · have h3 := l2 (.inr j) x (by simpa using hj) hx
      rw [ite_eq_right, sum_eq_zero_iff] at h3
      · exact h3 i (mem_univ i)
      · rcases x with v | j'
        · exact fun h => h.2 (hlast j hj)
        · exact fun h => h
  choose l hl using fun i => uninl (L i) (hin i)
  let e : Fin P ≃ Σ g, Fin (p g) := (Fintype.equivFinOfCardEq hcard).symm
  refine splits_of_lists G (fun i => l (e i)) (fun i => ⟨?_, ?_⟩) fun x y => ?_
  · exact List.Nodup.of_map _ (hl (e i) ▸ (l1 (e i)).1)
  · simpa [← hl] using (l1 (e i)).2.1
  · rw [e.sum_comp fun i => ed s(x, y) (l i)]
    refine Eq.trans ?_ (l2 (.inl x) (.inl y) (by simp) (by simp))
    exact sum_congr rfl fun i _ => by
      rw [← hl, ← ed_map Sum.inl Sum.inl_injective]; rfl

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

theorem sizes {Γ : Type*} [Fintype Γ] (F : Γ → ℕ) (D R P Z : ℕ) (h1 : ∀ g, R * D ≤ F g)
    (h2 : Fintype.card Γ * R ≤ P) (h3 : 2 * ∑ g, F g = 2 * (P * D) + Z)
    (h4 : 2 * (Fintype.card Γ * D) ≤ Z) (hD : 0 < D) :
    ∃ p : Γ → ℕ, (∀ g, R ≤ p g ∧ p g * D ≤ F g) ∧ ∑ g, p g = P := by
  have h5 : P ≤ ∑ g, F g / D := by
    by_contra h
    have h6 : ∑ g, F g ≤ ∑ g, (F g / D + 1) * D := sum_le_sum fun g _ => by
      have := Nat.div_add_mod (F g) D; have := Nat.mod_lt (F g) hD; nlinarith
    rw [← sum_mul, sum_add_distrib] at h6
    simp only [sum_const, card_univ, smul_eq_mul, mul_one] at h6
    have h7 : (∑ g, F g / D + 1) * D ≤ P * D := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  obtain ⟨p, h6, h7⟩ := between (fun _ => R) (fun g => F g / D)
    (fun g => (Nat.le_div_iff_mul_le hD).2 (h1 g)) (P - Fintype.card Γ * R) (by simp; omega)
  exact ⟨p, fun g => ⟨(h6 g).1, (Nat.le_div_iff_mul_le hD).1 (h6 g).2⟩, by
    rw [h7]; simp; omega⟩

variable {V : Type*} [Fintype V]

theorem groups (G : SimpleGraph V) (T : Finset V) (hT : ∀ t ∈ T, ∀ v, G.Adj t v ↔ v ≠ t)
    {N P : ℕ} (hN : #T = N + 1) (hP : Fintype.card V / 2 = P) (a : V → ℕ)
    (ha : ∀ v, a v ≤ 3 ∧ a v % 2 = G.degree v % 2 ∧ G.degree v + a v ≤ 2 * P)
    (hs : ∑ v, a v = 2 * P) {M : ℕ} (hM : 0 < M) (K R : ℕ)
    (φ : Fin M → {v // v ∉ T} → ℕ) (hφ : ∀ g s, φ g s < K)
    (E : Fin M → {v // v ∉ T} → {v // v ∉ T} → Prop)
    (e1 : ∀ g s s', E g s s' → φ g s < φ g s')
    (e2 : ∀ s s', ∑ g, ((if E g s s' then 1 else 0) + if E g s' s then 1 else 0) =
      if G.Adj s.1 s'.1 then 1 else 0)
    (h1 : ∀ g s, #{s' | E g s s'} + (2 * P - G.degree s.1 - a s.1) / 2 / M + 4 ≤ R)
    (h2 : ∀ g s, #{s' | E g s' s} + (2 * P - G.degree s.1 - a s.1) / 2 / M + 4 ≤ R)
    (h3 : ∀ g, R * Fintype.card {v // v ∉ T} ≤
      ∑ s : {v // v ∉ T}, (#{s' | E g s s'} + (2 * P - G.degree s.1 - a s.1) / 2 / M) + R * N)
    (h4 : M * R ≤ P) (h5 : 2 * (M * Fintype.card {v // v ∉ T}) ≤ (N + 1) * N)
    (h6 : Fintype.card {v // v ∉ T} / (M * 2) + 1 ≤ R)
    (h7 : N + 2 < Fintype.card {v // v ∉ T}) : Splits G P := by
  set r := Fintype.card {v // v ∉ T} with hr
  have hcard : r + (N + 1) = Fintype.card V := by
    rw [hr, Fintype.card_subtype_compl, Fintype.card_coe, hN]
    have := card_le_univ T; omega
  obtain ⟨k, hk⟩ : ∃ k : {v // v ∉ T} → ℕ, k = fun s => (2 * P - G.degree s.1 - a s.1) / 2 :=
    ⟨_, rfl⟩
  have hk1 : ∀ s, (2 * P - G.degree s.1 - a s.1) / 2 = k s := fun s => by rw [hk]
  have hk2 : ∀ s, 2 * k s + G.degree s.1 + a s.1 = 2 * P := fun s => by
    rw [hk]; have := ha s.1; dsimp only; omega
  simp only [hk1] at h1 h2 h3
  have hsplit : ∀ F : V → ℕ, ∑ v, F v = ∑ t ∈ T, F t + ∑ s : {v // v ∉ T}, F s.1 := fun F => by
    rw [← sum_add_sum_compl T, sum_subtype (p := fun v => v ∉ T) Tᶜ fun _ => mem_compl]
  have hdeg : ∀ s : {v // v ∉ T}, G.degree s.1 =
      (N + 1) + ∑ s' : {v // v ∉ T}, if G.Adj s.1 s'.1 then 1 else 0 := fun s => by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter, hsplit,
      sum_congr rfl fun t ht => ite_eq_left ((hT t ht s.1).2 fun h => s.2 (h ▸ ht)).symm]
    simp [hN]
  obtain ⟨q, hq, hq2⟩ : ∃ q, q ≤ 1 ∧ Fintype.card V + q = 2 * P + 1 :=
    ⟨2 * P + 1 - Fintype.card V, by omega, by omega⟩
  have hat : ∑ s : {v // v ∉ T}, a s.1 + (N + 1) * q = 2 * P := by
    rw [← hs, hsplit, sum_congr rfl fun t (ht : t ∈ T) => (?_ : a t = q)]
    · simp [hN]; ring
    · have h8 : G.degree t = Fintype.card V - 1 := by
        rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
          filter_congr fun v _ => hT t ht v, filter_ne', card_erase_of_mem (mem_univ _), card_univ]
      have := ha t; omega
  have eirr : ∀ g s, ¬ E g s s := fun g s h => (e1 g s s h).false
  choose κ κ1 κ2 using fun s => even_split (Γ := Fin M) (k s) (by simpa using hM)
  simp only [Fintype.card_fin] at κ2
  let F0 : Fin M → ℕ := fun g => ∑ s, (#{s' | E g s s'} + κ s g)
  have hL : ∀ s, ∑ g, #{s' | E g s s'} + ∑ g, #{s' | E g s' s} =
      ∑ s' : {v // v ∉ T}, if G.Adj s.1 s'.1 then 1 else 0 := fun s => by
    simp only [card_filter, ← e2]
    rw [sum_comm, sum_comm (s := (univ : Finset (Fin M))) (t := (univ : Finset {v // v ∉ T})),
      ← sum_add_distrib]
    exact sum_congr rfl fun s' _ => sum_add_distrib.symm
  have hF0 : 2 * ∑ g, F0 g + ∑ s : {v // v ∉ T}, a s.1 + r * (N + 1) = 2 * P * r := by
    have h8 : ∑ s, ∑ g, #{s' | E g s s'} = ∑ s, ∑ g, #{s' | E g s' s} := by
      simp only [card_filter]
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun g _ => sum_comm
    have h9 := sum_congr rfl fun s (_ : s ∈ (univ : Finset {v // v ∉ T})) => hL s
    rw [sum_add_distrib, ← h8] at h9
    have h10 := sum_congr rfl fun s (_ : s ∈ (univ : Finset {v // v ∉ T})) => hk2 s
    rw [sum_congr rfl fun s _ => by rw [hdeg s]] at h10
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at h10
    have h11 : ∑ g, F0 g = ∑ s, ∑ g, #{s' | E g s s'} + ∑ s, k s := by
      simp only [F0]
      rw [sum_comm, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => by rw [sum_add_distrib, κ1]
    rw [h11]; rw [← hr] at h10; linarith
  have hF3 : ∀ g, R * r ≤ F0 g + R * N := fun g =>
    (h3 g).trans (Nat.add_le_add_right (sum_le_sum fun s _ =>
      Nat.add_le_add_left (κ2 s g).1 _) _)
  obtain ⟨p, W, p1, p2, p3, p4, p5⟩ : ∃ (p : Fin M → ℕ) (W : Fin M × Bool → ℕ),
      ∑ g, p g = P ∧ (∀ g, R ≤ p g) ∧ (∀ x, W x ≤ p x.1) ∧
      ∑ x, W x = ∑ s : {v // v ∉ T}, a s.1 ∧
      ∀ g, p g * r ≤ F0 g + ∑ b, W (g, b) + p g * N := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hq with rfl | rfl
    · obtain ⟨D, hD⟩ : ∃ D, r = D + (N + 2) := ⟨r - (N + 2), by omega⟩
      obtain ⟨p, p1, p2⟩ := sizes F0 D R P ((N + 1) * N) (fun g => by
        have := hF3 g; rw [hD] at this; nlinarith) (by simpa using h4) (by
        have h8 : 2 * P = D + 2 * N + 2 := by omega
        have h9 : ∑ s : {v // v ∉ T}, a s.1 = 2 * P := by omega
        rw [h9, hD] at hF0
        have h10 : 2 * (P * D) = (D + 2 * N + 2) * D := by rw [← h8]; ring
        rw [h10]; rw [h8] at hF0
        zify at hF0 ⊢; linear_combination hF0) (by
        refine le_trans ?_ h5
        rw [Fintype.card_fin]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) (by omega)
      refine ⟨p, fun x => p x.1, p2, fun g => (p1 g).1, fun x => le_rfl, ?_, fun g => ?_⟩
      · rw [Fintype.sum_prod_type]; simp [← mul_sum, p2]; omega
      · have := (p1 g).2; rw [hD]; simp; nlinarith
    · obtain ⟨D, hD⟩ : ∃ D, r = D + N := ⟨r - N, by omega⟩
      obtain ⟨W, w1, w2⟩ := even_split (Γ := Fin M × Bool) r (by simpa using hM)
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at w2
      obtain ⟨p, p1, p2⟩ := sizes (fun g => F0 g + ∑ b, W (g, b)) D R P ((N + 1) * N) (fun g => by
        have := hF3 g; rw [hD, mul_add] at this; omega) (by simpa using h4) (by
        have h8 : 2 * P = D + 2 * N + 1 := by omega
        have h9 : ∑ s : {v // v ∉ T}, a s.1 = r := by omega
        rw [h9, hD] at hF0
        have h10 : 2 * (P * D) = (D + 2 * N + 1) * D := by rw [← h8]; ring
        have h11 : ∑ g, ∑ b, W (g, b) = r := by rw [← w1, Fintype.sum_prod_type]
        rw [h10, sum_add_distrib, h11, hD]; rw [h8] at hF0
        zify at hF0 ⊢; linear_combination hF0) (by
        refine le_trans ?_ h5
        rw [Fintype.card_fin]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) (by omega)
      refine ⟨p, W, p2, fun g => (p1 g).1, fun x => (w2 x).2.trans (h6.trans (p1 x.1).1), ?_,
        fun g => ?_⟩
      · rw [w1]; omega
      · have := (p1 g).2; rw [hD, mul_add]; omega
  obtain ⟨m, m1, m2⟩ := transport (fun s : {v // v ∉ T} => a s.1) W p4.symm
  let B : Fin M → {v // v ∉ T} → {v // v ∉ T} ⊕ Bool → ℕ := fun g s =>
    Sum.elim (fun s' => (if s = s' then κ s g else 0) + if E g s s' then 1 else 0)
      fun b => m s (g, b)
  have b1 : ∀ g s, ∑ j, B g s j = κ s g + #{s' | E g s s'} + ∑ b, m s (g, b) := fun g s => by
    rw [Fintype.sum_sum_type]
    simp only [B, Sum.elim_inl, Sum.elim_inr, sum_add_distrib, card_filter]
    simp
  have b2 : ∀ g s, ∑ s', B g s' (.inl s) = κ s g + #{s' | E g s' s} := fun g s => by
    simp only [B, Sum.elim_inl, sum_add_distrib, card_filter]
    simp
  have b3 : ∀ g b, ∑ s, B g s (.inr b) = W (g, b) := fun g b => m2 (g, b)
  have b4 : ∀ s, ∑ g, ∑ b, m s (g, b) = a s.1 := fun s => by
    rw [← m1 s, Fintype.sum_prod_type]
  refine pack G T hT hN hq hq2 p p1 K φ hφ B (fun g s s' h => ?_) (fun g s => ?_) (fun g j => ?_)
    (fun g => ?_) (fun s => ?_) ?_ fun s s' hss => ?_
  · by_cases h8 : s = s'
    · exact Or.inl h8.symm
    · right; refine e1 g s s' ?_
      by_contra h9; simp [B, h8, h9] at h
  · rw [b1]
    have h8 := single_le_sum (f := fun g => ∑ b, m s (g, b)) (fun _ _ => Nat.zero_le _) (mem_univ g)
    rw [b4 s] at h8
    have := ha s.1; have := h1 g s; have := κ2 s g; have := p2 g
    omega
  · rcases j with s | b
    · rw [b2]; have := h2 g s; have := κ2 s g; have := p2 g; omega
    · rw [b3]; exact p3 (g, b)
  · have h8 : ∑ s, ∑ j, B g s j = F0 g + ∑ b, W (g, b) := by
      simp only [b1, F0]
      rw [sum_add_distrib, sum_comm (t := (univ : Finset Bool)), sum_congr rfl fun b _ => m2 (g, b)]
      congr 1; exact sum_congr rfl fun s _ => add_comm _ _
    rw [h8]; exact p5 g
  · simp only [b1, b2]
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, b4, κ1]
    have h8 := hL s
    have h9 := hk2 s
    rw [hdeg s, ← h8] at h9
    omega
  · simp only [b3]
    rw [← Fintype.sum_prod_type', p4]; exact hat
  · simp only [B, Sum.elim_inl, hss, Ne.symm hss, ite_false, zero_add]
    exact e2 s s'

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

section Media

def nb {K : ℕ} (x y : Fin K) : Prop := y.1 = x.1 + 1 ∨ x.1 = y.1 + 1

def bd {K : ℕ} (x : Fin K) : Prop := x.1 = 0 ∨ x.1 + 1 = K

noncomputable def av {M K : ℕ} (a ψ : Fin M → Fin K) : ℕ := #{g | nb (a g) (ψ g)}

theorem nb_le {K : ℕ} (x : Fin K) : #{y | nb x y} ≤ 2 := by
  have : ({y | nb x y} : Finset (Fin K)) =
      ({y | y.1 = x.1 + 1} : Finset (Fin K)) ∪ ({y | x.1 = y.1 + 1} : Finset (Fin K)) := by
    ext y; simp only [mem_union, mem_filter, mem_univ, true_and]; rfl
  rw [this]
  refine (card_union_le _ _).trans (Nat.add_le_add (b := 1) (d := 1) ?_ ?_) <;>
  · refine card_le_one.2 fun y hy z hz => ?_
    simp at hy hz; ext; omega

theorem nb_ge {K : ℕ} (hK : 2 ≤ K) (x : Fin K) : 1 ≤ #{y | nb x y} := by
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
  have := x.2
  by_cases h : x.1 + 1 < K
  · exact ⟨⟨x.1 + 1, h⟩, mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩⟩
  · exact ⟨⟨x.1 - 1, by omega⟩, mem_filter.2 ⟨mem_univ _, Or.inr (by dsimp only; omega)⟩⟩

theorem nb_eq {K : ℕ} (x : Fin K) (h : ¬ bd x) : #{y | nb x y} = 2 := by
  have := x.2
  rw [bd] at h
  push Not at h
  refine (nb_le x).antisymm ?_
  have h1 : ({⟨x.1 + 1, by omega⟩, ⟨x.1 - 1, by omega⟩} : Finset (Fin K)) ⊆
      ({y | nb x y} : Finset (Fin K)) := by
    intro y hy
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by dsimp only; omega)
  refine le_trans ?_ (card_le_card h1)
  rw [card_pair (by simp [Fin.ext_iff]; omega)]

theorem sum_nb {K : ℕ} (x : Fin K) (t : ℝ) : ∑ y, (if nb x y then t else 1) =
    K + #{y | nb x y} * (t - 1) := by
  have : ∀ y, (if nb x y then t else 1) = 1 + if nb x y then t - 1 else 0 := fun y => by
    split_ifs <;> ring
  simp only [this, sum_add_distrib]
  rw [← sum_filter]; simp; ring

theorem media_int {M K : ℕ} (a : Fin M → Fin K) (g : Fin M) (v : Fin K) (h : nb (a g) v) :
    ∑ ψ : Fin M → Fin K, (if ψ g = v then 1 / (av a ψ : ℝ) else 0) =
      ∫ t in (0 : ℝ)..1, ∏ g' ∈ univ.erase g, (K + #{y | nb (a g') y} * (t - 1) : ℝ) := by
  have h1 : ∀ ψ : Fin M → Fin K, (if ψ g = v then 1 / (av a ψ : ℝ) else 0) =
      ∫ t in (0 : ℝ)..1, (if ψ g = v then 1 else 0) *
        ∏ g' ∈ univ.erase g, if nb (a g') (ψ g') then t else 1 := fun ψ => by
    split_ifs with h2
    · have h3 : av a ψ = #{g' ∈ univ.erase g | nb (a g') (ψ g')} + 1 := by
        rw [av, ← card_erase_add_one (a := g) (by simpa [h2] using h), filter_erase]
      simp only [prod_ite, prod_const, one_pow, mul_one, one_mul]
      rw [integral_pow, h3]; simp
    · simp
  rw [sum_congr rfl fun ψ _ => h1 ψ, ← intervalIntegral.integral_finsetSum]
  swap
  · intro ψ _
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_const.mul (continuous_finsetProd _ fun g' _ => ?_)
    split_ifs
    · exact continuous_id
    · exact continuous_const
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h4 := prod_univ_sum (fun _ : Fin M => (univ : Finset (Fin K))) fun g' x =>
    if g' = g then (if x = v then (1 : ℝ) else 0) else if nb (a g') x then t else 1
  rw [Fintype.piFinset_univ] at h4
  have h5 : ∀ ψ : Fin M → Fin K, (∏ g', if g' = g then (if ψ g' = v then (1 : ℝ) else 0) else
      if nb (a g') (ψ g') then t else 1) = (if ψ g = v then 1 else 0) *
        ∏ g' ∈ univ.erase g, if nb (a g') (ψ g') then t else 1 := fun ψ => by
    rw [← mul_prod_erase univ _ (mem_univ g), ite_eq_left rfl]
    congr 1; exact prod_congr rfl fun g' hg => ite_eq_right (ne_of_mem_erase hg)
  rw [sum_congr rfl fun ψ _ => h5 ψ] at h4
  rw [← h4, ← mul_prod_erase univ _ (mem_univ g)]
  simp only [ite_true, sum_ite_eq', mem_univ, one_mul]
  refine prod_congr rfl fun g' hg => ?_
  rw [← sum_nb]
  exact sum_congr rfl fun y _ => ite_eq_right (ne_of_mem_erase hg)

theorem int_lin (K : ℝ) (m : ℕ) : ∫ t in (0 : ℝ)..1, (K + 2 * (t - 1)) ^ m =
    (K ^ (m + 1) - (K - 2) ^ (m + 1)) / (2 * (m + 1)) := by
  have h1 : ∀ t : ℝ, (K + 2 * (t - 1)) ^ m = (fun x => x ^ m) (K - 2 + 2 * t) := fun t => by
    dsimp only; congr 1; ring
  simp only [h1]
  rw [intervalIntegral.integral_comp_add_mul (fun x => x ^ m) (by norm_num : (2 : ℝ) ≠ 0),
    integral_pow]
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, sub_add_cancel]
  field_simp

theorem media {M K : ℕ} (hK : 2 ≤ K) (a : Fin M → Fin K) (g : Fin M) (v : Fin K)
    (h : nb (a g) v) :
    ((K : ℝ) ^ M - (K - 2 : ℝ) ^ M) / (2 * M) ≤
      ∑ ψ : Fin M → Fin K, (if ψ g = v then 1 / (av a ψ : ℝ) else 0) ∧
    ∀ b, #{g' | bd (a g')} ≤ b → b < M →
      ∑ ψ : Fin M → Fin K, (if ψ g = v then 1 / (av a ψ : ℝ) else 0) ≤
        (K : ℝ) ^ M / (2 * (M - b)) := by
  have hM : 0 < M := g.pos
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hc : ∀ F : Fin M → ℝ → ℝ, (∀ g, Continuous (F g)) →
      Continuous fun t => ∏ g' ∈ univ.erase g, F g' t := fun F hF =>
    continuous_finsetProd _ fun g' _ => hF g'
  have c1 : Continuous fun t : ℝ =>
      ∏ g' ∈ univ.erase g, (K + #{y | nb (a g') y} * (t - 1) : ℝ) :=
    hc (fun g' t => K + #{y | nb (a g') y} * (t - 1)) fun g' => by fun_prop
  have hcard : #(univ.erase g) = M - 1 := by
    rw [card_erase_of_mem (mem_univ g), card_univ, Fintype.card_fin]
  rw [media_int a g v h]
  constructor
  · have h1 := int_lin K (M - 1)
    rw [Nat.sub_add_cancel hM] at h1
    have h2 : ((M - 1 : ℕ) : ℝ) + 1 = M := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hM]
    rw [h2] at h1
    rw [← h1]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _) (c1.intervalIntegrable _ _) fun t ht => ?_
    rw [← hcard, ← prod_const]
    refine prod_le_prod₀ (fun g' _ => by linarith [ht.1]) fun g' _ => ?_
    have h3 : (#{y | nb (a g') y} : ℝ) ≤ 2 := by exact_mod_cast nb_le (a g')
    nlinarith [ht.2]
  · intro b hb hbM
    set Bd : Finset (Fin M) := {g' ∈ univ.erase g | bd (a g')} with hBd
    obtain ⟨m, hm⟩ : ∃ m, #Bd + (m + 1) = M := by
      refine ⟨M - 1 - #Bd, ?_⟩
      have := card_filter_le (univ.erase g) fun g' => bd (a g')
      rw [← hBd, hcard] at this; omega
    have hBb : #Bd ≤ b := (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans hb
    have h1 : ∫ t in (0 : ℝ)..1, ∏ g' ∈ univ.erase g, (K + #{y | nb (a g') y} * (t - 1) : ℝ) ≤
        ∫ t in (0 : ℝ)..1, (K : ℝ) ^ #Bd * (K + 2 * (t - 1)) ^ m := by
      refine intervalIntegral.integral_mono_on zero_le_one (c1.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
      have h2 : (K : ℝ) ^ #Bd * (K + 2 * (t - 1)) ^ m = ∏ g' ∈ univ.erase g,
          if bd (a g') then (K : ℝ) else K + 2 * (t - 1) := by
        rw [prod_ite, prod_const, prod_const]
        congr 2
        have := card_filter_add_card_filter_not (s := univ.erase g)
          fun g' => bd (a g')
        rw [← hBd, hcard] at this; omega
      rw [h2]
      refine prod_le_prod₀ (fun g' _ => ?_) fun g' _ => ?_
      · have h3 : (#{y | nb (a g') y} : ℝ) ≤ 2 := by exact_mod_cast nb_le (a g')
        nlinarith [ht.1, ht.2]
      · split_ifs with h4
        · have : (0 : ℝ) ≤ #{y | nb (a g') y} := Nat.cast_nonneg _
          nlinarith [ht.2]
        · rw [nb_eq _ h4]; norm_num
    refine h1.trans ?_
    rw [intervalIntegral.integral_const_mul, int_lin]
    have h5 : (0 : ℝ) ≤ (K - 2 : ℝ) ^ (m + 1) := pow_nonneg (by linarith) _
    have h6 : (0 : ℝ) < K := by linarith
    have h7 : ((#Bd : ℕ) : ℝ) + (m + 1) = M := by exact_mod_cast hm
    have h8 : ((#Bd : ℕ) : ℝ) ≤ b := by exact_mod_cast hBb
    have h9 : (b : ℝ) < M := by exact_mod_cast hbM
    calc (K : ℝ) ^ #Bd * ((K ^ (m + 1) - (K - 2) ^ (m + 1)) / (2 * (m + 1)))
        ≤ (K : ℝ) ^ #Bd * (K ^ (m + 1) / (2 * (m + 1))) := by
          gcongr; linarith
      _ = (K : ℝ) ^ M / (2 * (m + 1)) := by
          rw [show (K : ℝ) ^ M = K ^ (#Bd + (m + 1)) by rw [hm], pow_add]; ring
      _ ≤ _ := by
          refine div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

theorem media' {M K : ℕ} (hK : 8 ≤ K) (h1 : Real.log K ≤ 2 * M / K) (a : Fin M → Fin K)
    (g : Fin M) (v : Fin K) (h : nb (a g) v)
    (hb : (#{g' | bd (a g')} : ℝ) ≤ 4 * M / K) :
    |∑ ψ : Fin M → Fin K, (∏ _g : Fin M, (1 / K : ℝ)) * (if ψ g = v then 1 / (av a ψ : ℝ) else 0) -
      1 / (2 * M)| ≤ 4 / (M * K) := by
  have hM : 0 < M := g.pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hK' : (8 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  obtain ⟨h2, h3⟩ := media (by omega) a g v h
  have h4 : ((#{g' | bd (a g')} : ℕ) : ℝ) < M := by
    refine hb.trans_lt ?_
    rw [div_lt_iff₀ hK0]; nlinarith
  have h5 := h3 _ le_rfl (by exact_mod_cast h4)
  rw [← mul_sum]
  set S := ∑ ψ : Fin M → Fin K, (if ψ g = v then 1 / (av a ψ : ℝ) else 0)
  set b : ℝ := ((#{g' | bd (a g')} : ℕ) : ℝ)
  have h6 : (∏ _g : Fin M, (1 / K : ℝ)) = 1 / (K : ℝ) ^ M := by simp
  have hKM : (0 : ℝ) < (K : ℝ) ^ M := by positivity
  rw [h6, one_div_mul_eq_div, abs_le]
  constructor
  · have h7 : ((K : ℝ) - 2) ^ M / K ^ M ≤ 1 / K := by
      rw [← div_pow]
      have h8 : ((K : ℝ) - 2) / K ≤ Real.exp (-(2 / K)) := by
        have := Real.add_one_le_exp (-(2 / (K : ℝ)))
        refine le_trans (le_of_eq ?_) this
        field_simp; ring
      refine (pow_le_pow_left₀ (div_nonneg (by linarith) hK0.le) h8 M).trans ?_
      rw [← Real.exp_nat_mul, one_div, ← Real.exp_log (inv_pos.2 hK0), Real.exp_le_exp,
        Real.log_inv]
      have : (M : ℝ) * -(2 / K) = -(2 * M / K) := by ring
      linarith
    have h9 : (1 - 1 / (K : ℝ)) / (2 * M) ≤ S / K ^ M := by
      rw [le_div_iff₀ hKM]
      refine le_trans ?_ h2
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ hKM] at h7
      linarith
    have h10 : (1 - 1 / (K : ℝ)) / (2 * M) = 1 / (2 * M) - 1 / (2 * (M * K)) := by field_simp
    have h11 : 1 / (2 * (M * K) : ℝ) ≤ 4 / (M * K) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_pos hM' hK0]
    linarith
  · have h7 : S / K ^ M ≤ 1 / (2 * (M - b)) := by
      rw [div_le_iff₀ hKM]; refine h5.trans (le_of_eq ?_); ring
    have h8 : M * (1 - 4 / K) ≤ M - b := by
      have : (M : ℝ) * (1 - 4 / K) = M - 4 * M / K := by ring
      linarith
    have h9 : (0 : ℝ) < 1 - 4 / K := by
      rw [sub_pos, div_lt_one hK0]; linarith
    have h10 : 1 / (2 * (M - b)) ≤ 1 / (2 * (M * (1 - 4 / K))) := by
      refine one_div_le_one_div_of_le (by positivity) (by linarith)
    have h11 : 1 / (2 * (M * (1 - 4 / K)) : ℝ) ≤ 1 / (2 * M) + 4 / (M * K) := by
      have h12 : 1 / (1 - 4 / K : ℝ) ≤ 1 + 8 / K := by
        rw [div_le_iff₀ h9]
        have h13 : (4 : ℝ) / K ≤ 1 / 2 := by rw [div_le_iff₀ hK0]; linarith
        have h14 : (8 : ℝ) / K = 2 * (4 / K) := by ring
        rw [h14]
        nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) hK0]
      calc 1 / (2 * (M * (1 - 4 / K)) : ℝ) = 1 / (2 * M) * (1 / (1 - 4 / K)) := by
            rw [one_div_mul_one_div]; ring_nf
        _ ≤ 1 / (2 * M) * (1 + 8 / K) := by gcongr
        _ = _ := by field_simp; ring
    linarith

end Media

section Etapa1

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

theorem count_tail {M K : ℕ} (hK : 0 < K) (Q : Fin M → Fin K → Prop) (E : (Fin M → Fin K) → Prop)
    (V D : ℝ) (hV : 0 < V) (hm : ∑ g, (#{x | Q g x} : ℝ) / K ≤ V) (hD : 0 ≤ D) (hDV : D ≤ 2 * V)
    (h : ∀ ψ, E ψ → D ≤ |(#{g | Q g (ψ g)} : ℝ) - ∑ g, (#{x | Q g x} : ℝ) / K|) :
    pr (fun (_ : Fin M) (_ : Fin K) => (1 / K : ℝ)) E ≤ 2 * Real.exp (-(D ^ 2 / (4 * V))) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h2 : ∑ g, ∑ x : Fin K, (1 / K : ℝ) * (if Q g x then 1 else 0) =
      ∑ g, (#{x | Q g x} : ℝ) / K := sum_congr rfl fun g _ => by
    rw [← mul_sum, sum_boole]; ring
  refine le_trans (pr_mono (fun _ _ => by positivity) fun ψ _ hψ => ?_)
    (chernoff (fun (_ : Fin M) (_ : Fin K) => (1 / K : ℝ)) (fun _ _ => by positivity)
      (fun _ => by simp [hK'.ne']) (fun g x => if Q g x then 1 else 0)
      (fun g x => by split_ifs <;> simp) (fun g x => by split_ifs <;> simp) V D hV
      (by rw [h2]; exact hm) hD hDV)
  rw [h2, sum_boole]
  exact h ψ hψ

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

noncomputable def un (S : Type*) (M K : ℕ) : S → (Fin M → Fin K) → ℝ :=
  fun _ _ => ∏ _g : Fin M, (1 / K : ℝ)

theorem un0 (S : Type*) (M K : ℕ) (i : S) (a : Fin M → Fin K) : 0 ≤ un S M K i a :=
  prod_nonneg fun _ _ => by positivity

theorem un1 (S : Type*) (M : ℕ) {K : ℕ} (hK : 0 < K) (i : S) : ∑ a, un S M K i a = 1 := by
  have h : (0 : ℝ) < K := by exact_mod_cast hK
  have := total (fun (_ : Fin M) (_ : Fin K) => (1 / K : ℝ)) fun _ => by simp [h.ne']
  convert this
  rfl

theorem one {S : Type*} [Fintype S] {M K : ℕ} (p : S → (Fin M → Fin K) → ℝ)
    (h1 : ∀ i, ∑ a, p i a = 1) (s : S) (h2 : p s = un S M K s) (Q : (Fin M → Fin K) → Prop) :
    pr p (fun ω => Q (ω s)) = pr (fun (_ : Fin M) (_ : Fin K) => (1 / K : ℝ)) Q := by
  rw [pr, coord p h1 s fun a => if Q a then 1 else 0, h2, pr]
  simp only [un]; congr!

section
variable {S : Type*} [Fintype S] (J : SimpleGraph S) {M K : ℕ} (hK : 8 ≤ K) (hM : 0 < M) (δ : ℝ)
include hK hM

theorem bad1 (d1 : 2 * Real.exp (-(M / (4 * K))) ≤ δ) (x y : S) :
    pr (un S M K) (fun Φ => J.Adj x y ∧ av (Φ x) (Φ y) = 0) ≤ δ := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  by_cases hxy : J.Adj x y
  swap
  · refine le_trans (le_of_eq (sum_eq_zero fun Φ _ => ?_)) (le_trans (by positivity) d1)
    simp [hxy]
  refine cond_le _ (un0 S M K) (un1 S M (by omega)) x _ δ fun a => ?_
  change pr (cnd (un S M K) x a) _ ≤ δ
  refine (pr_mono (F := fun Φ => av a (Φ y) = 0) (cnd0 _ (un0 S M K) x a) ?_).trans ?_
  · rintro Φ - ⟨rfl, -, h⟩; exact h
  rw [one _ (cnd1 _ (un1 S M (by omega)) x a) y (cnd_ne _ x a hxy.ne') fun ψ => av a ψ = 0]
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ g, (#{z | nb (a g) z} : ℝ) / K := ⟨_, rfl⟩
  have h1 : (M : ℝ) / K ≤ m := by
    have : ∑ _g : Fin M, (1 : ℝ) / K ≤ m := hm ▸ sum_le_sum fun g _ => by
      gcongr; exact_mod_cast nb_ge (by omega) (a g)
    refine le_trans (le_of_eq ?_) this
    simp; ring
  have h2 : 0 < m := lt_of_lt_of_le (by positivity) h1
  refine (count_tail (by omega) (fun g z => nb (a g) z) _ m m h2 hm.ge h2.le (by linarith)
    fun ψ hψ => ?_).trans (le_trans ?_ d1)
  · have : #{g | nb (a g) (ψ g)} = 0 := hψ
    rw [this, Nat.cast_zero, zero_sub, abs_neg, ← hm, abs_of_pos h2]
  · have h3 : m ^ 2 / (4 * m) = m / 4 := by field_simp
    have h4 : (M : ℝ) / (4 * K) = M / K / 4 := by ring
    rw [h3, h4]
    have : Real.exp (-(m / 4)) ≤ Real.exp (-(M / K / 4)) := Real.exp_le_exp.2 (by linarith)
    linarith

omit hM in
theorem bad2 (hr : 0 < Fintype.card S) (d2 : 2 * Real.exp (-(Fintype.card S / (4 * K))) ≤ δ)
    (g : Fin M) : pr (un S M K) (fun Φ => 2 * (Fintype.card S : ℝ) / K <
      #{s | (Φ s g).1 + 1 = K}) ≤ δ := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hr' : (0 : ℝ) < Fintype.card S := by exact_mod_cast hr
  have h1 : ∀ s : S, ∑ ψ, un S M K s ψ * (if (ψ g).1 + 1 = K then 1 else 0) = 1 / K := fun s => by
    have h2 := coord (fun (_ : Fin M) (_ : Fin K) => (1 / K : ℝ)) (fun _ => by simp [hK0.ne']) g
      fun x => if x.1 + 1 = K then 1 else 0
    have h3 : ∑ x : Fin K, (1 / K : ℝ) * (if x.1 + 1 = K then 1 else 0) = 1 / K := by
      rw [← mul_sum, sum_eq_single (⟨K - 1, by omega⟩ : Fin K)]
      · rw [ite_eq_left (by dsimp only; omega), mul_one]
      · intro x _ hx
        exact ite_eq_right fun h => hx (Fin.ext (by dsimp only; omega))
      · simp
    rw [← h3, ← h2]
    simp only [un]; congr!
  have h2 : ∑ s : S, ∑ ψ, un S M K s ψ * (if (ψ g).1 + 1 = K then 1 else 0) =
      Fintype.card S / K := by
    rw [sum_congr rfl fun s _ => h1 s]; simp; ring
  have h3 : (0 : ℝ) < Fintype.card S / K := by positivity
  refine le_trans (pr_mono (un0 S M K) fun Φ _ hΦ => ?_) ((chernoff _ (un0 S M K)
    (un1 S M (by omega))
    (fun _ ψ => if (ψ g).1 + 1 = K then 1 else 0) (fun _ ψ => by split_ifs <;> simp)
    (fun _ ψ => by split_ifs <;> simp) (Fintype.card S / K) (Fintype.card S / K) h3 h2.le h3.le
    (by linarith)).trans (le_trans ?_ d2))
  · rw [h2, sum_boole]
    have h4 : 2 * (Fintype.card S : ℝ) / K = Fintype.card S / K + Fintype.card S / K := by ring
    refine le_trans ?_ (le_abs_self _)
    linarith
  · refine le_of_eq ?_; congr 3; field_simp

theorem bad3 (d1 : 2 * Real.exp (-(M / (2 * K))) ≤ δ) (s : S) :
    pr (un S M K) (fun Φ => 4 * (M : ℝ) / K < #{g | bd (Φ s g)}) ≤ δ := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [one _ (un1 S M (by omega)) s rfl fun ψ => 4 * (M : ℝ) / K < #{g | bd (ψ g)}]
  have h1 : (#{x : Fin K | bd x} : ℝ) ≤ 2 := by
    have : ({x | bd x} : Finset (Fin K)) ⊆ {⟨0, by omega⟩, ⟨K - 1, by omega⟩} := fun x hx => by
      have := (mem_filter.1 hx).2
      simp only [mem_insert, mem_singleton, Fin.ext_iff]
      rcases this with h | h <;> omega
    exact_mod_cast (card_le_card this).trans card_le_two
  have h2 : ∑ _g : Fin M, (#{x : Fin K | bd x} : ℝ) / K ≤ 2 * M / K := by
    have : (M : ℝ) * (#{x : Fin K | bd x} / K) ≤ M * (2 / K) := by gcongr
    refine le_trans (le_of_eq (by simp)) (this.trans (le_of_eq (by ring)))
  have h3 : (0 : ℝ) < 2 * M / K := by positivity
  refine (count_tail (by omega) (fun _ x => bd x) _ (2 * M / K) (2 * M / K) h3 h2 h3.le
    (by linarith) fun ψ hψ => ?_).trans (le_trans ?_ d1)
  · refine le_trans ?_ (le_abs_self _)
    have h4 : 4 * (M : ℝ) / K = 2 * M / K + 2 * M / K := by ring
    linarith
  · refine le_of_eq ?_; congr 3; field_simp; ring

theorem bad4 (ν D : ℝ) (hr : 0 < Fintype.card S) (hν : (Fintype.card S : ℝ) ≤ ν)
    (hlog : Real.log K ≤ 2 * M / K) (hD : 0 ≤ D) (hDV : D ≤ 2 * (ν / M))
    (d3 : 2 * Real.exp (-(D ^ 2 / (4 * (ν / M)))) ≤ δ) (s : S) (g : Fin M) (v : Fin K) :
    pr (un S M K) (fun Φ => (#{g | bd (Φ s g)} : ℝ) ≤ 4 * M / K ∧ nb (Φ s g) v ∧
        D + 4 * ν / (M * K) < |∑ y, (if J.Adj s y ∧ Φ y g = v then
          1 / (av (Φ s) (Φ y) : ℝ) else 0) - J.degree s / (2 * M)|) ≤ δ := by
  have hK' : (8 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hr' : (0 : ℝ) < Fintype.card S := by exact_mod_cast hr
  have h0 : 0 < ν := hr'.trans_le hν
  refine cond_le _ (un0 S M K) (un1 S M (by omega)) s _ δ fun a => ?_
  change pr (cnd (un S M K) s a) _ ≤ δ
  by_cases ha : (#{g | bd (a g)} : ℝ) ≤ 4 * M / K ∧ nb (a g) v
  swap
  · refine (pr_mono (F := fun _ => False) (cnd0 _ (un0 S M K) s a) ?_).trans
      (le_trans (b := 0) (le_of_eq (by simp [pr])) (le_trans (by positivity) d3))
    rintro Φ - ⟨rfl, h1, h2, -⟩; exact ha ⟨h1, h2⟩
  obtain ⟨ha1, ha2⟩ := ha
  have h1 := media' hK hlog a g v ha2 ha1
  obtain ⟨π, hπ⟩ : ∃ π, π = ∑ ψ : Fin M → Fin K, (∏ _g : Fin M, (1 / K : ℝ)) *
    (if ψ g = v then 1 / (av a ψ : ℝ) else 0) := ⟨_, rfl⟩
  rw [← hπ] at h1
  have h2 : ∑ y, ∑ ψ, cnd (un S M K) s a y ψ *
      (if J.Adj s y ∧ ψ g = v then 1 / (av a ψ : ℝ) else 0) = J.degree s * π := by
    have h3 : ∀ y, ∑ ψ, cnd (un S M K) s a y ψ *
        (if J.Adj s y ∧ ψ g = v then 1 / (av a ψ : ℝ) else 0) = if J.Adj s y then π else 0 :=
      fun y => by
        by_cases h4 : J.Adj s y
        · rw [cnd_ne _ s a h4.ne', ite_eq_left h4, hπ]
          simp only [h4, true_and, un]
        · simp [h4]
    rw [sum_congr rfl fun y _ => h3 y, ← sum_filter, sum_const, nsmul_eq_mul,
      ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have h5 : (J.degree s : ℝ) ≤ ν := le_trans (by exact_mod_cast (J.degree_lt_card_verts s).le) hν
  have h6 : (0 : ℝ) ≤ J.degree s := Nat.cast_nonneg _
  have h7 : |J.degree s * π - J.degree s / (2 * M)| ≤ 4 * ν / (M * K) := by
    have : J.degree s * π - J.degree s / (2 * M) = J.degree s * (π - 1 / (2 * M)) := by ring
    rw [this, abs_mul, abs_of_nonneg h6]
    calc (J.degree s : ℝ) * |π - 1 / (2 * M)| ≤ ν * (4 / (M * K)) :=
          mul_le_mul h5 h1 (abs_nonneg _) (h6.trans h5)
      _ = _ := by ring
  have h8 : J.degree s * π ≤ ν / M := by
    have h9 : π ≤ 1 / M := by
      have h10 := (abs_le.1 h1).2
      have h11 : 4 / (M * K : ℝ) ≤ 1 / (2 * M) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h12 : (1 : ℝ) / M = 1 / (2 * M) + 1 / (2 * M) := by field_simp; norm_num
      linarith
    calc (J.degree s : ℝ) * π ≤ J.degree s * (1 / M) := mul_le_mul_of_nonneg_left h9 h6
      _ ≤ ν * (1 / M) := by gcongr
      _ = _ := by ring
  refine le_trans (pr_mono (cnd0 _ (un0 S M K) s a) ?_) ((chernoff _ (cnd0 _ (un0 S M K) s a)
    (cnd1 _ (un1 S M (by omega)) s a)
    (fun y ψ => if J.Adj s y ∧ ψ g = v then 1 / (av a ψ : ℝ) else 0)
    (fun y ψ => by split_ifs <;> positivity) (fun y ψ => ?_) (ν / M) D
    (by positivity) (by rw [h2]; exact h8) hD hDV).trans d3)
  · rintro Φ - ⟨rfl, -, -, h10⟩
    rw [h2]
    have h11 := abs_sub_le (∑ y, if J.Adj s y ∧ Φ y g = v then 1 / (av (Φ s) (Φ y) : ℝ) else 0)
      (J.degree s * π) (J.degree s / (2 * M))
    linarith
  · split_ifs
    · rcases Nat.eq_zero_or_pos (av a ψ) with h10 | h10
      · simp [h10]
      · rw [div_le_one (by exact_mod_cast h10)]; exact_mod_cast h10
    · simp
end

theorem stage1 {S : Type*} [Fintype S] (J : SimpleGraph S) {M K : ℕ} (hK : 8 ≤ K) (hM : 0 < M)
    (ν D δ : ℝ) (hr : 0 < Fintype.card S) (hν : (Fintype.card S : ℝ) ≤ ν)
    (hlog : Real.log K ≤ 2 * M / K) (hD : 0 ≤ D) (hDV : D ≤ 2 * (ν / M))
    (d1 : 2 * Real.exp (-(M / (4 * K))) ≤ δ)
    (d2 : 2 * Real.exp (-(Fintype.card S / (4 * K))) ≤ δ)
    (d3 : 2 * Real.exp (-(D ^ 2 / (4 * (ν / M)))) ≤ δ)
    (hδ : ((Fintype.card S * Fintype.card S + (M + (Fintype.card S +
      Fintype.card S * (M * K))) : ℕ) : ℝ) * δ < 1) :
    ∃ Φ : S → Fin M → Fin K, (∀ x y, J.Adj x y → 0 < av (Φ x) (Φ y)) ∧
      (∀ g, (#{s | (Φ s g).1 + 1 = K} : ℝ) ≤ 2 * Fintype.card S / K) ∧
      ∀ s g v, nb (Φ s g) v →
        |∑ y, (if J.Adj s y ∧ Φ y g = v then 1 / (av (Φ s) (Φ y) : ℝ) else 0) -
          J.degree s / (2 * M)| ≤ D + 4 * ν / (M * K) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have d1' : 2 * Real.exp (-(M / (2 * K))) ≤ δ := by
    refine le_trans ?_ d1
    have : (M : ℝ) / (4 * K) ≤ M / (2 * K) :=
      div_le_div_of_nonneg_left hM'.le (by positivity) (by linarith)
    have : Real.exp (-(M / (2 * K) : ℝ)) ≤ Real.exp (-(M / (4 * K))) :=
      Real.exp_le_exp.2 (by linarith)
    linarith
  let bad : (S × S) ⊕ (Fin M ⊕ (S ⊕ (S × Fin M × Fin K))) → (S → Fin M → Fin K) → Prop :=
    Sum.elim (fun x Φ => J.Adj x.1 x.2 ∧ av (Φ x.1) (Φ x.2) = 0) <|
    Sum.elim (fun g Φ => 2 * (Fintype.card S : ℝ) / K < #{s | (Φ s g).1 + 1 = K}) <|
    Sum.elim (fun s Φ => 4 * (M : ℝ) / K < #{g | bd (Φ s g)})
      fun x Φ => (#{g | bd (Φ x.1 g)} : ℝ) ≤ 4 * M / K ∧ nb (Φ x.1 x.2.1) x.2.2 ∧
        D + 4 * ν / (M * K) < |∑ y, (if J.Adj x.1 y ∧ Φ y x.2.1 = x.2.2 then
          1 / (av (Φ x.1) (Φ y) : ℝ) else 0) - J.degree x.1 / (2 * M)|
  obtain ⟨Φ, -, hΦ⟩ := exists_good _ (un0 S M K) (un1 S M (by omega)) bad δ (by
    rintro (⟨x, y⟩ | g | s | ⟨s, g, v⟩)
    · exact bad1 J hK hM δ d1 x y
    · exact bad2 hK δ hr d2 g
    · exact bad3 hK hM δ d1' s
    · exact bad4 J hK hM δ ν D hr hν hlog hD hDV d3 s g v) (by
    simpa using hδ)
  refine ⟨Φ, fun x y hxy => Nat.pos_of_ne_zero fun h => hΦ (.inl (x, y)) ⟨hxy, h⟩,
    fun g => not_lt.1 (hΦ (.inr (.inl g))), fun s g v h => ?_⟩
  by_contra h1
  exact hΦ (.inr (.inr (.inr (s, g, v)))) ⟨not_lt.1 (hΦ (.inr (.inr (.inl s)))), h, not_le.1 h1⟩

end Etapa1

section Etapa2

theorem nb_symm {K : ℕ} {x y : Fin K} : nb x y ↔ nb y x := by unfold nb; tauto

theorem sum_star {S : Type*} [Fintype S] (s : S) (Q : S → Prop) (f : Sym2 S → ℝ) :
    ∑ e, (if ∃ y, e = s(s, y) ∧ Q y then f e else 0) = ∑ y, if Q y then f s(s, y) else 0 := by
  rw [← sum_filter, ← sum_filter]
  have : ({e | ∃ y, e = s(s, y) ∧ Q y} : Finset (Sym2 S)) =
      ({y | Q y} : Finset S).image fun y => s(s, y) := by
    ext e; simp only [mem_filter, mem_univ, true_and, mem_image]
    exact exists_congr fun y => by rw [and_comm, eq_comm]
  rw [this, sum_image fun _ _ _ _ h => Sym2.congr_right.1 h]

theorem stage2 {S : Type*} [Fintype S] (J : SimpleGraph S) {M K : ℕ} (hM : 0 < M)
    (Φ : S → Fin M → Fin K) (Λ V D δ : ℝ) (ha : ∀ x y, J.Adj x y → 0 < av (Φ x) (Φ y))
    (hc : ∀ s g v, nb (Φ s g) v →
      |∑ y, (if J.Adj s y ∧ Φ y g = v then 1 / (av (Φ s) (Φ y) : ℝ) else 0) -
        J.degree s / (2 * M)| ≤ Λ)
    (hV : 0 < V) (hm : ∀ s, J.degree s / (2 * M) + Λ ≤ V) (hD : 0 ≤ D) (hDV : D ≤ 2 * V)
    (d3 : 2 * Real.exp (-(D ^ 2 / (4 * V))) ≤ δ)
    (hδ : ((Fintype.card S * (M * K) : ℕ) : ℝ) * δ < 1) :
    ∃ c : Sym2 S → Fin M, (∀ x y, J.Adj x y → nb (Φ x (c s(x, y))) (Φ y (c s(x, y)))) ∧
      ∀ s g v, nb (Φ s g) v → |(#{y | J.Adj s y ∧ c s(s, y) = g ∧ Φ y g = v} : ℝ) -
        J.degree s / (2 * M)| ≤ D + Λ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨A, hA⟩ : ∃ A : Sym2 S → Finset (Fin M), ∀ x y, x ≠ y →
      A s(x, y) = ({g | nb (Φ x g) (Φ y g)} : Finset (Fin M)) := by
    refine ⟨fun e => {g | ∀ x ∈ e, ∀ y ∈ e, x ≠ y → nb (Φ x g) (Φ y g)}, fun x y hxy => ?_⟩
    ext g
    simp only [mem_filter, mem_univ, true_and, Sym2.mem_iff]
    constructor
    · intro h; exact h x (.inl rfl) y (.inr rfl) hxy
    · rintro h a (rfl | rfl) b (rfl | rfl) hab
      · exact absurd rfl hab
      · exact h
      · exact nb_symm.1 h
      · exact absurd rfl hab
  obtain ⟨p, hp⟩ : ∃ p : Sym2 S → Fin M → ℝ, p = fun e g =>
      if A e = ∅ then 1 / (M : ℝ) else if g ∈ A e then 1 / (#(A e) : ℝ) else 0 := ⟨_, rfl⟩
  have p0 : ∀ e g, 0 ≤ p e g := fun e g => by rw [hp]; dsimp only; split_ifs <;> positivity
  have p1 : ∀ e, ∑ g, p e g = 1 := fun e => by
    rw [hp]; dsimp only
    split_ifs with h
    · simp [hM'.ne']
    · rw [← sum_filter]
      have : (0 : ℝ) < #(A e) := by exact_mod_cast card_pos.2 (nonempty_iff_ne_empty.2 h)
      simp [this.ne']
  have pe : ∀ x y g, J.Adj x y → nb (Φ x g) (Φ y g) →
      p s(x, y) g = 1 / (av (Φ x) (Φ y) : ℝ) := fun x y g h h1 => by
    rw [hp]; dsimp only
    rw [hA x y h.ne]
    have h2 : g ∈ ({g | nb (Φ x g) (Φ y g)} : Finset (Fin M)) := mem_filter.2 ⟨mem_univ _, h1⟩
    rw [ite_eq_right (ne_empty_of_mem h2), ite_eq_left h2]; rfl
  let X : S → Fin M → Fin K → Sym2 S → Fin M → ℝ := fun s g v e g' =>
    if ∃ y, e = s(s, y) ∧ J.Adj s y ∧ Φ y g = v then (if g' = g then 1 else 0) else 0
  have X1 : ∀ s g v (c : Sym2 S → Fin M), ∑ e, X s g v e (c e) =
      (#{y | J.Adj s y ∧ c s(s, y) = g ∧ Φ y g = v} : ℝ) := fun s g v c => by
    have h : ∑ e, X s g v e (c e) = ∑ y, if J.Adj s y ∧ Φ y g = v then
        (if c s(s, y) = g then 1 else 0) else 0 := by
      convert sum_star s (fun y => J.Adj s y ∧ Φ y g = v) fun e => if c e = g then 1 else 0
    refine h.trans ?_
    rw [← sum_boole]
    refine sum_congr rfl fun y _ => ?_
    by_cases h1 : J.Adj s y <;> by_cases h2 : Φ y g = v <;> simp [h1, h2]
  have X2 : ∀ s g v, nb (Φ s g) v → ∑ e, ∑ g', p e g' * X s g v e g' =
      ∑ y, (if J.Adj s y ∧ Φ y g = v then 1 / (av (Φ s) (Φ y) : ℝ) else 0) := fun s g v hv => by
    have h1 : ∀ e, ∑ g', p e g' * X s g v e g' =
        if ∃ y, e = s(s, y) ∧ J.Adj s y ∧ Φ y g = v then p e g else 0 := fun e => by
      simp only [X]; split_ifs <;> simp
    have h2 : ∑ e, (if ∃ y, e = s(s, y) ∧ J.Adj s y ∧ Φ y g = v then p e g else 0) =
        ∑ y, if J.Adj s y ∧ Φ y g = v then p s(s, y) g else 0 := by
      convert sum_star s (fun y => J.Adj s y ∧ Φ y g = v) fun e => p e g
    rw [sum_congr rfl fun e _ => h1 e, h2]
    refine sum_congr rfl fun y _ => ?_
    split_ifs with h2
    · exact pe s y g h2.1 (h2.2 ▸ hv)
    · rfl
  obtain ⟨c, hc1, hc2⟩ := exists_good p p0 p1 (fun (x : S × Fin M × Fin K) c =>
      nb (Φ x.1 x.2.1) x.2.2 ∧ D ≤ |∑ e, X x.1 x.2.1 x.2.2 e (c e) -
        ∑ e, ∑ g', p e g' * X x.1 x.2.1 x.2.2 e g'|) δ (by
    rintro ⟨s, g, v⟩
    by_cases hv : nb (Φ s g) v
    · refine (pr_mono p0 fun c _ h => h.2).trans ((chernoff p p0 p1 (X s g v)
        (fun e g' => by simp only [X]; split_ifs <;> simp)
        (fun e g' => by simp only [X]; split_ifs <;> simp) V D hV ?_ hD hDV).trans d3)
      rw [X2 s g v hv]
      have := (abs_le.1 (hc s g v hv)).2
      linarith [hm s]
    · refine (pr_mono (F := fun _ => False) p0 fun c _ h => hv h.1).trans
        (le_trans (b := 0) (le_of_eq (by simp [pr])) (le_trans (by positivity) d3))) (by
    simpa using hδ)
  refine ⟨c, fun x y hxy => ?_, fun s g v hv => ?_⟩
  · have h1 : p s(x, y) (c s(x, y)) ≠ 0 := fun h => hc1.ne' (prod_eq_zero (mem_univ s(x, y)) h)
    rw [hp] at h1; dsimp only at h1
    rw [hA x y hxy.ne] at h1
    have h2 : ({g | nb (Φ x g) (Φ y g)} : Finset (Fin M)) ≠ ∅ :=
      card_ne_zero.1 (ha x y hxy).ne' |>.ne_empty
    rw [ite_eq_right h2] at h1
    by_contra h3
    refine h1 ?_
    rw [ite_eq_right]
    exact fun h4 => h3 (mem_filter.1 h4).2
  · have h1 := hc2 (s, g, v)
    dsimp only at h1
    rw [X1, X2 s g v hv] at h1
    have h2 := not_le.1 fun h => h1 ⟨hv, h⟩
    have h3 := abs_sub_le (#{y | J.Adj s y ∧ c s(s, y) = g ∧ Φ y g = v} : ℝ)
      (∑ y, (if J.Adj s y ∧ Φ y g = v then 1 / (av (Φ s) (Φ y) : ℝ) else 0))
      (J.degree s / (2 * M))
    linarith [hc s g v hv]

theorem sorteo {S : Type*} [Fintype S] (J : SimpleGraph S) {M K : ℕ} (hK : 256 ≤ K) (hM : 0 < M)
    (ν D δ : ℝ) (hr : 0 < Fintype.card S) (hν : (Fintype.card S : ℝ) ≤ ν)
    (hlog : Real.log K ≤ 2 * M / K) (hD : 0 ≤ D) (hDV : D ≤ ν / (4 * M))
    (d1 : 2 * Real.exp (-(M / (4 * K))) ≤ δ)
    (d2 : 2 * Real.exp (-(Fintype.card S / (4 * K))) ≤ δ)
    (d3 : 2 * Real.exp (-(D ^ 2 / (4 * (ν / M)))) ≤ δ)
    (hδ : ((Fintype.card S * Fintype.card S + (M + (Fintype.card S +
      Fintype.card S * (M * K))) : ℕ) : ℝ) * δ < 1) :
    ∃ (φ : Fin M → S → ℕ) (E : Fin M → S → S → Prop), (∀ g s, φ g s < K) ∧
      (∀ g s s', E g s s' → φ g s < φ g s') ∧
      (∀ s s', ∑ g, ((if E g s s' then 1 else 0) + if E g s' s then 1 else 0) =
        if J.Adj s s' then 1 else 0) ∧
      (∀ g s, (#{s' | E g s s'} : ℝ) ≤ J.degree s / (2 * M) + (2 * D + 4 * ν / (M * K))) ∧
      (∀ g s, (#{s' | E g s' s} : ℝ) ≤ J.degree s / (2 * M) + (2 * D + 4 * ν / (M * K))) ∧
      (∀ g, (#{s | φ g s + 1 = K} : ℝ) ≤ 2 * Fintype.card S / K) ∧
      ∀ g s, φ g s + 1 ≠ K →
        J.degree s / (2 * M) - (2 * D + 4 * ν / (M * K)) ≤ (#{s' | E g s s'} : ℝ) := by
  have hK' : (256 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hr' : (0 : ℝ) < Fintype.card S := by exact_mod_cast hr
  have h0 : 0 < ν := hr'.trans_le hν
  have hδ0 : 0 ≤ δ := le_trans (by positivity) d1
  have hνM : 0 < ν / M := by positivity
  have e1 : ν / (4 * M) = ν / M / 4 := by ring
  have e2 : 4 * ν / (M * K) ≤ ν / M / 64 := by
    have : 4 * ν / (M * K) = ν / M * (4 / K) := by ring
    rw [this, div_eq_mul_one_div (ν / M) 64]
    refine mul_le_mul_of_nonneg_left ?_ hνM.le
    rw [div_le_div_iff₀ hK0 (by norm_num)]; linarith
  have e3 : 0 ≤ 4 * ν / (M * K) := by positivity
  obtain ⟨Φ, a1, a2, a3⟩ := stage1 J (by omega) hM ν D δ hr hν hlog hD (by linarith) d1 d2 d3 hδ
  obtain ⟨c, c1, c2⟩ := stage2 J hM Φ (D + 4 * ν / (M * K)) (ν / M) D δ a1 a3 hνM (fun s => by
    have h1 : (J.degree s : ℝ) ≤ ν := le_trans (by
      exact_mod_cast (J.degree_lt_card_verts s).le) hν
    have h2 : (J.degree s : ℝ) / (2 * M) ≤ ν / M / 2 := by
      have : ν / M / 2 = ν / (2 * M) := by ring
      rw [this]; gcongr
    linarith) hD (by linarith) d3 (by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hδ0) hδ
    exact_mod_cast (by omega))
  have hd : ∀ s, (0 : ℝ) ≤ J.degree s / (2 * M) := fun s => by positivity
  obtain ⟨E, hE⟩ : ∃ E : Fin M → S → S → Prop, ∀ g s s', E g s s' ↔
      J.Adj s s' ∧ c s(s, s') = g ∧ (Φ s' g).1 = (Φ s g).1 + 1 := ⟨_, fun _ _ _ => Iff.rfl⟩
  have o1 : ∀ g s, (Φ s g).1 + 1 ≠ K →
      |(#{s' | E g s s'} : ℝ) - J.degree s / (2 * M)| ≤ D + (D + 4 * ν / (M * K)) :=
    fun g s h => by
      have h1 := (Φ s g).2
      convert c2 s g ⟨(Φ s g).1 + 1, by omega⟩ (.inl rfl) using 6 with s'
      simp only [hE, Fin.ext_iff]
  have o2 : ∀ g s, (Φ s g).1 ≠ 0 →
      |(#{s' | E g s' s} : ℝ) - J.degree s / (2 * M)| ≤ D + (D + 4 * ν / (M * K)) :=
    fun g s h => by
      have h1 := (Φ s g).2
      convert c2 s g ⟨(Φ s g).1 - 1, by omega⟩ (.inr (by dsimp only; omega)) using 6 with s'
      simp only [hE, Fin.ext_iff, J.adj_comm s' s, Sym2.eq_swap (a := s') (b := s)]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      omega
  refine ⟨fun g s => (Φ s g).1, E, fun g s => (Φ s g).2, fun g s s' h => by
      have := ((hE _ _ _).1 h).2.2; dsimp only; omega, fun s s' => ?_, fun g s => ?_,
    fun g s => ?_, fun g => a2 g, fun g s h => ?_⟩
  · by_cases h : J.Adj s s'
    · rw [sum_eq_single (c s(s, s')), ite_eq_left h]
      · rcases c1 s s' h with h1 | h1
        · rw [ite_eq_left ((hE _ _ _).2 ⟨h, rfl, h1⟩), ite_eq_right fun h2 => by
            have := ((hE _ _ _).1 h2).2.2; omega]
        · rw [ite_eq_left ((hE _ s' s).2 ⟨h.symm, by rw [Sym2.eq_swap], h1⟩),
            ite_eq_right fun h2 => by have := ((hE _ _ _).1 h2).2.2; omega]
      · intro g _ hg
        rw [ite_eq_right fun h2 => hg ((hE _ _ _).1 h2).2.1.symm,
          ite_eq_right fun h2 => hg (by rw [← ((hE _ _ _).1 h2).2.1, Sym2.eq_swap]), add_zero]
      · simp
    · rw [ite_eq_right h]
      refine sum_eq_zero fun g _ => ?_
      rw [ite_eq_right fun h2 => h ((hE _ _ _).1 h2).1,
        ite_eq_right fun h2 => h ((hE _ _ _).1 h2).1.symm, add_zero]
  · by_cases h : (Φ s g).1 + 1 = K
    · have : #{s' | E g s s'} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro s' _ h2
        have := (Φ s' g).2; have := ((hE _ _ _).1 h2).2.2; omega
      rw [this, Nat.cast_zero]; linarith [hd s]
    · have := (abs_le.1 (o1 g s h)).2; linarith
  · by_cases h : (Φ s g).1 = 0
    · have : #{s' | E g s' s} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro s' _ h2
        have := ((hE _ _ _).1 h2).2.2; omega
      rw [this, Nat.cast_zero]; linarith [hd s]
    · have := (abs_le.1 (o2 g s h)).2; linarith
  · have := (abs_le.1 (o1 g s h)).1; linarith

end Etapa2

section Cierre

theorem nums {n z l N K M : ℝ} (hl : 1 ≤ l) (hz : 1 ≤ z) (h3 : z ^ 3 = (n * l) ^ 2)
    (hn : 10 ^ 6 * z ≤ n) (N1 : 2000 * z ≤ N) (N2 : N ≤ 2000 * z + 1) (K1 : 256 * n / N ≤ K)
    (K2 : K ≤ 256 * n / N + 1) (M1 : 20 * (K * l) ≤ M) (M2 : M ≤ 20 * (K * l) + 1) :
    2000 ≤ N ∧ 400 * N ≤ n ∧ 256 ≤ K ∧ K ≤ n ∧ 256 * n ≤ K * N ∧ 700 * M ≤ N ∧
      2 * M * n ≤ N ^ 2 ∧ 327680 * (M * (n * l)) ≤ N ^ 2 ∧ 0 < M := by
  have hN : 2000 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hn0 : 0 < n := by linarith
  have h1 : 400 * N ≤ n := by linarith
  have h2 : 256 * n ≤ K * N := (div_le_iff₀ hN0).1 K1
  have h4 : K * N ≤ 256 * n + N := by
    have := mul_le_mul_of_nonneg_right K2 hN0.le
    rwa [add_mul, div_mul_cancel₀ _ hN0.ne', one_mul] at this
  have h5 : 256 ≤ K := by
    refine le_of_mul_le_mul_right (a := N) ?_ hN0
    linarith
  have h6 : K ≤ n := by
    refine le_of_mul_le_mul_right (a := N) ?_ hN0
    nlinarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = n * l := ⟨_, rfl⟩
  have hZn : n ≤ Z := by rw [hZ]; nlinarith
  have hZ0 : 0 < Z := by linarith
  rw [← hZ] at h3 ⊢
  have h7 : M * N ≤ 5141 * Z := by
    have a1 := mul_le_mul_of_nonneg_right M2 hN0.le
    have a2 : K * N * l ≤ (256 * n + N) * l := mul_le_mul_of_nonneg_right h4 (by linarith)
    have a3 : N * l ≤ n * l := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have a4 : (20 * (K * l) + 1) * N = 20 * (K * N * l) + N := by ring
    have a5 : (256 * n + N) * l = 256 * Z + N * l := by rw [hZ]; ring
    rw [← hZ] at a3
    linarith
  have h8 : 8 * 10 ^ 9 * Z ^ 2 ≤ N ^ 3 := by
    have := pow_le_pow_left₀ (by linarith) N1 3
    rw [mul_pow, h3] at this
    linarith
  have hM : 0 < M := lt_of_lt_of_le (by nlinarith) M1
  have h9 : 4 * 10 ^ 6 * Z ≤ N ^ 2 := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    have : 2000 * N ^ 3 ≤ N * N ^ 3 := mul_le_mul_of_nonneg_right hN (by positivity)
    nlinarith [sq_nonneg Z]
  have h10 : 327680 * (M * Z) ≤ N ^ 2 := by
    refine le_of_mul_le_mul_right (a := N) ?_ hN0
    have : M * N * Z ≤ 5141 * Z * Z := mul_le_mul_of_nonneg_right h7 hZ0.le
    nlinarith [sq_nonneg Z]
  refine ⟨hN, h1, h5, h6, h2, ?_, ?_, h10, hM⟩
  · refine le_of_mul_le_mul_right (a := N) ?_ hN0
    nlinarith
  · have : M * n ≤ M * Z := mul_le_mul_of_nonneg_left hZn hM.le
    have : 0 ≤ M * Z := by positivity
    linarith

theorem delta {n r M K : ℝ} (hn : 3 ≤ n) (r0 : 0 ≤ r) (M0 : 0 ≤ M) (K0 : 0 ≤ K) (r1 : r ≤ n)
    (M1 : M ≤ n) (K1 : K ≤ n) :
    (r * r + (M + (r + r * (M * K)))) * (2 * Real.exp (-(5 * Real.log n))) < 1 := by
  have hn0 : 0 < n := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = Real.exp (-(5 * Real.log n)) := ⟨_, rfl⟩
  have x0 : 0 < x := hx ▸ Real.exp_pos _
  have h4 : x * n ^ 5 = 1 := by
    have : n ^ 5 = Real.exp (5 * Real.log n) := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hn0]
    rw [this, hx, ← Real.exp_add]; simp
  have c3 : r * r ≤ n * n := mul_le_mul r1 r1 r0 hn0.le
  have c4 : r * (M * K) ≤ n * (n * n) :=
    mul_le_mul r1 (mul_le_mul M1 K1 K0 hn0.le) (by positivity) hn0.le
  have c6 : 1 * n ≤ n * n := mul_le_mul_of_nonneg_right (by linarith) hn0.le
  have c5 : 1 * (n * n) ≤ n * (n * n) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 : r * r + (M + (r + r * (M * K))) ≤ 4 * (n * (n * n)) := by linarith
  rw [← hx]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h5 (by positivity)) ?_
  refine lt_of_mul_lt_mul_right (a := n ^ 2) ?_ (by positivity)
  have h7 : 4 * (n * (n * n)) * (2 * x) * n ^ 2 = 8 * (x * n ^ 5) := by ring
  rw [h7, h4]; nlinarith

theorem hyps {n l N K M r D : ℝ} (hl : 1 ≤ l) (b1 : 2000 ≤ N) (b2 : 400 * N ≤ n) (b3 : 256 ≤ K)
    (b5 : 256 * n ≤ K * N) (b6 : 700 * M ≤ N) (b8 : 327680 * (M * (n * l)) ≤ N ^ 2) (b9 : 0 < M)
    (M1 : 20 * (K * l) ≤ M) (hr : r + (N + 1) = n) (hD : D = N / (128 * M)) :
    0 ≤ D ∧ l ≤ 2 * M / K ∧ D ≤ n / (4 * M) ∧ 5 * l ≤ M / (4 * K) ∧ 5 * l ≤ r / (4 * K) ∧
      5 * l ≤ D ^ 2 / (4 * (n / M)) ∧ 32 * ((2 * D + 4 * n / (M * K)) * M) ≤ N := by
  have hK0 : 0 < K := by linarith
  have hn0 : 0 < n := by linarith
  have hN0 : 0 < N := by linarith
  have hKl : 0 < K * l := by positivity
  refine ⟨by rw [hD]; positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hK0]; linarith
  · have : D = N / 32 / (4 * M) := by rw [hD]; field_simp; norm_num
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [le_div_iff₀ (by positivity)]; linarith
  · have h4 : D ^ 2 / (4 * (n / M)) = N ^ 2 / (65536 * (M * n)) := by
      rw [hD]; field_simp; norm_num
    rw [h4, le_div_iff₀ (by positivity)]; linarith
  · have h4 : (2 * D + 4 * n / (M * K)) * M = N / 64 + 4 * (n / K) := by rw [hD]; field_simp; ring
    have h5 : 256 * (n / K) ≤ N := by
      rw [← mul_div_assoc, div_le_iff₀ hK0]; linarith
    rw [h4]; linarith

theorem tercera {r N M K W Λ R c S : ℝ} (hr : 2 ≤ r) (hN : 0 < N) (hNr : N ≤ r) (hM : 0 < M)
    (hK : 0 < K) (b5 : 256 * r ≤ K * N) (b6 : 700 * M ≤ N) (hW : r - 1 ≤ 2 * (W * M)) (hW0 : 0 ≤ W)
    (h0 : 0 ≤ Λ) (hΛ : 32 * (Λ * M) ≤ N) (hR : R ≤ W + Λ + 5) (c0 : 0 ≤ c) (hc : c ≤ 2 * r / K)
    (hS : r * (W - 3 - Λ) - c * (W - 3 - Λ) ≤ S) : R * r ≤ S + R * N := by
  have h1 : 700 * (W * M) ≤ W * N := by
    have := mul_le_mul_of_nonneg_left b6 hW0; linarith
  have h2 : r ≤ 4 * (W * M) := by linarith
  have h3 : 8 * (r * Λ) ≤ W * N := by
    have g1 := mul_le_mul_of_nonneg_right h2 h0
    have g2 := mul_le_mul_of_nonneg_left hΛ hW0
    linarith
  have h4 : 128 * (2 * r / K * W) ≤ W * N := by
    have : 128 * (2 * r / K) ≤ N := by rw [← mul_div_assoc, div_le_iff₀ hK]; linarith
    have := mul_le_mul_of_nonneg_left this hW0
    linarith
  have h5 : c * (W - 3 - Λ) ≤ 2 * r / K * W :=
    (mul_le_mul_of_nonneg_left (by linarith : W - 3 - Λ ≤ W) c0).trans
      (mul_le_mul_of_nonneg_right hc hW0)
  have h6 : R * (r - N) ≤ (W + Λ + 5) * (r - N) := mul_le_mul_of_nonneg_right hR (by linarith)
  have h7 : 0 ≤ (Λ + 5) * N := by positivity
  linarith

theorem deg_split {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Finset V)
    (hT : ∀ t ∈ T, ∀ v, G.Adj t v ↔ v ≠ t) (J : SimpleGraph {v // v ∉ T})
    (hJ : ∀ s s', J.Adj s s' ↔ G.Adj s.1 s'.1) (s : {v // v ∉ T}) :
    G.degree s.1 = J.degree s + #T := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
    neighborFinset_eq_filter, card_filter, card_filter, ← sum_add_sum_compl T, add_comm,
    sum_subtype (p := fun v => v ∉ T) (Tᶜ) fun _ => mem_compl]
  congr 1
  · exact sum_congr rfl fun w _ => by simp only [hJ]
  · rw [card_eq_sum_ones]
    refine sum_congr rfl fun t ht => ite_eq_left ((G.adj_comm _ _).1 ((hT t ht s.1).2 ?_))
    rintro h; exact s.2 (h ▸ ht)

theorem univ_adj {V : Type*} [Fintype V] (G : SimpleGraph V) (t : V)
    (h : G.degree t + 1 = Fintype.card V) (v : V) : G.Adj t v ↔ v ≠ t := by
  have h1 : G.neighborFinset t = univ.erase t := by
    refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · rw [mem_neighborFinset] at hv; exact mem_erase.2 ⟨hv.ne', mem_univ _⟩
    · rw [card_erase_of_mem (mem_univ t), card_univ, card_neighborFinset_eq_degree]; omega
  rw [← mem_neighborFinset, h1]; simp

theorem arma {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Finset V)
    (hT : ∀ t ∈ T, ∀ v, G.Adj t v ↔ v ≠ t) {n N P r M K : ℕ} (hn : n = Fintype.card V)
    (hN : #T = N + 1) (hP : P = n / 2) (a : V → ℕ)
    (ha : ∀ v, a v ≤ 3 ∧ a v % 2 = G.degree v % 2 ∧ G.degree v + a v ≤ 2 * P)
    (hs : ∑ v, a v = 2 * P) (hM0 : 0 < M) (J : SimpleGraph {v // v ∉ T})
    (hJ : ∀ s s', J.Adj s s' ↔ G.Adj s.1 s'.1)
    (hd : ∀ s : {v // v ∉ T}, G.degree s.1 = J.degree s + (N + 1))
    (hr : r = Fintype.card {v // v ∉ T}) (hrn : r + (N + 1) = n) (Λ : ℝ)
    (φ : Fin M → {v // v ∉ T} → ℕ) (E : Fin M → {v // v ∉ T} → {v // v ∉ T} → Prop)
    (f1 : ∀ g s, φ g s < K) (f2 : ∀ g s s', E g s s' → φ g s < φ g s')
    (f3 : ∀ s s', ∑ g, ((if E g s s' then 1 else 0) + if E g s' s then 1 else 0) =
        if J.Adj s s' then 1 else 0)
    (f4 : ∀ g s, (#{s' | E g s s'} : ℝ) ≤ J.degree s / (2 * M) + Λ)
    (f5 : ∀ g s, (#{s' | E g s' s} : ℝ) ≤ J.degree s / (2 * M) + Λ)
    (f6 : ∀ g, (#{s | φ g s + 1 = K} : ℝ) ≤ 2 * Fintype.card {v // v ∉ T} / K)
    (f7 : ∀ g s, φ g s + 1 ≠ K → J.degree s / (2 * M) - Λ ≤ (#{s' | E g s s'} : ℝ))
    (b1 : (2000 : ℝ) ≤ N) (b2 : 400 * (N : ℝ) ≤ n) (b3 : (256 : ℝ) ≤ K)
    (b5 : 256 * (n : ℝ) ≤ K * N) (b6 : 700 * (M : ℝ) ≤ N) (b7 : 2 * (M : ℝ) * n ≤ N ^ 2)
    (b9 : (0 : ℝ) < M) (hΛ0 : 0 ≤ Λ) (k6 : 32 * (Λ * M) ≤ N) : Splits G P := by
  have hrn' : (r : ℝ) + (N + 1) = n := by exact_mod_cast hrn
  have b10 : (r : ℝ) ≤ n := by linarith
  have hK0 : (0 : ℝ) < K := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hP1 : 2 * P ≤ n := by omega
  have hP2 : n ≤ 2 * P + 1 := by omega
  have hP1' : 2 * (P : ℝ) ≤ n := by exact_mod_cast hP1
  have hP2' : (n : ℝ) ≤ 2 * P + 1 := by exact_mod_cast hP2
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (2 * P - N - 1) / (2 * M) := ⟨_, rfl⟩
  have hWM : 2 * (W * M) = 2 * P - N - 1 := by rw [hW]; field_simp
  have hW0 : 0 ≤ W := by rw [hW]; exact div_nonneg (by linarith) (by positivity)
  obtain ⟨R, R1, R2⟩ : ∃ R : ℕ, W + Λ + 4 ≤ R ∧ (R : ℝ) ≤ W + Λ + 5 := by
    have h4 : 0 ≤ W + Λ := by linarith
    refine ⟨⌈W + Λ⌉₊ + 4, ?_, ?_⟩
    · push_cast; linarith [Nat.le_ceil (W + Λ)]
    · push_cast; linarith [Nat.ceil_lt_add_one h4]
  have q1 : ∀ s : {v // v ∉ T}, (J.degree s : ℝ) / (2 * M) +
      ((2 * P - G.degree s.1 - a s.1) / 2 / M : ℕ) ≤ W := fun s => by
    have h4 := Nat.div_mul_le_self ((2 * P - G.degree s.1 - a s.1) / 2) M
    have h5 := (ha s.1).2.2
    have h6 := hd s
    have h7 : J.degree s + 2 * ((2 * P - G.degree s.1 - a s.1) / 2 / M * M) + (N + 1) ≤ 2 * P := by
      omega
    have h8 : (J.degree s : ℝ) + 2 * (((2 * P - G.degree s.1 - a s.1) / 2 / M : ℕ) * M) + (N + 1) ≤
      2 * P := by exact_mod_cast h7
    rw [hW, div_add' _ _ _ (by positivity)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  have q2 : ∀ s : {v // v ∉ T}, W - 3 ≤ (J.degree s : ℝ) / (2 * M) +
      ((2 * P - G.degree s.1 - a s.1) / 2 / M : ℕ) := fun s => by
    have h4 := Nat.lt_div_mul_add (a := (2 * P - G.degree s.1 - a s.1) / 2) hM0
    have h5 := ha s.1
    have h6 := hd s
    have h7 : 2 * P ≤ J.degree s + 2 * ((2 * P - G.degree s.1 - a s.1) / 2 / M * M) + (N + 1) +
        2 * M + 4 := by
      omega
    have h8 : 2 * (P : ℝ) ≤ J.degree s + 2 * (((2 * P - G.degree s.1 - a s.1) / 2 / M : ℕ) * M) +
      (N + 1) + 2 * M + 4 := by exact_mod_cast h7
    have h9 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
    rw [hW, div_add' _ _ _ (by positivity), sub_le_iff_le_add, div_add' _ _ _ (by positivity)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  refine groups G T hT hN (by rw [← hn, hP]) a ha hs hM0 K R φ f1 E
    f2 (fun s s' => (f3 s s').trans (by simp only [hJ])) (fun g s => ?_) (fun g s => ?_)
    (fun g => ?_) ?_ ?_ ?_ ?_
  · have : ((#{s' | E g s s'} + (2 * P - G.degree s.1 - a s.1) / 2 / M + 4 : ℕ) : ℝ) ≤ R := by
      push_cast; linarith [f4 g s, q1 s]
    exact_mod_cast this
  · have : ((#{s' | E g s' s} + (2 * P - G.degree s.1 - a s.1) / 2 / M + 4 : ℕ) : ℝ) ≤ R := by
      push_cast; linarith [f5 g s, q1 s]
    exact_mod_cast this
  · rw [← hr]
    have g1 : ∀ s, (W - 3 - Λ) - (if φ g s + 1 = K then W - 3 - Λ else 0) ≤
        ((#{s' | E g s s'} + (2 * P - G.degree s.1 - a s.1) / 2 / M : ℕ) : ℝ) := fun s => by
      split_ifs with h
      · rw [sub_self]; exact Nat.cast_nonneg _
      · push_cast; linarith [f7 g s h, q2 s]
    have g2 := sum_le_sum fun s (_ : s ∈ univ) => g1 s
    rw [sum_sub_distrib, sum_const, card_univ, ← hr, nsmul_eq_mul, ← sum_filter, sum_const,
      nsmul_eq_mul] at g2
    have g3 := f6 g
    rw [← hr] at g3
    have g4 := tercera (by linarith) hN0 (by linarith) b9 hK0 (by linarith) b6 (by linarith) hW0 hΛ0
      k6 R2 (Nat.cast_nonneg _) g3 g2
    exact_mod_cast g4
  · have : ((M * R : ℕ) : ℝ) ≤ P := by
      push_cast
      have := mul_le_mul_of_nonneg_left R2 b9.le
      linarith
    exact_mod_cast this
  · rw [← hr]
    have : ((2 * (M * r) : ℕ) : ℝ) ≤ ((N + 1) * N : ℕ) := by
      push_cast
      have : (M : ℝ) * r ≤ M * n := mul_le_mul_of_nonneg_left b10 b9.le
      linarith
    exact_mod_cast this
  · rw [← hr]
    have h4 : ((r / (M * 2) : ℕ) : ℝ) ≤ W + 1 := by
      refine Nat.cast_div_le.trans ?_
      push_cast
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM0
      linarith
    have : ((r / (M * 2) + 1 : ℕ) : ℝ) ≤ R := by push_cast; linarith
    exact_mod_cast this
  · rw [← hr]
    have : ((N + 2 : ℕ) : ℝ) < r := by push_cast; linarith
    exact_mod_cast this

theorem big {V : Type*} [Fintype V] (G : SimpleGraph V) {z : ℝ}
    (hl : 1 ≤ Real.log (Fintype.card V)) (hz : 1 ≤ z)
    (h3 : z ^ 3 = (Fintype.card V * Real.log (Fintype.card V)) ^ 2)
    (hU : 10 ^ 6 * z ≤ (#{v : V | G.degree v + 1 = Fintype.card V} : ℝ))
    (hG : #G.edgeFinset ≤ Fintype.card V / 2 * (Fintype.card V - 1)) :
    p G ≤ Fintype.card V / 2 := by
  rcases ends G hG with h | ⟨a, ha, hs⟩
  · exact h
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card V := ⟨_, rfl⟩
  obtain ⟨l, hl'⟩ : ∃ l, l = Real.log n := ⟨_, rfl⟩
  rw [← hn, ← hl'] at hl h3
  have hUn : (#{v : V | G.degree v + 1 = Fintype.card V} : ℝ) ≤ n := by
    rw [hn]; exact_mod_cast card_le_univ _
  have hCn : 10 ^ 6 * z ≤ n := hU.trans hUn
  obtain ⟨N, N1, N2⟩ : ∃ N : ℕ, 2000 * z ≤ N ∧ (N : ℝ) ≤ 2000 * z + 1 :=
    ⟨⌈2000 * z⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  obtain ⟨K, K1, K2⟩ : ∃ K : ℕ, 256 * (n : ℝ) / N ≤ K ∧ (K : ℝ) ≤ 256 * n / N + 1 :=
    ⟨⌈256 * (n : ℝ) / N⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  obtain ⟨M, M1, M2⟩ : ∃ M : ℕ, 20 * (K * l) ≤ M ∧ (M : ℝ) ≤ 20 * (K * l) + 1 :=
    ⟨⌈20 * (K * l)⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := nums hl hz h3 hCn N1 N2 K1 K2 M1 M2
  obtain ⟨T, hTU, hN⟩ := exists_subset_card_eq (s := ({v | G.degree v + 1 = Fintype.card V} :
    Finset V)) (n := N + 1) (by
      have : ((N + 1 : ℕ) : ℝ) ≤ #{v : V | G.degree v + 1 = Fintype.card V} := by
        push_cast; linarith
      exact_mod_cast this)
  have hT : ∀ t ∈ T, ∀ v, G.Adj t v ↔ v ≠ t := fun t ht =>
    univ_adj G t (mem_filter.1 (hTU ht)).2
  obtain ⟨J, hJ⟩ : ∃ J : SimpleGraph {v // v ∉ T}, ∀ s s', J.Adj s s' ↔ G.Adj s.1 s'.1 :=
    ⟨G.comap Subtype.val, fun _ _ => Iff.rfl⟩
  have hd : ∀ s : {v // v ∉ T}, G.degree s.1 = J.degree s + (N + 1) := fun s => by
    rw [deg_split G T hT J hJ s, hN]
  obtain ⟨r, hr⟩ : ∃ r, r = Fintype.card {v // v ∉ T} := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = n / 2 := ⟨_, rfl⟩
  have hrn : r + (N + 1) = n := by
    have := Fintype.card_subtype_compl fun v => v ∈ T
    have h4 := card_le_univ T
    rw [Fintype.card_coe] at this
    rw [hr, hn, ← hN]
    have h5 : Fintype.card {v // v ∉ T} = Fintype.card V - #T := this
    omega
  have hrn' : (r : ℝ) + (N + 1) = n := by exact_mod_cast hrn
  have hM0 : 0 < M := by exact_mod_cast b9
  have hK0 : (0 : ℝ) < K := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hr0 : (0 : ℝ) < r := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = N / (128 * M) := ⟨_, rfl⟩
  have b10 : (r : ℝ) ≤ n := by linarith
  obtain ⟨hD0, k1, k2, k3, k4, k5, k6⟩ := hyps hl b1 b2 b3 b5 b6 b8 b9 M1 hrn' hD
  have ex : ∀ x : ℝ, 5 * l ≤ x → 2 * Real.exp (-x) ≤ 2 * Real.exp (-(5 * l)) := fun x hx => by
    have := Real.exp_le_exp.2 (neg_le_neg hx); linarith
  have hδ := delta (n := n) (r := r) (M := M) (K := K) (by linarith) hr0.le b9.le hK0.le b10
    (by linarith) b4
  rw [← hl'] at hδ
  obtain ⟨φ, E, f1, f2, f3, f4, f5, f6, f7⟩ := sorteo J (M := M) (K := K) (by exact_mod_cast b3) hM0
    n D (2 * Real.exp (-(5 * l))) (by rw [← hr]; exact_mod_cast hr0) (by rw [← hr]; exact b10)
    (le_trans (by rw [hl']; exact Real.log_le_log hK0 b4) k1) hD0 k2 (ex _ k3)
    (by rw [← hr]; exact ex _ k4) (ex _ k5) (by rw [← hr]; push_cast; exact hδ)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 2 * D + 4 * n / (M * K) := ⟨_, rfl⟩
  rw [← hΛ] at f4 f5 f7 k6
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  rw [← hn] at ha hs
  rw [← hP] at ha hs
  exact (p_le G _).2 ⟨P, by rw [← hn, hP], arma G T hT hn hN hP a ha hs hM0 J hJ hd hr hrn Λ φ E f1
    f2 f3 f4 f5 f6 f7 b1 b2 b3 b5 b6 b7 b9 hΛ0 k6⟩

end Cierre

theorem universal_vertices :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      C * ((Fintype.card V : ℝ) * Real.log (Fintype.card V)) ^ (2 / 3 : ℝ) ≤
          (#{v : V | G.degree v + 1 = Fintype.card V} : ℝ) →
        (p G ≤ Fintype.card V / 2 ↔
          #G.edgeFinset ≤ Fintype.card V / 2 * (Fintype.card V - 1)) := by
  refine ⟨10 ^ 6, by norm_num, fun V _ G h => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · obtain ⟨j, hj, h2⟩ := (p_le G _).1 h1
    exact (splits_card G h2).trans (Nat.mul_le_mul_right _ hj)
  rcases Nat.lt_or_ge (Fintype.card V) 2 with h2 | h2
  · refine (p_le G _).2 ⟨0, Nat.zero_le _, Fin.elim0, Fin.elim0, fun i => i.elim0,
      fun i => i.elim0, fun e he => ?_⟩
    have := mem_edgeFinset.2 he
    have h3 : #G.edgeFinset = 0 := by
      have : Fintype.card V / 2 = 0 := by omega
      rw [this, zero_mul] at h1; omega
    rw [card_eq_zero.1 h3] at this
    exact absurd this (notMem_empty _)
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card V := ⟨_, rfl⟩
  have hn2 : 2 ≤ n := by rw [hn]; exact_mod_cast h2
  have hl0 : 0.69 < Real.log n :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hn2)
  obtain ⟨z, hz⟩ : ∃ z, z = (n * Real.log n) ^ (2 / 3 : ℝ) := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have h3 : z ^ 3 = (n * Real.log n) ^ 2 := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    norm_num
  rw [← hn, ← hz] at h
  have h4 : 10 ^ 6 * z ≤ n := h.trans (by rw [hn]; exact_mod_cast card_le_univ _)
  have h5 : 3 ≤ n := by
    have h6 := pow_le_pow_left₀ (by positivity) h4 3
    rw [mul_pow, h3] at h6
    by_contra! h7
    have h8 : (0.69 : ℝ) ^ 2 ≤ Real.log n ^ 2 := pow_le_pow_left₀ (by norm_num) hl0.le 2
    have h9 : n ^ 2 * (0.69 : ℝ) ^ 2 ≤ n ^ 2 * Real.log n ^ 2 :=
      mul_le_mul_of_nonneg_left h8 (by positivity)
    nlinarith [sq_nonneg n]
  have h6 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h7 : 1 ≤ z := by
    by_contra! h8
    have h9 : z ^ 3 < 1 := pow_lt_one₀ hz0 h8 (by norm_num)
    have : 1 ≤ n * Real.log n := by nlinarith
    nlinarith
  exact big G (by rwa [← hn]) h7 (by rw [← hn]; exact h3) h h1

end Erdos583
