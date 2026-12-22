import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open Finset SimpleGraph
open scoped Classical

namespace Erdos583

def Splits {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (a b : Fin k → V) (w : ∀ i, G.Walk (a i) (b i)),
    (∀ i, (w i).IsPath ∧ 0 < (w i).length) ∧ ∀ e ∈ G.edgeSet, ∃! i, e ∈ (w i).edges

noncomputable def p {V : Type*} (G : SimpleGraph V) : ℕ := sInf {k | Splits G k}

def Robust {V : Type*} [Fintype V] (G : SimpleGraph V) (ν τ : ℝ) : Prop :=
  ∀ S : Finset V, τ * Fintype.card V ≤ #S → (#S : ℝ) ≤ (1 - τ) * Fintype.card V →
    #S + ν * Fintype.card V ≤ #{v | ν * Fintype.card V ≤ (#{u ∈ S | G.Adj v u} : ℝ)}

def PengWu : Prop :=
  ∀ (c : ℝ) (L : ℕ) (ν τ : ℝ), 0 < c → 2 ≤ L → 0 < ν → ν ≤ τ → τ ≤ c / 100 →
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), n₀ ≤ Fintype.card V →
      Robust G ν τ → (∀ v, c * Fintype.card V ≤ G.degree v) →
      ∀ (P : ℕ) (a : V → ℕ), 1 ≤ P → (∀ v, a v ≤ L) → (∀ v, a v % 2 = G.degree v % 2) →
        ∑ v, a v = 2 * P → (∀ v, G.degree v + a v ≤ 2 * P) →
        ∃ (x y : Fin P → V) (w : ∀ i, G.Walk (x i) (y i)),
          (∀ i, (w i).IsPath ∧ 0 < (w i).length) ∧ (∀ e ∈ G.edgeSet, ∃! i, e ∈ (w i).edges) ∧
          ∀ v, #{i | x i = v} + #{i | y i = v} = a v

section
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

end

section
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

end

section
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

end

section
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

end

section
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

end

section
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

end

section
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

end

section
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

end

section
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

theorem many_full (G : SimpleGraph V) (hn : Odd (Fintype.card V))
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

end

section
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

theorem ed_le_one {e : Sym2 V} {l : List V} (h : l.Nodup) : ed e l ≤ 1 := by
  induction l with
  | nil => simp [ed]
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [ed]
    by_cases h' : lk a e l.head? = 0
    · rw [h']; exact ih h.2
    · have h1 : ed e l = 0 := by
        by_contra h2
        rcases l with _ | ⟨b, l⟩
        · simp [ed] at h2
        · simp only [lk, List.head?_cons, Option.map_some, Option.some.injEq, ite_eq_right_iff,
            one_ne_zero, imp_false, not_not] at h'
          subst h'
          exact h.1 (ed_ne_zero h2).1
      rw [h1, zero_add, lk]; split_ifs <;> simp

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

theorem pairs (F : Finset V) (u : V) (hu : u ∈ F) (k : ℕ) (R : Finset V) (a : ℕ)
    (hR : ∀ x ∈ R, x ∉ F) (hk : #R = a + 2 * k) :
    ∃ M : Multiset (List V), (∀ l ∈ M, l.Nodup ∧ l.length ≤ 4 ∧ (∃ x ∉ F, l.head? = some x) ∧
        ∃ v ∈ F, v ∈ l) ∧
      (∀ e, tot (ed e) M = ∑ x ∈ R, if s(u, x) = e then 1 else 0) ∧
      ∀ v ∈ F, tot (en (some v)) M = if v = u then a else 0 := by
  induction k generalizing R with
  | zero =>
    refine ⟨R.val.map fun x => [x, u], ?_, fun e => ?_, fun v hv => ?_⟩
    · simp only [Multiset.mem_map, mem_val]
      rintro _ ⟨x, hx, rfl⟩
      have := hR x hx
      exact ⟨by simp; rintro rfl; exact this hu, by simp, ⟨x, this, rfl⟩, u, hu, by simp⟩
    · simp [tot, ed, lk, Sym2.eq_swap]
    · have h1 : ∀ x ∈ R, en (some v) [x, u] = if v = u then 1 else 0 := fun x hx => by
        have : x ≠ v := by rintro rfl; exact hR x hx hv
        simp [en, this, this.symm, eq_comm]
      simp only [tot, Multiset.map_map, Function.comp_def, sum_map_val]
      rw [sum_congr rfl h1]; simp [hk]
  | succ k ih =>
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (by omega : 1 < #R)
    have h1 : #((R.erase x).erase y) = a + 2 * k := by
      rw [card_erase_of_mem (mem_erase.2 ⟨hxy.symm, hy⟩), card_erase_of_mem hx]; omega
    obtain ⟨M, h2, h3, h4⟩ := ih _ (fun z hz => hR z (mem_of_mem_erase (mem_of_mem_erase hz))) h1
    have hxu : x ≠ u := by rintro rfl; exact hR x hx hu
    have hyu : y ≠ u := by rintro rfl; exact hR y hy hu
    refine ⟨[x, u, y] ::ₘ M, ?_, fun e => ?_, fun v hv => ?_⟩
    · simp only [Multiset.mem_cons, forall_eq_or_imp]
      exact ⟨⟨by simp [hxy, hxu, hyu.symm], by simp, ⟨x, hR x hx, rfl⟩, u, hu, by simp⟩, h2⟩
    · rw [tot_cons, h3, ← add_sum_erase R _ hx, ← add_sum_erase (R.erase x) _
        (mem_erase.2 ⟨hxy.symm, hy⟩)]
      simp [ed, lk, Sym2.eq_swap (a := x)]; ring
    · have h5 : x ≠ v := by rintro rfl; exact hR x hx hv
      have h6 : y ≠ v := by rintro rfl; exact hR y hy hv
      rw [tot_cons, h4 v hv]; simp [en, h5, h6]

theorem inner (G : SimpleGraph V) [Fintype V] (F : Finset V) (D : Finset (Sym2 V))
    (hD : ∀ x y, s(x, y) ∈ D → x ≠ y ∧ x ∈ F ∧ #{v | s(x, v) ∈ D} < #{v | v ∉ F ∧ G.Adj x v}) :
    ∃ (r : Finset (V × V)) (M : Multiset (List V)),
      (∀ q ∈ r, q.1 ∈ F ∧ q.2 ∉ F ∧ G.Adj q.1 q.2) ∧
      (∀ x, #{v | (x, v) ∈ r} = #{v | s(x, v) ∈ D}) ∧
      (∀ l ∈ M, l.Nodup ∧ l.length ≤ 4 ∧ (∃ x ∉ F, l.head? = some x) ∧ ∃ v ∈ F, v ∈ l) ∧
      (∀ e, tot (ed e) M = (if e ∈ D then 1 else 0) + ∑ q ∈ r, if s(q.1, q.2) = e then 1 else 0) ∧
      ∀ v ∈ F, tot (en (some v)) M = 0 := by
  induction D using Finset.induction_on with
  | empty => exact ⟨∅, 0, by simp [tot]⟩
  | insert e D he ih =>
    induction e with | _ x y
    have hd : ∀ v, #{u | s(v, u) ∈ D} ≤ #{u | s(v, u) ∈ insert s(x, y) D} := fun v =>
      card_le_card fun u => by simp; tauto
    obtain ⟨r, M, h1, h2, h3, h4, h5⟩ := ih fun u v h => by
      have := hD u v (mem_insert_of_mem h)
      exact ⟨this.1, this.2.1, (hd u).trans_lt this.2.2⟩
    obtain ⟨hxy, hxF, hx⟩ := hD x y (mem_insert_self _ _)
    obtain ⟨-, hyF, hy⟩ := hD y x (by rw [Sym2.eq_swap]; exact mem_insert_self _ _)
    have hx' : (univ.filter fun v => s(x, v) ∈ insert s(x, y) D) =
        insert y (univ.filter fun v => s(x, v) ∈ D) := by
      ext v; simp [hxy]
    have hy' : (univ.filter fun v => s(y, v) ∈ insert s(x, y) D) =
        insert x (univ.filter fun v => s(y, v) ∈ D) := by
      ext v; simp [hxy.symm]
    have he' := he
    rw [Sym2.eq_swap] at he'
    rw [hx', card_insert_of_notMem (by simpa using he), ← h2 x] at hx
    rw [hy', card_insert_of_notMem (by simpa using he'), ← h2 y] at hy
    obtain ⟨p, hp, hp'⟩ := exists_mem_notMem_of_card_lt_card (by omega :
      #{v | (x, v) ∈ r} < #{v | v ∉ F ∧ G.Adj x v})
    obtain ⟨q, hq, hq'⟩ := exists_mem_notMem_of_card_lt_card
      (s := insert p (univ.filter fun v => (y, v) ∈ r)) (t := univ.filter fun v => v ∉ F ∧ G.Adj y v)
      ((card_insert_le _ _).trans_lt hy)
    simp only [mem_filter, mem_univ, true_and, mem_insert, not_or] at hp hp' hq hq'
    have a1 : p ≠ x := by rintro rfl; exact hp.1 hxF
    have a2 : p ≠ y := by rintro rfl; exact hp.1 hyF
    have a3 : q ≠ x := by rintro rfl; exact hq.1 hxF
    have a4 : q ≠ y := by rintro rfl; exact hq.1 hyF
    have hyq : (y, q) ∉ r := hq'.2
    have hxp : (x, p) ∉ insert (y, q) r := by simp [hp', hxy]
    refine ⟨insert (x, p) (insert (y, q) r), [p, x, y, q] ::ₘ M, ?_, fun v => ?_, ?_, fun e => ?_,
      fun v hv => ?_⟩
    · simp only [mem_insert, forall_eq_or_imp]
      exact ⟨⟨hxF, hp⟩, ⟨hyF, hq⟩, h1⟩
    · by_cases hvx : v = x
      · subst hvx
        rw [hx', card_insert_of_notMem (by simpa using he), ← h2 v,
          ← card_insert_of_notMem (a := p) (s := {u | (v, u) ∈ r}) (by simpa using hp')]
        congr 1; ext u; simp [hxy]
      by_cases hvy : v = y
      · subst hvy
        rw [hy', card_insert_of_notMem (by simpa using he'), ← h2 v,
          ← card_insert_of_notMem (a := q) (s := {u | (v, u) ∈ r}) (by simpa using hyq)]
        congr 1; ext u; simp [hxy.symm]
      · have := h2 v
        simpa [hvx, hvy] using this
    · simp only [Multiset.mem_cons, forall_eq_or_imp]
      exact ⟨⟨by simp [a1, a2, a3.symm, a4.symm, hxy, hq'.1, Ne.symm hq'.1], by simp,
        ⟨p, hp.1, rfl⟩, x, hxF, by simp⟩, h3⟩
    · rw [tot_cons, h4, sum_insert hxp, sum_insert hyq]
      have : ed e [p, x, y, q] = (if s(x, p) = e then 1 else 0) + (if s(x, y) = e then 1 else 0) +
          if s(y, q) = e then 1 else 0 := by
        simp [ed, lk, Sym2.eq_swap (a := p)]; ring
      rw [this]
      by_cases h : e = s(x, y)
      · subst h; simp [he]; ring
      · simp [h, Ne.symm h]; ring
    · have b1 : p ≠ v := by rintro rfl; exact hp.1 hv
      have b2 : q ≠ v := by rintro rfl; exact hq.1 hv
      rw [tot_cons, h5 v hv]; simp [en, b1, b2]

end

section
variable {V : Type*} [Fintype V]

theorem tot_add {X : Type*} (f : List X → ℕ) (A B : Multiset (List X)) :
    tot f (A + B) = tot f A + tot f B := by simp [tot]

theorem tot_sum {X ι : Type*} (f : List X → ℕ) (S : Finset ι) (A : ι → Multiset (List X)) :
    tot f (∑ i ∈ S, A i) = ∑ i ∈ S, tot f (A i) := by
  induction S using Finset.induction_on with
  | empty => simp [tot]
  | insert i S hi ih => rw [sum_insert hi, sum_insert hi, tot_add, ih]

theorem deg_split (G : SimpleGraph V) (F : Finset V) (u : V) :
    #{v ∈ F | G.Adj u v} + #{v | v ∉ F ∧ G.Adj u v} = G.degree u := by
  rw [← card_neighborFinset_eq_degree, ← card_union_of_disjoint]
  · congr 1; ext v; simp; tauto
  · rw [Finset.disjoint_left]; simp; tauto

theorem items (G : SimpleGraph V) (F : Finset V) (a : V → ℕ)
    (h1 : ∀ u ∈ F, a u ≤ G.degree u ∧ a u % 2 = G.degree u % 2)
    (h2 : ∀ u ∈ F, #{v ∈ F | G.Adj u v} = 0 ∨ 2 * #{v ∈ F | G.Adj u v} + a u < G.degree u) :
    ∃ M : Multiset (List V),
      (∀ l ∈ M, l.Nodup ∧ l.length ≤ 4 ∧ (∃ x ∉ F, l.head? = some x) ∧ ∃ v ∈ F, v ∈ l) ∧
      (∀ x y, tot (ed s(x, y)) M = if G.Adj x y ∧ (x ∈ F ∨ y ∈ F) then 1 else 0) ∧
      ∀ u ∈ F, tot (en (some u)) M = a u := by
  let D : Finset (Sym2 V) := {e | ∃ x y, x ∈ F ∧ y ∈ F ∧ G.Adj x y ∧ e = s(x, y)}
  have hD : ∀ x y, s(x, y) ∈ D ↔ x ∈ F ∧ y ∈ F ∧ G.Adj x y := fun x y => by
    simp only [D, mem_filter, mem_univ, true_and, Sym2.eq_iff]
    constructor
    · rintro ⟨a, b, h1, h2, h3, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      exacts [⟨h1, h2, h3⟩, ⟨h2, h1, h3.symm⟩]
    · exact fun ⟨h1, h2, h3⟩ => ⟨x, y, h1, h2, h3, by simp⟩
  have hDc : ∀ x ∈ F, #{v | s(x, v) ∈ D} = #{v ∈ F | G.Adj x v} := fun x hx => by
    congr 1; ext v; simp [hD, hx]
  obtain ⟨r, A, r1, r2, A1, A2, A3⟩ := inner G F D fun x y h => by
    obtain ⟨hx, hy, hxy⟩ := (hD x y).1 h
    refine ⟨hxy.ne, hx, ?_⟩
    rw [hDc x hx]
    have h3 := deg_split G F x
    have h4 : 0 < #{v ∈ F | G.Adj x v} := card_pos.2 ⟨y, by simp [hy, hxy]⟩
    have := h2 x hx
    omega
  let R : V → Finset V := fun u => {x | x ∉ F ∧ G.Adj u x ∧ (u, x) ∉ r}
  have hB : ∀ u, ∃ B : Multiset (List V), u ∈ F → (∀ l ∈ B, l.Nodup ∧ l.length ≤ 4 ∧
      (∃ x ∉ F, l.head? = some x) ∧ ∃ v ∈ F, v ∈ l) ∧
      (∀ e, tot (ed e) B = ∑ x ∈ R u, if s(u, x) = e then 1 else 0) ∧
      ∀ v ∈ F, tot (en (some v)) B = if v = u then a u else 0 := fun u => by
    by_cases hu : u ∈ F
    · have h3 := deg_split G F u
      have h4 := r2 u
      rw [hDc u hu] at h4
      have h5 : #(R u) + #{x | (u, x) ∈ r} = #{v | v ∉ F ∧ G.Adj u v} := by
        rw [← card_union_of_disjoint]
        · congr 1; ext x
          simp only [R, mem_union, mem_filter, mem_univ, true_and]
          have := r1 (u, x)
          tauto
        · rw [Finset.disjoint_left]; simp [R]
      have h6 := h1 u hu
      have h7 := h2 u hu
      obtain ⟨B, hB⟩ := pairs F u hu ((#(R u) - a u) / 2) (R u) (a u)
        (fun x hx => by simp [R] at hx; exact hx.1) (by omega)
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose B hB using hB
  refine ⟨A + ∑ u ∈ F, B u, fun l hl => ?_, fun x y => ?_, fun v hv => ?_⟩
  · rcases Multiset.mem_add.1 hl with hl | hl
    · exact A1 l hl
    · obtain ⟨u, hu, hl⟩ := Multiset.mem_sum.1 hl
      exact (hB u hu).1 l hl
  · let Q : Finset (V × V) := {q | q.1 ∈ F ∧ q.2 ∉ F ∧ G.Adj q.1 q.2}
    have hr : r ⊆ Q := fun q hq => by simpa [Q] using r1 q hq
    have h3 : ∑ u ∈ F, tot (ed s(x, y)) (B u) =
        ∑ q ∈ Q \ r, if s(q.1, q.2) = s(x, y) then 1 else 0 := by
      rw [sum_congr rfl fun u hu => (hB u hu).2.1 s(x, y)]
      exact (sum_finset_product (Q \ r) F R (fun q => by simp [Q, R]; tauto)
        (f := fun q => if s(q.1, q.2) = s(x, y) then 1 else 0)).symm
    rw [tot_add, tot_sum, A2, h3, add_assoc, add_comm (∑ q ∈ r, _), sum_sdiff hr]
    have h4 : ∀ q ∈ Q, s(q.1, q.2) = s(x, y) → q = (x, y) ∨ q = (y, x) := by
      rintro ⟨a, b⟩ _ h; simpa [Sym2.eq_iff] using h
    by_cases hxy : G.Adj x y
    · by_cases hx : x ∈ F <;> by_cases hy : y ∈ F
      · rw [sum_eq_zero, ite_eq_left ((hD x y).2 ⟨hx, hy, hxy⟩)]
        · simp [hxy, hx]
        · intro q hq
          rw [ite_eq_right]
          intro h
          rcases h4 q hq h with rfl | rfl <;> simp [Q, hx, hy] at hq
      · rw [sum_eq_single (x, y)]
        · simp [hD, hxy, hx, hy]
        · intro q hq hne
          rw [ite_eq_right]
          intro h
          rcases h4 q hq h with rfl | rfl
          · exact hne rfl
          · simp [Q, hy] at hq
        · intro h; simp [Q, hx, hy, hxy] at h
      · rw [sum_eq_single (y, x)]
        · simp [hD, hxy, hx, hy, Sym2.eq_swap]
        · intro q hq hne
          rw [ite_eq_right]
          intro h
          rcases h4 q hq h with rfl | rfl
          · simp [Q, hx] at hq
          · exact hne rfl
        · intro h; simp [Q, hx, hy, hxy.symm] at h
      · rw [sum_eq_zero]
        · simp [hD, hx, hy]
        · intro q hq
          rw [ite_eq_right]
          intro h
          rcases h4 q hq h with rfl | rfl <;> simp [Q, hx, hy] at hq
    · rw [sum_eq_zero]
      · simp [hD, hxy]
      · intro q hq
        rw [ite_eq_right]
        intro h
        rcases h4 q hq h with rfl | rfl <;> simp [Q, hxy, G.adj_comm y] at hq
  · rw [tot_add, tot_sum, A3 v hv, sum_congr rfl fun u hu => (hB u hu).2.2 v hv]
    simp [hv]

theorem color {X : Type*} (c : List X → ℕ) (k : ℕ) (I : Multiset (List X))
    (hn : ∀ l ∈ I, l.Nodup)
    (h : ∀ l ∈ I, (l.map fun v => tot (List.count v) I).sum + tot c I ≤ k)
    (hc : ∀ l ∈ I, c l ≤ 1) (hne : ∀ l ∈ I, l ≠ []) :
    ∃ M : Fin k → Multiset (List X), ∑ i, M i = I ∧ (∀ i v, tot (List.count v) (M i) ≤ 1) ∧
      ∀ i, tot c (M i) ≤ 1 := by
  induction I using Multiset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [tot]⟩
  | cons l I ih =>
    have mono : ∀ q : List X, (q.map fun v => tot (List.count v) I).sum ≤
        (q.map fun v => tot (List.count v) (l ::ₘ I)).sum := fun q =>
      List.sum_le_sum fun v _ => by simp
    obtain ⟨M, h1, h2, h3⟩ := ih (fun q hq => hn q (Multiset.mem_cons_of_mem hq))
      (fun q hq => by
        have := h q (Multiset.mem_cons_of_mem hq)
        have := mono q
        rw [tot_cons] at *; omega)
      (fun q hq => hc q (Multiset.mem_cons_of_mem hq))
      (fun q hq => hne q (Multiset.mem_cons_of_mem hq))
    have h4 : ∑ i, ((l.map fun v => tot (List.count v) (M i)).sum + tot c (M i)) < k := by
      have h5 := h l (Multiset.mem_cons_self _ _)
      have h6 : (l.map fun v => tot (List.count v) I).sum <
          (l.map fun v => tot (List.count v) (l ::ₘ I)).sum := by
        refine List.sum_lt_sum_of_ne_nil (hne l (Multiset.mem_cons_self _ _)) _ _ fun v hv => ?_
        have := List.count_pos_iff.2 hv
        rw [tot_cons]; omega
      have h7 : ∑ i, (l.map fun v => tot (List.count v) (M i)).sum =
          (l.map fun v => tot (List.count v) I).sum := by
        rw [← h1]
        simp only [tot_sum]
        clear h h6 h5 mono hn hc hne
        induction l with
        | nil => simp
        | cons a l ih => simp [sum_add_distrib, ih]
      rw [sum_add_distrib, h7, ← tot_sum, h1]
      rw [tot_cons] at h5; omega
    obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt (s := univ) (g := fun _ : Fin k => 1) (by simpa using h4)
    have h5 : ∀ v ∈ l, tot (List.count v) (M i) = 0 := fun v hv => by
      have := List.single_le_sum (l := l.map fun v => tot (List.count v) (M i))
        (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hv)
      omega
    refine ⟨Function.update M i (l ::ₘ M i), ?_, fun j v => ?_, fun j => ?_⟩
    · rw [sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase, Multiset.cons_add,
        add_sum_erase _ _ (mem_univ i), h1]
    · by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, tot_cons]
        by_cases hv : v ∈ l
        · rw [h5 v hv]; exact List.nodup_iff_count_le_one.1 (hn l (Multiset.mem_cons_self _ _)) v
        · rw [List.count_eq_zero.2 hv, zero_add]; exact h2 j v
      · simp [hj, h2]
    · by_cases hj : j = i
      · subst hj
        have := hc l (Multiset.mem_cons_self _ _)
        simp only [Function.update_self, tot_cons]
        omega
      · simp [hj, h3]

theorem sdr {J X : Type*} [Fintype J] (A : J → Finset X) (h : ∀ j, Fintype.card J ≤ #(A j)) :
    ∃ z : J → X, z.Injective ∧ ∀ j, z j ∈ A j := by
  refine (all_card_le_biUnion_card_iff_exists_injective A).1 fun s => ?_
  rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simp
  · exact (card_le_univ s).trans ((h j).trans (card_le_card (subset_biUnion_of_mem A hj)))

end

section
variable {V : Type*} [Fintype V]

noncomputable def mi (H : SimpleGraph V) (W : Finset V) (x : V) : ℕ := #{c | ¬ (c ∈ W ∧ H.Adj x c)}

theorem fresh (H : SimpleGraph V) (W : Finset V) (x y : V) (Z : Finset V)
    (h : mi H W x + mi H W y + #Z < Fintype.card V) :
    ∃ c ∈ W, H.Adj x c ∧ H.Adj y c ∧ c ∉ Z := by
  by_contra h'
  have h1 : (univ : Finset V) ⊆ ((univ.filter fun c => ¬ (c ∈ W ∧ H.Adj x c)) ∪
      univ.filter fun c => ¬ (c ∈ W ∧ H.Adj y c)) ∪ Z := fun c _ => by
    by_contra h2
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at h2
    exact h' ⟨c, h2.1.1.1, h2.1.1.2, h2.1.2.2, h2.2⟩
  have h2 := (card_le_card h1).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_univ] at h2; unfold mi at h; omega

theorem fresh' (H : SimpleGraph V) (W : Finset V) (x : V) (Z : Finset V)
    (h : mi H W x + #Z < Fintype.card V) : ∃ c ∈ W, H.Adj x c ∧ c ∉ Z := by
  by_contra h'
  have h1 : (univ : Finset V) ⊆ (univ.filter fun c => ¬ (c ∈ W ∧ H.Adj x c)) ∪ Z := fun c _ => by
    by_contra h2
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at h2
    exact h' ⟨c, h2.1.1, h2.1.2, h2.2⟩
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  rw [card_univ] at h2; unfold mi at h; omega

theorem lk_zero {H : SimpleGraph V} {e : Sym2 V} (he : e ∉ H.edgeSet) {a b : V} (h : H.Adj a b) :
    lk a e (some b) = 0 := by
  have : s(a, b) ≠ e := by rintro rfl; exact he h
  simp [lk, this]

structure Va (H : SimpleGraph V) (W : Finset V) (g : Sym2 V → ℕ) (c : V → ℕ) (h t : Option V)
    (l : List V) : Prop where
  nd : l.Nodup
  ar : ∀ e ∉ H.edgeSet, ed e l = g e
  ct : ∀ v ∉ W, l.count v = c v
  hd : l.head? = h
  ls : l.getLast? = t
  lz : ∃ l1 x y l2, l = l1 ++ x :: y :: l2 ∧ x ∈ W ∧ y ∈ W ∧ H.Adj x y

theorem Va.ins {H : SimpleGraph V} {W : Finset V} {g : Sym2 V → ℕ} {c : V → ℕ} {h t : Option V}
    {l1 l2 : List V} {x y b : V} (hl : Va H W g c h t (l1 ++ x :: y :: l2)) (hx : x ∈ W)
    (hb : b ∈ W) (h1 : H.Adj x b) (h2 : H.Adj b y) (h3 : H.Adj x y)
    (hn : b ∉ l1 ++ x :: y :: l2) : Va H W g c h t (l1 ++ x :: b :: y :: l2) := by
  have hp : (l1 ++ x :: b :: y :: l2).Perm (b :: (l1 ++ x :: y :: l2)) := by
    have : l1 ++ x :: b :: y :: l2 = (l1 ++ [x]) ++ b :: (y :: l2) := by simp
    rw [this]; exact List.perm_middle.trans (by simp)
  refine ⟨hp.nodup_iff.2 (List.nodup_cons.2 ⟨hn, hl.nd⟩), fun e he => ?_, fun v hv => ?_, ?_, ?_,
    l1, x, b, y :: l2, rfl, hx, hb, h1⟩
  · rw [← hl.ar e he, ed_append, ed_append]
    simp [ed, lk_zero he h1, lk_zero he h2, lk_zero he h3]
  · rw [hp.count_eq, List.count_cons_of_ne, hl.ct v hv]; rintro rfl; exact hv hb
  · rw [← hl.hd]; cases l1 <;> simp
  · rw [← hl.ls]; simp [List.getLast?_append]

theorem pair (S : V → Prop) : ∀ l : List V, 2 * l.countP (fun v => decide (¬ S v)) + 1 < l.length →
    ∃ l1 x y l2, l = l1 ++ x :: y :: l2 ∧ S x ∧ S y
  | [], h => by simp at h
  | [a], h => by simp at h
  | a :: b :: l, h => by
    by_cases ha : S a
    · by_cases hb : S b
      · exact ⟨[], a, b, l, rfl, ha, hb⟩
      · obtain ⟨l1, x, y, l2, rfl, h1⟩ := pair S l (by
          simp [List.countP_cons, ha, hb] at h ⊢; omega)
        exact ⟨a :: b :: l1, x, y, l2, rfl, h1⟩
    · obtain ⟨l1, x, y, l2, h0, h1⟩ := pair S (b :: l) (by
        rw [List.countP_cons_of_pos (by simpa using ha), List.length_cons] at h; omega)
      exact ⟨a :: l1, x, y, l2, by rw [h0]; rfl, h1⟩

theorem grow {H : SimpleGraph V} {W : Finset V} {g : Sym2 V → ℕ} {c : V → ℕ} {h t : Option V}
    (B : Finset V) (T : ℕ) (hT : ∀ x ∈ W, ∀ y ∈ W, mi H W x + mi H W y + T ≤ Fintype.card V)
    (hB : ∀ b ∈ B, b ∈ W ∧ 2 * mi H W b + 1 < T) (hg : ∀ x ∈ W, ∀ y ∈ W, g s(x, y) = 0) (m : ℕ)
    (l : List V) (hl : Va H W g c h t l) (hm : Fintype.card V < l.length + m) :
    ∃ l', Va H W g c h t l' ∧ ∀ b ∈ B, b ∈ l' := by
  induction m generalizing l with
  | zero => have := hl.nd.length_le_card; omega
  | succ m ih =>
    by_cases h1 : ∀ b ∈ B, b ∈ l
    · exact ⟨l, hl, h1⟩
    push Not at h1
    obtain ⟨b, hb, hbl⟩ := h1
    obtain ⟨hbW, hbT⟩ := hB b hb
    by_cases hlen : l.length < T
    · obtain ⟨l1, x, y, l2, rfl, hx, hy, hxy⟩ := hl.lz
      obtain ⟨d, hd, h1, h2, h3⟩ := fresh H W x y (l1 ++ x :: y :: l2).toFinset (by
        have := hT x hx y hy
        have := List.toFinset_card_le (l1 ++ x :: y :: l2)
        omega)
      exact ih _ (hl.ins hx hd h1 h2.symm hxy fun h => h3 (List.mem_toFinset.2 h))
        (by simp only [List.length_append, List.length_cons] at hm ⊢; omega)
    · obtain ⟨l1, x, y, l2, rfl, hx, hy⟩ := pair (fun v => v ∈ W ∧ H.Adj b v) l (by
        refine lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2
          (?_ : _ ≤ mi H W b)) 1) (by omega)
        rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.nd.filter _)]
        exact card_le_card fun v hv => by
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hv
          exact mem_filter.2 ⟨mem_univ _, hv.2⟩)
      have hxy : H.Adj x y := by
        by_contra h'
        have := hl.ar s(x, y) h'
        rw [hg x hx.1 y hy.1, ed_append] at this
        simp [ed, lk] at this
      exact ih _ (hl.ins hx.1 hbW hx.2.symm hy.2 hxy hbl)
        (by simp only [List.length_append, List.length_cons] at hm ⊢; omega)

theorem mem_tot {A : Multiset (List V)} {q : List V} (hq : q ∈ A) {v : V} (hv : v ∈ q) :
    tot (List.count v) A ≠ 0 := by
  obtain ⟨A, rfl⟩ := Multiset.exists_cons_of_mem hq
  have := List.count_pos_iff.2 hv
  rw [tot_cons]; omega

theorem chain (H : SimpleGraph V) (W F : Finset V) (T T' : ℕ) (hTT : T' ≤ T)
    (hT : ∀ x ∈ W, ∀ y ∈ W, mi H W x + mi H W y + T ≤ Fintype.card V)
    (hE : ∀ x ∉ F, mi H W x + T' ≤ Fintype.card V) (X : Finset V) (z : V) (hz : z ∈ W)
    (A : Multiset (List V))
    (h1 : ∀ q ∈ A, q.Nodup ∧ q.length ≤ 4 ∧ (∃ x ∉ F, q.head? = some x) ∧
      (∃ y ∉ F, q.getLast? = some y) ∧ z ∉ q ∧ ∀ v ∈ q, v ∈ X)
    (h2 : ∀ v, tot (List.count v) A ≤ 1) (hX : #X + 7 * A.card + 1 < T') :
    ∃ l : List V, l.Nodup ∧ l.head? = some z ∧ (∃ w ∈ W, l.getLast? = some w) ∧
      (∀ e ∉ H.edgeSet, ed e l = tot (ed e) A) ∧ (∀ v ∉ W, l.count v = tot (List.count v) A) ∧
      (∀ v ∈ l, v ∈ X → v = z ∨ tot (List.count v) A ≠ 0) ∧ l.length ≤ 7 * A.card + 1 := by
  induction A using Multiset.induction_on with
  | empty =>
    refine ⟨[z], by simp, rfl, ⟨z, hz, rfl⟩, by simp [ed, lk, tot], fun v hv => ?_, by simp, by simp⟩
    have : z ≠ v := by rintro rfl; exact hv hz
    simp [tot, this]
  | cons q A ih =>
    rw [Multiset.card_cons] at hX ⊢
    obtain ⟨l, n1, n2, ⟨w, hw, n3⟩, n4, n5, n6, n7⟩ := ih
      (fun p hp => h1 p (Multiset.mem_cons_of_mem hp))
      (fun v => by have := h2 v; rw [tot_cons] at this; omega) (by omega)
    obtain ⟨a1, a2, ⟨x, hx, a3⟩, ⟨y, hy, a4⟩, a5, a6⟩ := h1 q (Multiset.mem_cons_self _ _)
    have hd : ∀ v ∈ l, v ∉ q := fun v hv hq => by
      rcases n6 v hv (a6 v hq) with rfl | h
      · exact a5 hq
      · have := h2 v
        have := List.count_pos_iff.2 hq
        rw [tot_cons] at *; omega
    have hc0 := List.toFinset_card_le l
    have hc1 := card_union_le X l.toFinset
    obtain ⟨x', b1, b2, b3⟩ := fresh' H W x (X ∪ l.toFinset) (by have := hE x hx; omega)
    have hc2 := card_insert_le x' (X ∪ l.toFinset)
    obtain ⟨y', c1, c2, c3⟩ := fresh' H W y (insert x' (X ∪ l.toFinset))
      (by have := hE y hy; omega)
    have hc3 := card_insert_le y' (insert x' (X ∪ l.toFinset))
    obtain ⟨c, d1, d2, d3, d4⟩ := fresh H W w x' (insert y' (insert x' (X ∪ l.toFinset)))
      (by have := hT w hw x' b1; omega)
    simp only [mem_insert, mem_union, List.mem_toFinset, not_or] at b3 c3 d4
    have e1 : c ∉ q := fun h => d4.2.2.1 (a6 _ h)
    have e2 : x' ∉ q := fun h => b3.1 (a6 _ h)
    have e3 : y' ∉ q := fun h => c3.2.1 (a6 _ h)
    refine ⟨l ++ c :: x' :: (q ++ [y']), ?_, ?_, ⟨y', c1, ?_⟩, fun e he => ?_, fun v hv => ?_,
      fun v hv hvX => ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨n1, ?_, ?_⟩
      · simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append]
        refine ⟨?_, ?_, a1, by simp, ?_⟩
        · simp [d4.2.1, e1, d4.1]
        · simp [e2, Ne.symm c3.1]
        · rintro a ha b hb rfl; simp at hb; subst hb; exact e3 ha
      · rintro a ha b hb rfl
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | hb | rfl
        exacts [d4.2.2.2 ha, b3.2 ha, hd _ ha hb, c3.2.2 ha]
    · simp [List.head?_append, n2]
    · simp [List.getLast?_append, List.getLast?_cons]
    · have f1 : (q ++ [y']).head? = some x := by simp [List.head?_append, a3]
      rw [ed_append, tot_cons, ← n4 e he, n3, lk_zero he d2.symm, List.head?_cons,
        lk_zero he d3.symm, ed, f1, lk_zero he b2.symm, ed_append, a4, lk_zero he c2.symm]
      simp [ed, lk]; ring
    · have g1 : c ≠ v := by rintro rfl; exact hv d1
      have g2 : x' ≠ v := by rintro rfl; exact hv b1
      have g3 : y' ≠ v := by rintro rfl; exact hv c1
      rw [tot_cons, ← n5 v hv]
      simp [List.count_append, List.count_cons, g1, g2, g3]; ring
    · rw [tot_cons]
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
      rcases hv with hv | rfl | rfl | hv | rfl
      · rcases n6 v hv hvX with h | h
        · exact Or.inl h
        · right; omega
      · exact absurd hvX d4.2.2.1
      · exact absurd hvX b3.1
      · right; have := List.count_pos_iff.2 hv; omega
      · exact absurd hvX c3.2.1
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega

theorem card_pt (A : Multiset (List V)) (h : ∀ q ∈ A, q.length ≤ 4) :
    #{v | tot (List.count v) A ≠ 0} ≤ 4 * A.card := by
  induction A using Multiset.induction_on with
  | empty => simp [tot]
  | cons q A ih =>
    have h1 : (univ.filter fun v => tot (List.count v) (q ::ₘ A) ≠ 0) ⊆
        q.toFinset ∪ univ.filter fun v => tot (List.count v) A ≠ 0 := fun v hv => by
      simp only [mem_filter, mem_univ, true_and, tot_cons, mem_union, List.mem_toFinset] at hv ⊢
      by_contra h2
      push Not at h2
      exact hv (by rw [List.count_eq_zero.2 h2.1, h2.2])
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 := q.toFinset_card_le
    have h4 := h q (Multiset.mem_cons_self _ _)
    have h5 := ih fun p hp => h p (Multiset.mem_cons_of_mem hp)
    rw [Multiset.card_cons]; omega

theorem path (H : SimpleGraph V) (W F B : Finset V) (T T' : ℕ) (hTT : T' ≤ T)
    (hWF : ∀ v ∈ W, v ∉ F)
    (hT : ∀ x ∈ W, ∀ y ∈ W, mi H W x + mi H W y + T ≤ Fintype.card V)
    (hE : ∀ x ∉ F, mi H W x + T' ≤ Fintype.card V)
    (hB : ∀ b ∈ B, b ∈ W ∧ 2 * mi H W b + 1 < T) (z z' : V) (hz : z ∈ W) (hz' : z' ∈ W)
    (hzz : z ≠ z') (A : Multiset (List V))
    (h1 : ∀ q ∈ A, q.Nodup ∧ q.length ≤ 4 ∧ (∃ x ∉ F, q.head? = some x) ∧ z ∉ q ∧ z' ∉ q)
    (h2 : ∀ v, tot (List.count v) A ≤ 1) (h3 : tot (fun l => ∑ u ∈ F, en (some u) l) A ≤ 1)
    (hg : ∀ x ∈ W, ∀ y ∈ W, tot (ed s(x, y)) A = 0) (hX : 11 * A.card + 4 < T') :
    ∃ l : List V, l.Nodup ∧ 2 ≤ l.length ∧ (∀ e ∉ H.edgeSet, ed e l = tot (ed e) A) ∧
      (∀ v ∉ W, l.count v = tot (List.count v) A) ∧ (∀ b ∈ B, b ∈ l) ∧
      (∀ v ∈ F, en (some v) l = tot (en (some v)) A) ∧
      ∀ v ∉ F, en (some v) l ≤ (if v = z then 1 else 0) + if v = z' then 1 else 0 := by
  have last : ∀ q ∈ A, ∃ y, q.getLast? = some y := fun q hq => by
    obtain ⟨-, -, ⟨x, -, h⟩, -⟩ := h1 q hq
    rcases q with _ | ⟨a, q⟩
    · simp at h
    · exact ⟨_, List.getLast?_cons⟩
  have len : ∀ l : List V, (∃ l1 x y l2, l = l1 ++ x :: y :: l2 ∧ x ∈ W ∧ y ∈ W ∧ H.Adj x y) →
      2 ≤ l.length := by
    rintro _ ⟨l1, x, y, l2, rfl, -⟩; simp; omega
  let X : Finset V := insert z' (univ.filter fun v => tot (List.count v) A ≠ 0)
  have hXc : #X ≤ 4 * A.card + 1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (card_pt A fun q hq => (h1 q hq).2.1))
  have hmX : ∀ q ∈ A, ∀ v ∈ q, v ∈ X := fun q hq v hv =>
    mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, mem_tot hq hv⟩)
  by_cases hC : ∃ q ∈ A, ∃ u ∈ F, q.getLast? = some u
  · obtain ⟨q, hq, u, hu, hqu⟩ := hC
    obtain ⟨A, rfl⟩ := Multiset.exists_cons_of_mem hq
    have c1 : 1 ≤ ∑ u ∈ F, en (some u) q :=
      le_trans (by simp [en, hqu]) (single_le_sum (fun _ _ => Nat.zero_le _) hu)
    have c2 : ∀ v ∈ F, tot (en (some v)) A = 0 := fun v hv => by
      have : tot (en (some v)) A ≤ tot (fun l => ∑ u ∈ F, en (some u) l) A :=
        Multiset.sum_map_le_sum_map _ _ fun l _ =>
          single_le_sum (f := fun u => en (some u) l) (fun _ _ => Nat.zero_le _) hv
      rw [tot_cons] at h3; omega
    rw [Multiset.card_cons] at hX hXc
    obtain ⟨l, n1, n2, ⟨w, hw, n3⟩, n4, n5, n6, n7⟩ := chain H W F T T' hTT hT hE X z hz A
      (fun p hp => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := h1 p (Multiset.mem_cons_of_mem hp)
        obtain ⟨y, hy⟩ := last p (Multiset.mem_cons_of_mem hp)
        refine ⟨a1, a2, a3, ⟨y, fun hyF => ?_, hy⟩, a4, hmX p (Multiset.mem_cons_of_mem hp)⟩
        have h4 := c2 y hyF
        obtain ⟨A, rfl⟩ := Multiset.exists_cons_of_mem hp
        rw [tot_cons] at h4
        simp [en, hy] at h4)
      (fun v => by have := h2 v; rw [tot_cons] at this; omega) (by omega)
    obtain ⟨a1, a2, ⟨x, hx, a3⟩, a5, a5'⟩ := h1 q hq
    have a6 := hmX q hq
    have hd : ∀ v ∈ l, v ∉ q := fun v hv hq => by
      rcases n6 v hv (a6 v hq) with rfl | h
      · exact a5 hq
      · have := h2 v
        have := List.count_pos_iff.2 hq
        rw [tot_cons] at *; omega
    have hc0 := List.toFinset_card_le l
    have hc1 := card_union_le X l.toFinset
    obtain ⟨x', b1, b2, b3⟩ := fresh' H W x (X ∪ l.toFinset) (by have := hE x hx; omega)
    have hc2 := card_insert_le x' (X ∪ l.toFinset)
    obtain ⟨c, d1, d2, d3, d4⟩ := fresh H W w x' (insert x' (X ∪ l.toFinset))
      (by have := hT w hw x' b1; omega)
    simp only [mem_insert, mem_union, List.mem_toFinset, not_or] at b3 d4
    have e1 : c ∉ q := fun h => d4.2.1 (a6 _ h)
    have e2 : x' ∉ q := fun h => b3.1 (a6 _ h)
    have hV : Va H W (fun e => tot (ed e) (q ::ₘ A)) (fun v => tot (List.count v) (q ::ₘ A))
        (some z) (some u) (l ++ c :: x' :: q) := by
      refine ⟨?_, fun e he => ?_, fun v hv => ?_, ?_, ?_, l, c, x', q, rfl, d1, b1, d3.symm⟩
      · rw [List.nodup_append]
        refine ⟨n1, ?_, ?_⟩
        · simp only [List.nodup_cons, List.mem_cons]
          exact ⟨by simp [d4.1, e1], e2, a1⟩
        · rintro a ha b hb rfl
          simp only [List.mem_cons] at hb
          rcases hb with rfl | rfl | hb
          exacts [d4.2.2 ha, b3.2 ha, hd _ ha hb]
      · rw [ed_append, tot_cons, ← n4 e he, n3, lk_zero he d2.symm, List.head?_cons,
          lk_zero he d3.symm, ed, a3, lk_zero he b2.symm]
        ring
      · have g1 : c ≠ v := by rintro rfl; exact hv d1
        have g2 : x' ≠ v := by rintro rfl; exact hv b1
        rw [tot_cons, ← n5 v hv]
        simp [List.count_append, List.count_cons, g1, g2]; ring
      · simp [List.head?_append, n2]
      · rcases q with _ | ⟨a, q⟩
        · simp at a3
        · simpa [List.getLast?_append, List.getLast?_cons_cons] using hqu
    obtain ⟨l', hl', hB'⟩ := grow B T hT hB hg (Fintype.card V + 1) _ hV (by omega)
    refine ⟨l', hl'.nd, len _ hl'.lz, hl'.ar, hl'.ct, hB', fun v hv => ?_, fun v hv => ?_⟩
    · have g1 : z ≠ v := by rintro rfl; exact hWF _ hz hv
      have g2 : x ≠ v := by rintro rfl; exact hx hv
      rw [tot_cons, c2 v hv]
      simp [en, hl'.hd, hl'.ls, a3, hqu, g1, g2]
    · have g1 : u ≠ v := by rintro rfl; exact hv hu
      simp [en, hl'.hd, hl'.ls, g1, eq_comm]
  · push Not at hC
    have c2 : ∀ v ∈ F, tot (en (some v)) A = 0 := fun v hv => by
      rw [tot, Multiset.sum_eq_zero_iff]
      simp only [Multiset.mem_map]
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨-, -, ⟨x, hx, h⟩, -⟩ := h1 q hq
      have g2 : x ≠ v := by rintro rfl; exact hx hv
      simp [en, hC q hq v hv, h, g2]
    obtain ⟨l, n1, n2, ⟨w, hw, n3⟩, n4, n5, n6, n7⟩ := chain H W F T T' hTT hT hE X z hz A
      (fun p hp => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := h1 p hp
        obtain ⟨y, hy⟩ := last p hp
        exact ⟨a1, a2, a3, ⟨y, fun hyF => hC p hp y hyF hy, hy⟩, a4, hmX p hp⟩) h2 (by omega)
    have hz0 : tot (List.count z') A = 0 := by
      rw [tot, Multiset.sum_eq_zero_iff]
      simp only [Multiset.mem_map]
      rintro _ ⟨q, hq, rfl⟩
      exact List.count_eq_zero.2 (h1 q hq).2.2.2.2
    have hzl : z' ∉ l := fun h => by
      rcases n6 z' h (mem_insert_self _ _) with h | h
      exacts [hzz h.symm, h hz0]
    have hc0 := List.toFinset_card_le l
    have hc1 := card_union_le X l.toFinset
    obtain ⟨c, d1, d2, d3, d4⟩ := fresh H W w z' (X ∪ l.toFinset)
      (by have := hT w hw z' hz'; omega)
    simp only [mem_union, List.mem_toFinset, not_or] at d4
    have hV : Va H W (fun e => tot (ed e) A) (fun v => tot (List.count v) A)
        (some z) (some z') (l ++ c :: z' :: []) := by
      refine ⟨?_, fun e he => ?_, fun v hv => ?_, ?_, ?_, l, c, z', [], rfl, d1, hz', d3.symm⟩
      · rw [List.nodup_append]
        refine ⟨n1, by simp [d3.symm.ne], ?_⟩
        rintro a ha b hb rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        exacts [d4.2 ha, hzl ha]
      · rw [ed_append, ← n4 e he, n3, lk_zero he d2.symm, List.head?_cons, lk_zero he d3.symm]
        simp [ed, lk]
      · have g1 : c ≠ v := by rintro rfl; exact hv d1
        have g2 : z' ≠ v := by rintro rfl; exact hv hz'
        rw [← n5 v hv]
        simp [List.count_append, List.count_cons, g1, g2]
      · simp [List.head?_append, n2]
      · simp [List.getLast?_append]
    obtain ⟨l', hl', hB'⟩ := grow B T hT hB hg (Fintype.card V + 1) _ hV (by omega)
    refine ⟨l', hl'.nd, len _ hl'.lz, hl'.ar, hl'.ct, hB', fun v hv => ?_, fun v hv => ?_⟩
    · have g1 : z ≠ v := by rintro rfl; exact hWF _ hz hv
      have g2 : z' ≠ v := by rintro rfl; exact hWF _ hz' hv
      rw [c2 v hv]
      simp [en, hl'.hd, hl'.ls, g1, g2]
    · simp [en, hl'.hd, hl'.ls, eq_comm]

end

section
variable {V : Type*} [Fintype V]

def Re (G : SimpleGraph V) (F : Finset V) {k : ℕ} (S : Finset (Fin k)) (R : Fin k → List V) :
    SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ F ∧ y ∉ F ∧ ∑ i ∈ S, ed s(x, y) (R i) = 0
  symm := ⟨fun x y h => ⟨h.1.symm, h.2.2.1, h.2.1, by rw [Sym2.eq_swap]; exact h.2.2.2⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

theorem mi_le (G : SimpleGraph V) (F W : Finset V) (hFW : ∀ v ∈ W, v ∉ F) {k : ℕ}
    (S : Finset (Fin k)) (R : Fin k → List V) (hR : ∀ i ∈ S, (R i).Nodup) (x : V) (hx : x ∉ F) :
    mi (Re G F S R) W x + G.degree x ≤
      Fintype.card V + #Wᶜ + 2 * ∑ i ∈ S, (R i).count x := by
  have h1 : (univ.filter fun c => ¬ (c ∈ W ∧ (Re G F S R).Adj x c)) ⊆
      ((G.neighborFinset x)ᶜ ∪ Wᶜ) ∪ univ.filter fun c => ∑ i ∈ S, ed s(x, c) (R i) ≠ 0 :=
    fun c hc => by
      by_contra h
      simp only [mem_union, mem_compl, mem_neighborFinset, mem_filter, mem_univ, true_and, not_or,
        not_not] at h hc
      exact hc ⟨h.1.2, h.1.1, hx, hFW c h.1.2, h.2⟩
  have h2 := (card_le_card h1).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have h3 : #(univ.filter fun c => ∑ i ∈ S, ed s(x, c) (R i) ≠ 0) ≤
      2 * ∑ i ∈ S, (R i).count x := by
    rw [card_filter, mul_sum]
    calc _ ≤ ∑ c, ∑ i ∈ S, ed s(x, c) (R i) := sum_le_sum fun c _ => by split_ifs <;> omega
      _ = ∑ i ∈ S, ∑ c, ed s(x, c) (R i) := sum_comm
      _ ≤ _ := sum_le_sum fun i hi => by have := deg_list x (hR i hi); omega
  have h4 := card_compl_add_card (G.neighborFinset x)
  rw [card_neighborFinset_eq_degree] at h4
  unfold mi; omega

theorem paths (G : SimpleGraph V) (F W B : Finset V) (hFW : ∀ v ∈ W, v ∉ F) (s e : ℕ)
    (he : 1 ≤ e) (hes : e ≤ s) (hWc : #Wᶜ ≤ e)
    (hW : ∀ v ∈ W, Fintype.card V + 400 * s ≤ 2 * G.degree v) (hd : ∀ v, 100 * e ≤ G.degree v)
    (hB : ∀ v ∈ B, v ∈ W ∧ Fintype.card V ≤ G.degree v + 17 * s) {k : ℕ} (hk : k = 8 * s)
    (M : Fin k → Multiset (List V))
    (h1 : ∀ i, ∀ q ∈ M i, q.Nodup ∧ q.length ≤ 4 ∧ (∃ x ∉ F, q.head? = some x))
    (hc : ∀ i, (M i).card ≤ e) (h2 : ∀ i v, tot (List.count v) (M i) ≤ 1)
    (h3 : ∀ i, tot (fun l => ∑ u ∈ F, en (some u) l) (M i) ≤ 1)
    (h4 : ∀ x y, ∑ i, tot (ed s(x, y)) (M i) = if G.Adj x y ∧ (x ∈ F ∨ y ∈ F) then 1 else 0)
    (h5 : ∀ v ∉ F, ∑ i, tot (List.count v) (M i) ≤ e) (z z' : Fin k → V)
    (hz : ∀ i, z i ∈ W ∧ z' i ∈ W ∧ z i ≠ z' i ∧ ∀ q ∈ M i, z i ∉ q ∧ z' i ∉ q) :
    ∃ R : Fin k → List V, (∀ i, (R i).Nodup ∧ 2 ≤ (R i).length ∧
      (∀ v ∉ W, (R i).count v = tot (List.count v) (M i)) ∧ (∀ b ∈ B, b ∈ R i) ∧
      (∀ v ∈ F, en (some v) (R i) = tot (en (some v)) (M i)) ∧
      ∀ v ∉ F, en (some v) (R i) ≤ (if v = z i then 1 else 0) + if v = z' i then 1 else 0) ∧
      ∀ x y, (if (Re G F univ R).Adj x y then 1 else 0) + ∑ i, ed s(x, y) (R i) =
        if G.Adj x y then 1 else 0 := by
  have h4' : ∀ x ∉ F, ∀ y ∉ F, ∀ i, tot (ed s(x, y)) (M i) = 0 := fun x hx y hy i => by
    have := h4 x y
    rw [ite_eq_right (by tauto), sum_eq_zero_iff] at this
    exact this i (mem_univ i)
  have key : ∀ S : Finset (Fin k), ∃ R : Fin k → List V, (∀ i ∈ S, (R i).Nodup ∧ 2 ≤ (R i).length ∧
      (∀ v ∉ W, (R i).count v = tot (List.count v) (M i)) ∧ (∀ b ∈ B, b ∈ R i) ∧
      (∀ v ∈ F, en (some v) (R i) = tot (en (some v)) (M i)) ∧
      ∀ v ∉ F, en (some v) (R i) ≤ (if v = z i then 1 else 0) + if v = z' i then 1 else 0) ∧
      (∀ x y, (x ∈ F ∨ y ∈ F) →
        ∑ i ∈ S, ed s(x, y) (R i) = ∑ i ∈ S, tot (ed s(x, y)) (M i)) ∧
      ∀ x ∉ F, ∀ y ∉ F, ∑ i ∈ S, ed s(x, y) (R i) ≤ if G.Adj x y then 1 else 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => [], by simp⟩
    | insert i S hi ih =>
      obtain ⟨R, r1, r2, r3⟩ := ih
      have m1 : ∀ x ∉ F, mi (Re G F S R) W x + G.degree x ≤ Fintype.card V + e +
          if x ∈ W then 16 * s else 2 * e := fun x hx => by
        have a1 := mi_le G F W hFW S R (fun i hi => (r1 i hi).1) x hx
        split_ifs with hxW
        · have a2 : ∑ i ∈ S, (R i).count x ≤ ∑ i ∈ S, 1 := sum_le_sum fun i hi =>
            List.nodup_iff_count_le_one.1 (r1 i hi).1 x
          have a3 := card_le_univ S
          simp at a2 a3; omega
        · have a2 : ∑ i ∈ S, (R i).count x = ∑ i ∈ S, tot (List.count x) (M i) :=
            sum_congr rfl fun i hi => (r1 i hi).2.2.1 x hxW
          have a3 : ∑ i ∈ S, tot (List.count x) (M i) ≤ ∑ i, tot (List.count x) (M i) :=
            sum_le_sum_of_subset (subset_univ S)
          have a4 := h5 x hx
          omega
      have m2 : ∀ x ∈ W, mi (Re G F S R) W x + G.degree x ≤ Fintype.card V + e + 16 * s :=
        fun x hx => by simpa [hx] using m1 x (hFW x hx)
      obtain ⟨l, l1, l2, l3, l4, l5, l6, l7⟩ := path (Re G F S R) W F B (300 * s) (20 * e)
        (by omega) hFW
        (fun x hx y hy => by
          have := m2 x hx; have := m2 y hy; have := hW x hx; have := hW y hy; omega)
        (fun x hx => by
          have a1 := m1 x hx
          split_ifs at a1 with hxW
          · have := hW x hxW; omega
          · have := hd x; omega)
        (fun b hb => by
          obtain ⟨a1, a2⟩ := hB b hb
          have := m2 b a1
          exact ⟨a1, by omega⟩)
        (z i) (z' i) (hz i).1 (hz i).2.1 (hz i).2.2.1 (M i)
        (fun q hq => ⟨(h1 i q hq).1, (h1 i q hq).2.1, (h1 i q hq).2.2, (hz i).2.2.2 q hq⟩)
        (h2 i) (h3 i) (fun x hx y hy => h4' x (hFW x hx) y (hFW y hy) i)
        (by have := hc i; omega)
      have hu : ∀ j ∈ S, Function.update R i l j = R j := fun j hj => by
        rw [Function.update_of_ne]; rintro rfl; exact hi hj
      have hs : ∀ e, ∑ j ∈ insert i S, ed e (Function.update R i l j) =
          ed e l + ∑ j ∈ S, ed e (R j) := fun e => by
        rw [sum_insert hi, Function.update_self, sum_congr rfl fun j hj => by rw [hu j hj]]
      refine ⟨Function.update R i l, fun j hj => ?_, fun x y hxy => ?_, fun x hx y hy => ?_⟩
      · rcases mem_insert.1 hj with rfl | hj
        · rw [Function.update_self]; exact ⟨l1, l2, l4, l5, l6, l7⟩
        · rw [hu j hj]; exact r1 j hj
      · rw [hs, r2 x y hxy, sum_insert hi, l3]
        rintro ⟨-, a1, a2, -⟩
        tauto
      · rw [hs]
        by_cases hH : (Re G F S R).Adj x y
        · rw [hH.2.2.2, ite_eq_left hH.1]; exact ed_le_one l1
        · rw [l3 _ hH, h4' x hx y hy, zero_add]; exact r3 x hx y hy
  obtain ⟨R, r1, r2, r3⟩ := key univ
  refine ⟨R, fun i => r1 i (mem_univ i), fun x y => ?_⟩
  by_cases hxy : x ∈ F ∨ y ∈ F
  · have : ¬ (Re G F univ R).Adj x y := by rintro ⟨-, a1, a2, -⟩; tauto
    rw [ite_eq_right this, r2 x y hxy, h4]; simp [hxy]
  · push Not at hxy
    have a1 := r3 x hxy.1 y hxy.2
    by_cases hG : G.Adj x y
    · rw [ite_eq_left hG] at a1 ⊢
      split_ifs with a2
      · rw [a2.2.2.2]
      · have : ∑ i, ed s(x, y) (R i) ≠ 0 := fun h => a2 ⟨hG, hxy.1, hxy.2, h⟩
        omega
    · rw [ite_eq_right hG] at a1 ⊢
      rw [ite_eq_right fun h => hG h.1]; omega

end

section
variable {V : Type*} [Fintype V]

theorem expand (G : SimpleGraph V) (ξ τ : ℝ) (hξ : 0 < ξ) (hξ' : ξ ≤ 1 / 4) (hτ : 0 < τ)
    (h : (#{v | (G.degree v : ℝ) < (1 / 2 + ξ) * Fintype.card V} : ℝ) ≤
      τ / 2 * Fintype.card V) : Robust G (τ * ξ / 8) τ := by
  intro S h1 h2
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hn
  set L : Finset V := {v | (G.degree v : ℝ) < (1 / 2 + ξ) * n} with hL
  set N : Finset V := {v | τ * ξ / 8 * n ≤ (#{u ∈ S | G.Adj v u} : ℝ)} with hN
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hτξ : 0 < τ * ξ := mul_pos hτ hξ
  have hτ1 : τ * n ≤ n := by linarith [(Nat.cast_nonneg #S : (0 : ℝ) ≤ #S)]
  have hc : ∀ A : Finset V, (#Aᶜ : ℝ) + #A = n := fun A => by
    rw [hn, ← card_compl_add_card A]; push_cast; ring
  have k1 : τ * ξ / 8 * n ≤ τ * n / 32 := by nlinarith [mul_nonneg hτ.le hn0]
  by_cases hS : n / 2 ≤ #S
  · have h3 : Lᶜ ⊆ N := fun v hv => by
      have h4 : (1 / 2 + ξ) * n ≤ G.degree v := by simpa [hL] using hv
      have h5 : G.degree v ≤ #{u ∈ S | G.Adj v u} + #Sᶜ := by
        rw [← card_neighborFinset_eq_degree]
        refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
        simp only [mem_union, mem_filter, mem_compl]
        rw [mem_neighborFinset] at hu; tauto
      have h6 : (G.degree v : ℝ) ≤ #{u ∈ S | G.Adj v u} + #Sᶜ := by exact_mod_cast h5
      have h7 := hc S
      have h8 : ξ * (τ * n) ≤ ξ * n := mul_le_mul_of_nonneg_left hτ1 hξ.le
      have h9 : 0 ≤ ξ * n := mul_nonneg hξ.le hn0
      rw [hN, mem_filter]
      exact ⟨mem_univ _, by nlinarith⟩
    have h4 : (#Lᶜ : ℝ) ≤ #N := by exact_mod_cast card_le_card h3
    have h5 := hc L
    nlinarith
  · push Not at hS
    by_contra hlt
    push Not at hlt
    have h3 : ∑ u ∈ S, #{y ∈ Nᶜ | G.Adj u y} = ∑ y ∈ Nᶜ, #{u ∈ S | G.Adj y u} := by
      simp only [card_filter]; rw [sum_comm]; simp only [G.adj_comm]
    have h4 : (∑ y ∈ Nᶜ, #{u ∈ S | G.Adj y u} : ℝ) ≤ n * (τ * ξ / 8 * n) := by
      calc _ ≤ ∑ y ∈ Nᶜ, τ * ξ / 8 * n := sum_le_sum fun y hy => by
            have : ¬ τ * ξ / 8 * n ≤ (#{u ∈ S | G.Adj y u} : ℝ) := by simpa [hN] using hy
            exact (not_le.1 this).le
        _ = #Nᶜ * (τ * ξ / 8 * n) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (by linarith [hc N, (Nat.cast_nonneg #N : (0 : ℝ) ≤ #N)]) (by positivity)
    have h5 : (#(S \ L) : ℝ) * (ξ / 2 * n) ≤ ∑ u ∈ S, (#{y ∈ Nᶜ | G.Adj u y} : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun u hu => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (sdiff_subset (t := L)) fun _ _ _ => Nat.cast_nonneg _)
      have h6 : (1 / 2 + ξ) * n ≤ G.degree u := by
        have := (mem_sdiff.1 hu).2
        simpa [hL] using this
      have h7 : G.degree u ≤ #{y ∈ Nᶜ | G.Adj u y} + #N := by
        rw [← card_neighborFinset_eq_degree]
        refine (card_le_card fun y hy => ?_).trans (card_union_le _ _)
        simp only [mem_union, mem_filter, mem_compl]
        rw [mem_neighborFinset] at hy; tauto
      have h8 : (G.degree u : ℝ) ≤ #{y ∈ Nᶜ | G.Adj u y} + #N := by exact_mod_cast h7
      have h9 : ξ * (τ * n) ≤ ξ * n := mul_le_mul_of_nonneg_left hτ1 hξ.le
      nlinarith
    have h6 : (#S : ℝ) ≤ #(S \ L) + #L := by
      have : #S ≤ #(S \ L) + #L := by
        rw [← card_sdiff_add_card_inter S L]
        exact Nat.add_le_add_left (card_le_card inter_subset_right) _
      exact_mod_cast this
    have h7 : (∑ u ∈ S, (#{y ∈ Nᶜ | G.Adj u y} : ℝ)) = ∑ y ∈ Nᶜ, (#{u ∈ S | G.Adj y u} : ℝ) := by
      exact_mod_cast h3
    have h8 : τ / 2 * n ≤ #(S \ L) := by linarith
    have h9 : τ / 2 * n * (ξ / 2 * n) ≤ n * (τ * ξ / 8 * n) :=
      ((mul_le_mul_of_nonneg_right h8 (by positivity)).trans h5).trans (h7 ▸ h4)
    have h10 : τ * ξ * n ^ 2 ≤ 0 := by nlinarith
    have h11 : n = 0 := by
      by_contra h0
      have : 0 < n ^ 2 := by positivity
      nlinarith [mul_pos hτξ this]
    rw [h11] at hS hlt
    linarith [(Nat.cast_nonneg #S : (0 : ℝ) ≤ #S)]

theorem pw_use (pw : PengWu) (β : ℝ) (hβ : 0 < β) (hβ' : β ≤ 1 / 4) :
    ∃ n₁ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (P : ℕ) (a : V → ℕ),
      n₁ ≤ Fintype.card V → (∀ v, β / 2 * Fintype.card V ≤ G.degree v) →
      (#{v | (G.degree v : ℝ) < (1 / 2 + β) * Fintype.card V} : ℝ) ≤ β / 400 * Fintype.card V →
      (∀ v, a v ≤ 3 ∧ a v % 2 = G.degree v % 2 ∧ G.degree v + a v ≤ 2 * P) →
      ∑ v, a v = 2 * P → 1 ≤ P → Splits G P := by
  obtain ⟨n₀, h⟩ := pw (β / 2) 3 (β / 200 * β / 8) (β / 200) (by positivity) (by norm_num)
    (by positivity) (by nlinarith) (by linarith)
  refine ⟨n₀, fun V _ G P a h1 h2 h3 h4 h5 h6 => ?_⟩
  obtain ⟨x, y, w, w1, w2, -⟩ := h V G h1 (expand G β (β / 200) hβ hβ' (by positivity) (by
    convert h3 using 1; ring)) h2 P a h6 (fun v => (h4 v).1) (fun v => (h4 v).2.1) h5
    fun v => (h4 v).2.2
  exact ⟨x, y, w, w1, w2⟩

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
      have h4 := (many_full G ⟨m, hm⟩ (by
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

theorem ed_support {G : SimpleGraph V} {a b : V} (w : G.Walk a b) (e : Sym2 V) :
    ed e w.support = w.edges.count e := by
  induction w with
  | nil => simp [ed, lk]
  | @cons u v _ h w ih =>
    have : w.support.head? = some v := by cases w <;> rfl
    rw [Walk.support_cons, ed, ih, this, Walk.edges_cons, List.count_cons]
    simp [lk]

theorem lists_of_splits (H : SimpleGraph V) {P : ℕ} (h : Splits H P) :
    ∃ L : Fin P → List V, (∀ i, (L i).Nodup ∧ 2 ≤ (L i).length) ∧
      ∀ x y, ∑ i, ed s(x, y) (L i) = if H.Adj x y then 1 else 0 := by
  obtain ⟨a, b, w, h1, h2⟩ := h
  refine ⟨fun i => (w i).support, fun i => ⟨(h1 i).1.support_nodup, ?_⟩, fun x y => ?_⟩
  · have := (h1 i).2; rw [Walk.length_support]; omega
  · simp only [ed_support]
    split_ifs with hxy
    · obtain ⟨i, hi, hu⟩ := h2 s(x, y) hxy
      rw [sum_eq_single i, List.count_eq_one_of_mem (h1 i).1.isTrail.edges_nodup hi]
      · intro j _ hj
        exact List.count_eq_zero.2 fun h' => hj (hu j h')
      · simp
    · exact sum_eq_zero fun i _ => List.count_eq_zero.2 fun h' =>
        hxy ((w i).edges_subset_edgeSet h')

theorem glue (G H : SimpleGraph V) (F : Finset V) (hF : ∀ x y, H.Adj x y → x ∉ F) {k : ℕ}
    (R : Fin k → List V) (hR : ∀ i, (R i).Nodup ∧ 2 ≤ (R i).length)
    (hs : ∀ x y, (if H.Adj x y then 1 else 0) + ∑ i, ed s(x, y) (R i) =
      if G.Adj x y then 1 else 0) {P : ℕ}
    (h : Splits (H.comap (Subtype.val : {v // v ∉ F} → V)) P) : Splits G (P + k) := by
  obtain ⟨L, h1, h2⟩ := lists_of_splits _ h
  refine splits_of_lists G (Fin.append (fun i => (L i).map Subtype.val) R) (fun i => ?_)
    fun x y => ?_
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, List.length_map]
      exact ⟨(h1 i).1.map Subtype.val_injective, (h1 i).2⟩
    · rw [Fin.append_right]; exact hR i
  · rw [Fin.sum_univ_add, ← hs]
    simp only [Fin.append_left, Fin.append_right]
    congr 1
    by_cases hx : x ∈ F ∨ y ∈ F
    · rw [ite_eq_right, sum_eq_zero]
      · intro i _
        by_contra h3
        obtain ⟨h4, h5⟩ := ed_ne_zero h3
        simp only [List.mem_map, Subtype.exists, exists_and_right, exists_eq_right] at h4 h5
        obtain ⟨h4, -⟩ := h4
        obtain ⟨h5, -⟩ := h5
        tauto
      · intro h3
        have := hF x y h3; have := hF y x h3.symm; tauto
    · push Not at hx
      have := h2 ⟨x, hx.1⟩ ⟨y, hx.2⟩
      rw [comap_adj] at this
      rw [← this]
      exact sum_congr rfl fun i _ =>
        ed_map Subtype.val Subtype.val_injective s(⟨x, hx.1⟩, ⟨y, hx.2⟩) (L i)

theorem deg_sum (G : SimpleGraph V) (v : V) : ∑ c, (if G.Adj v c then 1 else 0) = G.degree v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]

theorem deg_comap (H : SimpleGraph V) (F : Finset V) (hF : ∀ x y, H.Adj x y → x ∉ F)
    (K : SimpleGraph {v // v ∉ F}) (hK : K = H.comap Subtype.val) (v : {v // v ∉ F}) :
    K.degree v = H.degree v.1 := by
  rw [← deg_sum, ← deg_sum, hK]
  simp only [comap_adj]
  rw [← sum_subtype Fᶜ (by simp) fun c => if H.Adj v.1 c then 1 else 0]
  refine sum_subset (subset_univ _) fun c _ hc => ?_
  rw [ite_eq_right]
  intro h; exact hF c v.1 h.symm (by simpa using hc)

end

section
variable {V : Type*} [Fintype V]

theorem tot_fsum {X ι : Type*} (S : Finset ι) (f : ι → List X → ℕ) (I : Multiset (List X)) :
    tot (fun l => ∑ u ∈ S, f u l) I = ∑ u ∈ S, tot (f u) I := by
  induction I using Multiset.induction_on with
  | empty => simp [tot]
  | cons q I ih => simp only [tot_cons, ih, sum_add_distrib]

theorem tot_mono {X : Type*} {f g : List X → ℕ} {I : Multiset (List X)}
    (h : ∀ l ∈ I, f l ≤ g l) : tot f I ≤ tot g I := Multiset.sum_map_le_sum_map _ _ h

theorem cnt_le (v : V) {l : List V} (h : l.Nodup) (h2 : 2 ≤ l.length) :
    l.count v ≤ ∑ y, ed s(v, y) l := by
  have h1 := deg_list v h
  have h3 : en (some v) l ≤ 1 := by
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
    · simp at h2
    · simp at h2
    · by_cases hx : x = v
      · subst hx
        have : (y :: l).getLast? ≠ some x := fun h' =>
          (List.nodup_cons.1 h).1 (List.mem_of_getLast? h')
        simp [en, List.getLast?_cons_cons, this]
      · simp only [en, List.head?_cons, Option.some.injEq, hx, ite_false, zero_add]
        split_ifs <;> simp
  omega

theorem en_sum {l : List V} (h : 2 ≤ l.length) : ∑ v, en (some v) l = 2 := by
  rcases l with _ | ⟨x, l⟩
  · simp at h
  · obtain ⟨y, hy⟩ : ∃ y, (x :: l).getLast? = some y := ⟨_, List.getLast?_cons⟩
    simp [en, hy, sum_add_distrib]

theorem core (G : SimpleGraph V) (F : Finset V) (s e P : ℕ) (a : V → ℕ)
    (hP : P = Fintype.card V / 2) (hs : 4 ≤ s) (he : 1 ≤ e) (hes : 100 * e ≤ s)
    (hbig : 1000 * s ≤ Fintype.card V) (hF : ∀ v, v ∈ F ↔ G.degree v < s)
    (hδ : ∀ v, 100 * e ≤ G.degree v)
    (hlow : #{v | 2 * G.degree v < Fintype.card V + 400 * s} ≤ e)
    (ha : ∀ v, a v ≤ 3 ∧ a v % 2 = G.degree v % 2 ∧ G.degree v + a v ≤ 2 * P)
    (hsum : ∑ v, a v = 2 * P) :
    ∃ (K : SimpleGraph {v // v ∉ F}) (a' : {v // v ∉ F} → ℕ), (∀ v, s ≤ 2 * K.degree v) ∧
      #{v | 2 * K.degree v < Fintype.card V + 368 * s} ≤ e ∧
      (∀ v, a' v ≤ 3 ∧ a' v % 2 = K.degree v % 2 ∧ K.degree v + a' v ≤ 2 * (P - 8 * s)) ∧
      ∑ v, a' v = 2 * (P - 8 * s) ∧ (Splits K (P - 8 * s) → Splits G P) := by
  obtain ⟨W, hW⟩ : ∃ W : Finset V, ∀ v, v ∈ W ↔ Fintype.card V + 400 * s ≤ 2 * G.degree v :=
    ⟨univ.filter fun v => Fintype.card V + 400 * s ≤ 2 * G.degree v, by simp⟩
  have hWc : #Wᶜ ≤ e := (card_le_card fun v hv => by
    rw [mem_compl, hW] at hv; simpa using hv).trans hlow
  have hFW : ∀ v ∈ W, v ∉ F := fun v hv => by rw [hW] at hv; rw [hF]; omega
  have hFc : #F ≤ e := (card_le_card fun v hv => mem_compl.2 fun h => hFW v h hv).trans hWc
  obtain ⟨I, i1, i2, i3⟩ := items G F a (fun u _ => ⟨by have := ha u; have := hδ u; omega,
    (ha u).2.1⟩) (fun u _ => Or.inr (by
      have : #{v ∈ F | G.Adj u v} ≤ #F := card_filter_le _ _
      have := ha u; have := hδ u; omega))
  have len : ∀ q ∈ I, 2 ≤ q.length := fun q hq => by
    obtain ⟨-, -, ⟨x, hx, h1⟩, v, hv, h2⟩ := i1 q hq
    rcases q with _ | ⟨y, _ | ⟨z, q⟩⟩
    · simp at h1
    · simp at h1 h2; subst h1 h2; exact absurd hv hx
    · simp
  have cnt : ∀ v, ∑ y, tot (ed s(v, y)) I + tot (en (some v)) I = 2 * tot (List.count v) I :=
    fun v => by
      rw [← tot_fsum]
      clear i2 i3
      induction I using Multiset.induction_on with
      | empty => simp [tot]
      | cons q I ih =>
        have h1 := ih (fun p hp => i1 p (Multiset.mem_cons_of_mem hp))
          (fun p hp => len p (Multiset.mem_cons_of_mem hp))
        have h2 := deg_list v (i1 q (Multiset.mem_cons_self _ _)).1
        simp only [tot_cons] at h1 ⊢; omega
  have cF : ∀ v ∈ F, 2 * tot (List.count v) I = G.degree v + a v := fun v hv => by
    rw [← cnt, i3 v hv, ← deg_sum]; simp [i2, hv]
  have cN : ∀ v ∉ F, tot (List.count v) I ≤ e := fun v hv => by
    refine (tot_mono fun q hq => cnt_le v (i1 q hq).1 (len q hq)).trans ?_
    rw [tot_fsum]
    refine le_trans ?_ hFc
    simp only [i2]
    rw [← card_filter]
    exact card_le_card fun y hy => by
      have := (mem_filter.1 hy).2.2; tauto
  have cle : ∀ q ∈ I, ∑ u ∈ F, en (some u) q ≤ 1 := fun q hq => by
    obtain ⟨-, -, ⟨x, hx, h1⟩, -⟩ := i1 q hq
    have h2 : ∀ u ∈ F, en (some u) q = if q.getLast? = some u then 1 else 0 := fun u hu => by
      have : x ≠ u := by rintro rfl; exact hx hu
      simp [en, h1, this]
    rw [sum_congr rfl h2]
    rcases q.getLast? with _ | y
    · simp
    · simp only [Option.some.injEq, sum_ite_eq]; split_ifs <;> simp
  have ctot : tot (fun l => ∑ u ∈ F, en (some u) l) I ≤ 3 * e := by
    rw [tot_fsum, sum_congr rfl i3]
    calc _ ≤ ∑ _u ∈ F, 3 := sum_le_sum fun u _ => (ha u).1
      _ ≤ _ := by simp; omega
  obtain ⟨M, m1, m2, m3⟩ := color (fun l => ∑ u ∈ F, en (some u) l) (8 * s) I
    (fun q hq => (i1 q hq).1) (fun q hq => by
      have h1 : (q.map fun v => tot (List.count v) I).sum ≤ q.length * s := by
        have := List.sum_le_length_nsmul (q.map fun v => tot (List.count v) I) s fun x hx => by
          obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
          by_cases hv : v ∈ F
          · have := cF v hv; have := (hF v).1 hv; have := ha v; omega
          · have := cN v hv; omega
        simpa using this
      have h2 := Nat.mul_le_mul_right s (i1 q hq).2.1
      omega) cle (fun q hq h => by have := len q hq; simp [h] at this)
  have memM : ∀ i, ∀ q ∈ M i, q ∈ I := fun i q hq => by
    rw [← m1]; exact Multiset.mem_sum.2 ⟨i, mem_univ i, hq⟩
  have sumM : ∀ f : List V → ℕ, ∑ i, tot f (M i) = tot f I := fun f => by rw [← tot_sum, m1]
  have hMc : ∀ i, (M i).card ≤ e := fun i => by
    calc (M i).card = tot (fun _ => 1) (M i) := by simp [tot]
      _ ≤ tot (fun l => ∑ u ∈ F, l.count u) (M i) := tot_mono fun q hq => by
          obtain ⟨-, -, -, v, hv, h⟩ := i1 q (memM i q hq)
          exact Nat.succ_le_iff.2 ((List.count_pos_iff.2 h).trans_le
            (single_le_sum (f := fun u => q.count u) (fun _ _ => Nat.zero_le _) hv))
      _ = ∑ u ∈ F, tot (List.count u) (M i) := tot_fsum _ _ _
      _ ≤ ∑ _u ∈ F, 1 := sum_le_sum fun u _ => m2 i u
      _ ≤ e := by simpa using hFc
  obtain ⟨z, zi, zm⟩ := sdr (J := Fin (8 * s) × Bool)
    (fun j => univ.filter fun v => v ∈ W ∧ 1 ≤ a v ∧ tot (List.count v) (M j.1) = 0) fun j => by
      have h1 : (univ.filter fun v => a v ≠ 0) ⊆
          ((univ.filter fun v => v ∈ W ∧ 1 ≤ a v ∧ tot (List.count v) (M j.1) = 0) ∪ Wᶜ) ∪
            univ.filter fun v => tot (List.count v) (M j.1) ≠ 0 := fun v hv => by
        have hv := (mem_filter.1 hv).2
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_compl]
        have : 1 ≤ a v := by omega
        tauto
      have h2 := (card_le_card h1).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      have h3 := card_pt (M j.1) fun q hq => (i1 q (memM _ q hq)).2.1
      have h4 := hMc j.1
      have h5 : ∑ v, a v ≤ 3 * #(univ.filter fun v => a v ≠ 0) := by
        rw [card_filter, mul_sum]
        exact sum_le_sum fun v _ => by have := (ha v).1; split_ifs <;> omega
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      omega
  simp only [mem_filter, mem_univ, true_and] at zm
  have zM : ∀ i b, ∀ q ∈ M i, z (i, b) ∉ q := fun i b q hq h => mem_tot hq h (zm (i, b)).2.2
  obtain ⟨R, r1, r2⟩ := paths G F W (univ.filter fun v => Fintype.card V ≤ G.degree v + 17 * s)
    hFW s e he (by omega) hWc (fun v hv => (hW v).1 hv) hδ
    (fun v hv => by have := (mem_filter.1 hv).2; exact ⟨(hW v).2 (by omega), this⟩) rfl M
    (fun i q hq => ⟨(i1 q (memM i q hq)).1, (i1 q (memM i q hq)).2.1, (i1 q (memM i q hq)).2.2.1⟩)
    hMc m2 m3 (fun x y => by rw [sumM, i2]) (fun v hv => by rw [sumM]; exact cN v hv)
    (fun i => z (i, true)) (fun i => z (i, false)) fun i =>
      ⟨(zm _).1, (zm _).1, fun h => by simpa using zi h, fun q hq => ⟨zM i _ q hq, zM i _ q hq⟩⟩
  obtain ⟨H, hH⟩ : ∃ H, H = Re G F univ R := ⟨_, rfl⟩
  rw [← hH] at r2
  have hHF : ∀ x y, H.Adj x y → x ∉ F := fun x y h => by rw [hH] at h; exact h.2.1
  have dH : ∀ v, H.degree v + 2 * ∑ i, (R i).count v =
      G.degree v + ∑ i, en (some v) (R i) := fun v => by
    have h1 := sum_congr rfl fun c (_ : c ∈ univ) => r2 v c
    rw [sum_add_distrib, deg_sum, deg_sum, sum_comm] at h1
    rw [← h1, add_assoc, ← sum_add_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => (deg_list v (r1 i).1).symm
  have Eb : ∀ v ∉ F, ∑ i, en (some v) (R i) ≤ a v := fun v hv => by
    have h1 : ∑ i, en (some v) (R i) ≤ ∑ j, if v = z j then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      exact sum_le_sum fun i _ => by
        rw [Fintype.sum_bool]; exact (r1 i).2.2.2.2.2 v hv
    refine h1.trans ?_
    by_cases h : ∃ j, v = z j
    · obtain ⟨j, rfl⟩ := h
      simp only [zi.eq_iff, sum_ite_eq, mem_univ, ite_true]
      exact (zm j).2.1
    · push Not at h; simp [h]
  have EF : ∀ v ∈ F, ∑ i, en (some v) (R i) = a v := fun v hv => by
    rw [sum_congr rfl fun i _ => (r1 i).2.2.2.2.1 v hv, sumM, i3 v hv]
  have Et : ∑ v, ∑ i, en (some v) (R i) = 16 * s := by
    rw [sum_comm, sum_congr rfl fun i _ => en_sum (r1 i).2.1]; simp; ring
  have C1 : ∀ v, ∑ i, (R i).count v ≤ 8 * s := fun v => by
    have : ∑ i, (R i).count v ≤ ∑ _i : Fin (8 * s), 1 :=
      sum_le_sum fun i _ => List.nodup_iff_count_le_one.1 (r1 i).1 v
    simpa using this
  have C2 : ∀ v, Fintype.card V ≤ G.degree v + 17 * s → ∑ i, (R i).count v = 8 * s :=
    fun v hv => by
      rw [sum_congr rfl fun i _ => List.count_eq_one_of_mem (r1 i).1
        ((r1 i).2.2.2.1 v (mem_filter.2 ⟨mem_univ v, hv⟩))]
      simp
  have C3 : ∀ v ∉ W, v ∉ F → ∑ i, (R i).count v ≤ e := fun v hv hvF => by
    rw [sum_congr rfl fun i _ => (r1 i).2.2.1 v hv, sumM]; exact cN v hvF
  obtain ⟨K, hK⟩ : ∃ K, K = H.comap (Subtype.val : {v // v ∉ F} → V) := ⟨_, rfl⟩
  have dK := deg_comap H F hHF K hK
  refine ⟨K, fun v => a v - ∑ i, en (some v.1) (R i), fun v => ?_, ?_, fun v => ?_, ?_, fun h => ?_⟩
  · rw [dK]
    have h1 := dH v.1
    have h2 := v.2
    rw [hF] at h2
    by_cases hv : v.1 ∈ W
    · have := (hW _).1 hv; have := C1 v.1; omega
    · have := C3 v.1 hv v.2; omega
  · refine le_trans (card_le_card_of_injOn Subtype.val (fun v hv => ?_)
      Subtype.val_injective.injOn) hWc
    have h0 := (mem_filter.1 hv).2
    rw [dK] at h0
    rw [mem_coe, mem_compl]
    intro h
    have := (hW _).1 h; have := C1 v.1; have := dH v.1; omega
  · have h1 := dH v.1
    have h2 := Eb v.1 v.2
    have h3 := ha v.1
    rw [dK]
    beta_reduce
    refine ⟨by omega, by omega, ?_⟩
    by_cases hv : Fintype.card V ≤ G.degree v.1 + 17 * s
    · have := C2 _ hv; omega
    · omega
  · rw [← sum_subtype Fᶜ (by simp) fun v => a v - ∑ i, en (some v) (R i)]
    have h1 : ∑ v ∈ Fᶜ, (a v - ∑ i, en (some v) (R i)) + ∑ v ∈ Fᶜ, ∑ i, en (some v) (R i) =
        ∑ v ∈ Fᶜ, a v := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v hv => Nat.sub_add_cancel (Eb v (mem_compl.1 hv))
    have h2 := sum_add_sum_compl F fun v => a v
    have h3 := sum_add_sum_compl F fun v => ∑ i, en (some v) (R i)
    have h4 : ∑ v ∈ F, ∑ i, en (some v) (R i) = ∑ v ∈ F, a v := sum_congr rfl EF
    rw [h4, Et] at h3
    omega
  · rw [hK] at h
    have := glue G H F hHF R (fun i => ⟨(r1 i).1, (r1 i).2.1⟩) r2 h
    rwa [Nat.sub_add_cancel (by omega)] at this

end

theorem few_low (pw : PengWu) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      n₀ ≤ Fintype.card V →
      (#{v | (G.degree v : ℝ) < (1 / 2 + ε) * Fintype.card V} : ℝ) ≤ η * G.minDegree →
      (p G ≤ Fintype.card V / 2 ↔
        #G.edgeFinset ≤ Fintype.card V / 2 * (Fintype.card V - 1)) := by
  obtain ⟨β, hβ, hβ1, hβ2⟩ : ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 1600 ∧ 400 * β ≤ ε :=
    ⟨min ε (1 / 4) / 400, by positivity, by linarith [min_le_right ε (1 / 4)],
      by linarith [min_le_left ε (1 / 4)]⟩
  obtain ⟨n₁, hn₁⟩ := pw_use pw β hβ (by linarith)
  refine ⟨β / 500, by positivity, max (2 * n₁) ⌈4 / β⌉₊, fun V _ G hn hlow => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨j, hj, h⟩ := (p_le G _).1 h
    exact (splits_card G h).trans (Nat.mul_le_mul_right _ hj)
  rcases ends G h with h | ⟨a, ha, hs⟩
  · exact h
  refine (p_le G _).2 ⟨_, le_rfl, ?_⟩
  have hn2 : 2 * n₁ ≤ Fintype.card V := (le_max_left _ _).trans hn
  obtain ⟨n, hN⟩ : ∃ n, n = Fintype.card V := ⟨_, rfl⟩
  rw [← hN] at ha hs hlow hn2 ⊢
  have hn4 : 4 ≤ β * n := by
    have h1 : 4 / β ≤ n := (Nat.le_ceil _).trans (by
      rw [hN]; exact_mod_cast (le_max_right _ _).trans hn)
    rw [div_le_iff₀ hβ] at h1; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hbn : β * n ≤ 1 / 1600 * n := mul_le_mul_of_nonneg_right hβ1 hn0
  have hen : 400 * β * n ≤ ε * n := mul_le_mul_of_nonneg_right hβ2 hn0
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℕ, β * n ≤ s ∧ (s : ℝ) ≤ 5 / 4 * (β * n) :=
    ⟨⌈β * n⌉₊, Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (mul_nonneg hβ.le hn0)]⟩
  have s4 : 4 ≤ s := by exact_mod_cast hn4.trans hs1
  have sbig : 1000 * s ≤ n := by
    have : (1000 : ℝ) * s ≤ n := by linarith
    exact_mod_cast this
  have hδ := fun v => G.minDegree_le_degree v
  by_cases hF : ∀ v, s ≤ G.degree v
  · refine hn₁ V G _ a (by omega) (fun v => ?_) ?_ ha hs (by omega)
    · have : (s : ℝ) ≤ G.degree v := by exact_mod_cast hF v
      rw [← hN]; linarith
    · rw [← hN]
      obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
      have h1 : (G.minDegree : ℝ) ≤ n := by
        exact_mod_cast (hδ v).trans (hN ▸ (G.degree_lt_card_verts v).le)
      have h2 : β / 500 * G.minDegree ≤ β / 500 * n := mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (#{v | (G.degree v : ℝ) < (1 / 2 + β) * n} : ℝ) ≤
          #{v | (G.degree v : ℝ) < (1 / 2 + ε) * n} := by
        exact_mod_cast card_le_card fun v hv => by
          simp only [mem_filter, mem_univ, true_and] at hv ⊢
          linarith
      linarith
  · push Not at hF
    obtain ⟨u, hu⟩ := hF
    obtain ⟨e, he⟩ : ∃ e, e = #{v | 2 * G.degree v < n + 400 * s} := ⟨_, rfl⟩
    have he1 : 1 ≤ e := by
      rw [he]; exact card_pos.2 ⟨u, mem_filter.2 ⟨mem_univ _, by omega⟩⟩
    have he2 : (e : ℝ) ≤ β / 500 * G.minDegree := by
      refine le_trans ?_ hlow
      rw [he]
      exact_mod_cast card_le_card fun v hv => by
        simp only [mem_filter, mem_univ, true_and] at hv ⊢
        have : (2 : ℝ) * G.degree v < n + 400 * s := by exact_mod_cast hv
        linarith
    have he3 : 100 * e ≤ G.minDegree := by
      have : (100 : ℝ) * e ≤ G.minDegree := by
        nlinarith [(Nat.cast_nonneg G.minDegree : (0 : ℝ) ≤ G.minDegree)]
      exact_mod_cast this
    have hes : 100 * e ≤ s := he3.trans ((hδ u).trans hu.le)
    have he4 : (e : ℝ) ≤ β / 500 * s :=
      he2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (hδ u).trans hu.le) (by positivity))
    obtain ⟨F, hFm⟩ : ∃ F : Finset V, ∀ v, v ∈ F ↔ G.degree v < s :=
      ⟨univ.filter fun v => G.degree v < s, by simp⟩
    obtain ⟨K, a', k1, k2, k3, k4, k5⟩ := core G F s e (n / 2) a (by rw [hN]) s4 he1 hes
      (hN ▸ sbig) hFm (fun v => he3.trans (hδ v)) (by rw [← hN, he]) ha hs
    have hFe : #F ≤ e := by
      rw [he]
      exact card_le_card fun v hv => by
        have := (hFm v).1 hv
        exact mem_filter.2 ⟨mem_univ _, by omega⟩
    have hc : Fintype.card {v // v ∉ F} + #F = n := by
      rw [Fintype.card_of_subtype Fᶜ (by simp), hN, card_compl_add_card]
    have hc1 : (Fintype.card {v // v ∉ F} : ℝ) ≤ n := by exact_mod_cast (by omega)
    have hc2 : (n : ℝ) ≤ 2 * Fintype.card {v // v ∉ F} := by exact_mod_cast (by omega)
    have hc3 : β * Fintype.card {v // v ∉ F} ≤ β * n := mul_le_mul_of_nonneg_left hc1 hβ.le
    refine k5 (hn₁ _ K _ a' (by omega) (fun v => ?_) ?_ k3 k4 (by omega))
    · have : (s : ℝ) ≤ 2 * K.degree v := by exact_mod_cast k1 v
      linarith
    · have h1 : (#{v | (K.degree v : ℝ) < (1 / 2 + β) * Fintype.card {v // v ∉ F}} : ℝ) ≤ e := by
        refine le_trans ?_ (Nat.cast_le.2 k2)
        exact_mod_cast card_le_card fun v hv => by
          simp only [mem_filter, mem_univ, true_and] at hv ⊢
          have : (2 : ℝ) * K.degree v < Fintype.card V + 368 * s := by rw [← hN]; linarith
          exact_mod_cast this
      have h2 : β / 500 * s ≤ β / 500 * (5 / 4 * (1 / 1600 * n)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : β * n ≤ β * (2 * Fintype.card {v // v ∉ F}) := mul_le_mul_of_nonneg_left hc2 hβ.le
      have h4 : 0 ≤ β * n := mul_nonneg hβ.le hn0
      linarith

end Erdos583
