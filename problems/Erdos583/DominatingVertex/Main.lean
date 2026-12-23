import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open Finset SimpleGraph
open scoped Classical

namespace Erdos583.DominatingVertex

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

noncomputable def hit (z : Option X) (x : X) : ℕ := if z = some x then 1 else 0

@[simp] theorem hit_none (x : X) : hit none x = 0 := by simp [hit]

@[simp] theorem hit_some (a x : X) : hit (some a) x = if a = x then 1 else 0 := by simp [hit]

theorem hit_zero {z : Option X} {x : X} : hit z x = 0 ↔ z ≠ some x := by simp [hit]

theorem sum_hit [Fintype X] (z : Option X) : ∑ x, hit z x + (if z = none then 1 else 0) = 1 := by
  rcases z with _ | a <;> simp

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

theorem en_le (x : X) (l : List X) : en (some x) l ≤ 2 * l.count x := by
  by_cases h : x ∈ l
  · have := List.count_pos_iff.2 h
    unfold en; split_ifs <;> omega
  · have h1 : l.head? ≠ some x := fun h' => h (List.mem_of_head? h')
    have h2 : l.getLast? ≠ some x := fun h' => h (List.mem_of_getLast? h')
    simp [en, h1, h2]

theorem en_mem {x : X} {l : List X} (h : en (some x) l ≠ 0) : x ∈ l := by
  by_contra h'
  have := en_le x l
  rw [List.count_eq_zero.2 h'] at this
  omega

theorem en_nil (x : X) : en (some x) [] = 0 := by simp [en]

theorem en_none {l : List X} : en none l ≠ 0 ↔ l = [] := by
  rcases l with _ | ⟨x, l⟩
  · simp [en]
  · simp [en]

theorem lk_self (t x : X) (z : Option X) : lk t s(t, x) z = hit z x := by
  rcases z with _ | z
  · simp [lk]
  · simp only [lk, hit_some, Option.map_some, Option.some.injEq, Sym2.eq_iff]
    congr 1; rw [eq_iff_iff]; constructor
    · rintro (h | ⟨rfl, rfl⟩) <;> simp_all
    · simp +contextual

theorem lk_ne {t x y : X} (z : Option X) (hx : x ≠ t) (hy : y ≠ t) : lk t s(x, y) z = 0 := by
  cases z <;> simp [lk, hx.symm, hy.symm]

theorem ed_mem {x y : X} {l : List X} (h : ed s(x, y) l ≠ 0) : x ∈ l ∧ y ∈ l := by
  induction l with
  | nil => simp [ed] at h
  | cons a l ih =>
    by_cases h1 : ed s(x, y) l = 0
    · rw [ed, h1, zero_add] at h
      rcases h2 : l.head? with _ | b
      · simp [lk, h2] at h
      · have h3 := List.mem_of_head? h2
        simp only [lk, h2, Option.map_some, Option.some.injEq, ne_eq, ite_eq_right_iff,
          one_ne_zero, imp_false, not_not, Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h3]
    · have := ih h1
      simp [this]

theorem ed_zero_left {x : X} (y : X) {l : List X} (h : x ∉ l) : ed s(x, y) l = 0 := by
  by_contra h'; exact h (ed_mem h').1

theorem ed_zero_right (x : X) {y : X} {l : List X} (h : y ∉ l) : ed s(x, y) l = 0 := by
  by_contra h'; exact h (ed_mem h').2

theorem ed_sum [Fintype X] (v : X) {l : List X} (h : l.Nodup) :
    ∑ y, ed s(v, y) l + en (some v) l = 2 * l.count v := by
  induction l with
  | nil => simp [ed, en]
  | cons x l ih =>
    have h1 := ih h.of_cons
    rcases l with _ | ⟨b, l⟩
    · simp [ed, en, lk, List.count_cons]; split_ifs <;> rfl
    · have hbx : b ≠ x := fun h' => by simp [h'] at h
      have h2 : ∑ y, lk x s(v, y) (some b) = (if x = v then 1 else 0) + if b = v then 1 else 0 := by
        by_cases hv : x = v
        · subst hv; simp [lk_self, hbx]
        · by_cases hb : b = v
          · subst hb
            have : ∀ y, lk x s(b, y) (some b) = if y = x then 1 else 0 := fun y => by
              simp only [lk, Option.map_some, Option.some.injEq, Sym2.eq_iff]
              congr 1; rw [eq_iff_iff]
              constructor
              · rintro (⟨h3, _⟩ | ⟨h3, _⟩)
                · exact absurd h3.symm hbx
                · exact h3.symm
              · rintro rfl; simp
            simp [this, hv]
          · simp only [hv, hb, ite_false, add_zero, sum_eq_zero_iff]
            intro y _
            simp [lk, hv, hb]
      rw [List.count_cons]
      simp only [ed.eq_def _ (x :: b :: l), List.head?_cons, sum_add_distrib, h2]
      simp only [en, List.head?_cons, List.getLast?_cons_cons, Option.some.injEq, beq_iff_eq] at h1 ⊢
      split_ifs at h1 ⊢ <;> omega

theorem sum_en [Fintype X] {l : List X} (h : l ≠ []) : ∑ v, en (some v) l = 2 := by
  obtain ⟨a, ha⟩ : ∃ a, l.head? = some a := ⟨l.head h, List.head?_eq_some_head h⟩
  obtain ⟨b, hb⟩ : ∃ b, l.getLast? = some b := ⟨l.getLast h, List.getLast?_eq_some_getLast h⟩
  simp [en, ha, hb, sum_add_distrib]

theorem sum_en_le [Fintype X] (l : List X) : ∑ v, en (some v) l ≤ 2 := by
  by_cases h : l = []
  · subst h; simp [en]
  · exact (sum_en h).le

theorem join1 {z y : Option X} {A B : List X} (t : X) (hn : (A ++ B).Nodup) (ht : t ∉ A ++ B)
    (hz : en z A ≠ 0) (hy : en y B ≠ 0) :
    ∃ l : List X, l.Nodup ∧ l.length = A.length + B.length + 1 ∧
      (∀ x, x ≠ t → en (some x) l + (hit z x + hit y x) = en (some x) A + en (some x) B) ∧
      (∀ x y, x ≠ t → y ≠ t → ed s(x, y) l = ed s(x, y) A + ed s(x, y) B) ∧
      ∀ x, ed s(t, x) l = hit z x + hit y x := by
  obtain ⟨A', rfl, h1, h2, h3⟩ := orient hz
  obtain ⟨B', rfl, h4, h5, h6⟩ := orient hy
  have hA : t ∉ A' := by rw [← List.count_eq_zero, h1, List.count_eq_zero]; simp_all
  have hB : t ∉ B' := by rw [← List.count_eq_zero, h4, List.count_eq_zero]; simp_all
  have lA : A'.length = A.length := (List.perm_iff_count.2 h1).length_eq
  have lB : B'.length = B.length := (List.perm_iff_count.2 h4).length_eq
  refine ⟨A' ++ t :: B'.reverse, ?_, by simp [lA, lB]; ring, fun x hx => ?_, fun x y hx hy => ?_,
    fun x => ?_⟩
  · rw [List.nodup_iff_count_le_one] at hn ⊢
    intro x
    have := hn x
    rw [List.count_append, ← h1, ← h4] at this
    rw [List.count_append, List.count_cons, List.count_reverse]
    by_cases hx : t = x
    · subst hx
      rw [List.count_eq_zero.2 hA, List.count_eq_zero.2 hB]; simp
    · simp [hx]; omega
  · rw [← h2, ← h5]
    rcases A'.eq_nil_or_concat with h | ⟨A₁, a, h⟩ <;>
    rcases B'.eq_nil_or_concat with h' | ⟨B₁, b, h'⟩ <;>
    subst h <;> subst h' <;> simp [en, List.getLast?_cons, hx.symm] <;>
    split_ifs <;> omega
  · rw [ed_append, ed_reverse, h3, h6, lk_ne _ hx hy, lk_ne _ hx hy]; ring
  · rw [ed_append, ed_reverse, ed_zero_left _ hA, ed_zero_left _ hB, lk_self, lk_self]; simp

theorem cut (u : X) {l : List X} (hl : l.Nodup) :
    ∃ A B : List X, (A ++ B).Nodup ∧ u ∉ A ++ B ∧
      (∀ x, x ≠ u → en (some x) A + en (some x) B = en (some x) l + ed s(u, x) l) ∧
      (∀ x y, x ≠ u → y ≠ u → ed s(x, y) A + ed s(x, y) B = ed s(x, y) l) ∧
      (u ∈ l → ∀ x, ed s(u, x) l = hit A.getLast? x + hit B.head? x) ∧
      (u ∈ l → l = A ++ u :: B) ∧ (u ∉ l → A = l ∧ B = []) := by
  by_cases h : u ∈ l
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem h
    have h1 : u ∉ A ∧ u ∉ B := by
      rw [List.nodup_append] at hl
      refine ⟨fun h' => hl.2.2 u h' u (by simp) rfl, fun h' => ?_⟩
      have := hl.2.1
      simp [h'] at this
    have h2 : (A ++ B).Nodup := by
      refine hl.sublist ?_
      simp
    refine ⟨A, B, h2, by simp [h1], fun x hx => ?_, fun x y hx hy => ?_, fun _ x => ?_,
      fun _ => rfl, fun h' => absurd h h'⟩
    · rw [ed_append, ed_zero_left _ h1.1, ed_zero_left _ h1.2, lk_self, lk_self]
      rcases A.eq_nil_or_concat with h | ⟨A₁, a, h⟩ <;>
      rcases B.eq_nil_or_concat with h' | ⟨B₁, b, h'⟩ <;>
      subst h <;> subst h' <;> simp [en, List.getLast?_cons, hx.symm] <;>
      split_ifs <;> omega
    · rw [ed_append, lk_ne _ hx hy, lk_ne _ hx hy]; ring
    · rw [ed_append, ed_zero_left _ h1.1, ed_zero_left _ h1.2, lk_self, lk_self]; simp
  · refine ⟨l, [], by simpa using hl, by simpa using h, fun x _ => ?_, fun x y _ _ => by simp [ed],
      fun h' => absurd h' h, fun h' => absurd h' h, fun _ => ⟨rfl, rfl⟩⟩
    rw [ed_zero_left _ h, en_nil]
end Listas

section Eleccion

theorem whall {α β : Type*} [Fintype α] [Fintype β] (W : α → β → ℕ)
    (h1 : ∀ a, 1 ≤ ∑ b, W a b) (h2 : ∀ a a', ∑ b, W a b < 2 → ∑ b, W a' b < 2 → a = a')
    (h3 : ∀ b, ∑ a, W a b ≤ 2) : ∃ f : α → β, f.Injective ∧ ∀ a, W a (f a) ≠ 0 := by
  obtain ⟨f, hf, h⟩ := (all_card_le_biUnion_card_iff_exists_injective
    fun a => ({b | W a b ≠ 0} : Finset β)).1 fun s => by
    have h4 : #s * 2 ≤ ∑ a ∈ s, (∑ b, W a b + if ∑ b, W a b < 2 then 1 else 0) := by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun a _ => ?_
      have := h1 a
      split_ifs <;> omega
    rw [sum_add_distrib, ← card_filter] at h4
    have h5 : #{a ∈ s | ∑ b, W a b < 2} ≤ 1 := card_le_one.2 fun a ha b hb =>
      h2 a b (mem_filter.1 ha).2 (mem_filter.1 hb).2
    have h6 : ∑ a ∈ s, ∑ b, W a b ≤ #(s.biUnion fun a => ({b | W a b ≠ 0} : Finset β)) * 2 := by
      calc ∑ a ∈ s, ∑ b, W a b
          = ∑ a ∈ s, ∑ b ∈ s.biUnion fun a => ({b | W a b ≠ 0} : Finset β), W a b := by
            refine sum_congr rfl fun a ha => (sum_subset (subset_univ _) fun b _ hb => ?_).symm
            by_contra h7
            exact hb (mem_biUnion.2 ⟨a, ha, by simpa using h7⟩)
        _ ≤ ∑ b ∈ s.biUnion fun a => ({b | W a b ≠ 0} : Finset β), ∑ a, W a b := by
            rw [sum_comm]; gcongr; exact subset_univ s
        _ ≤ _ := by
            rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun b _ => h3 b
    omega
  exact ⟨f, hf, fun a => by simpa using h a⟩

theorem avoid {α β : Type*} [Fintype α] [Fintype β] (c : α → β → Prop) {r q : ℕ}
    (h1 : ∀ a, #{b | c a b} ≤ r) (h2 : ∀ b, #{a | c a b} ≤ q) (h3 : r + q ≤ Fintype.card β)
    (h4 : Fintype.card α ≤ Fintype.card β) :
    ∃ f : α → β, f.Injective ∧ ∀ a, ¬ c a (f a) := by
  obtain ⟨f, hf, h⟩ := (all_card_le_biUnion_card_iff_exists_injective
    fun a => ({b | ¬ c a b} : Finset β)).1 fun s => by
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    by_cases h5 : ∃ b, ∀ a ∈ s, c a b
    · obtain ⟨b, hb⟩ := h5
      have h6 : #s ≤ q := (card_le_card fun a ha => by simpa using hb a ha).trans (h2 b)
      have h7 := card_filter_add_card_filter_not (s := (univ : Finset β)) (p := fun b => c a b)
      have h8 := h1 a
      have h9 : #({b | ¬ c a b} : Finset β) ≤ #(s.biUnion fun a => ({b | ¬ c a b} : Finset β)) :=
        card_le_card (subset_biUnion_of_mem (fun a => ({b | ¬ c a b} : Finset β)) ha)
      rw [card_univ] at h7
      omega
    · push Not at h5
      have : s.biUnion (fun a => ({b | ¬ c a b} : Finset β)) = univ := by
        ext b; simpa using h5 b
      rw [this, card_univ]
      exact (card_le_univ s).trans h4
  exact ⟨f, hf, fun a => by simpa using h a⟩

theorem both {α β : Type*} (r : α → β → Prop) (S : Set β) (f : α → β) (hf : f.Injective)
    (hr : ∀ a, r a (f a)) (g : S → α) (hg : g.Injective) (hs : ∀ b : S, r (g b) b) :
    ∃ h : α → β, h.Injective ∧ (∀ a, r a (h a)) ∧ ∀ b ∈ S, ∃ a, h a = b := by
  let F : α ⊕ (Sᶜ : Set β) × ℕ → β ⊕ (Sᶜ : Set β) × ℕ := Sum.map f id
  let K : β ⊕ (Sᶜ : Set β) × ℕ → α ⊕ (Sᶜ : Set β) × ℕ := Sum.elim
    (fun b => if hb : b ∈ S then .inl (g ⟨b, hb⟩) else .inr (⟨b, hb⟩, 0))
    fun x => .inr (x.1, x.2 + 1)
  let R : α ⊕ (Sᶜ : Set β) × ℕ → β ⊕ (Sᶜ : Set β) × ℕ → Prop := fun a b => match a, b with
    | .inl a, .inl b => r a b
    | .inl _, .inr _ => False
    | .inr _, .inl b => b ∉ S
    | .inr _, .inr _ => True
  have hK : K.Injective := by
    rintro (b | ⟨x, n⟩) (b' | ⟨x', n'⟩) h
    · by_cases hb : b ∈ S <;> by_cases hb' : b' ∈ S <;> simp [K, hb, hb'] at h
      · have := hg h; simp at this; rw [this]
      · rw [h]
    · by_cases hb : b ∈ S <;> simp [K, hb] at h
    · by_cases hb : b' ∈ S <;> simp [K, hb] at h
    · simp [K] at h; rw [h.1, h.2]
  obtain ⟨h, hh, hR⟩ := Function.Embedding.schroeder_bernstein_of_rel (f := F) (g := K)
    (Function.Injective.sumMap hf Function.injective_id) hK R
    (by rintro (a | x) <;> simp [F, R, hr])
    (by
      rintro (b | x)
      · by_cases hb : b ∈ S
        · simpa [K, R, hb] using hs ⟨b, hb⟩
        · simp [K, R, hb]
      · simp [K, R])
  have key : ∀ a, ∃ b, h (.inl a) = .inl b := fun a => by
    have := hR (.inl a)
    rcases h1 : h (.inl a) with b | x
    · exact ⟨b, rfl⟩
    · rw [h1] at this; exact this.elim
  choose k hk using key
  refine ⟨k, fun a b hab => ?_, fun a => ?_, fun b hb => ?_⟩
  · have := hh.1 ((hk a).trans (hab ▸ (hk b).symm)); simpa using this
  · have := hR (.inl a); rw [hk] at this; exact this
  · obtain ⟨a | x, h1⟩ := hh.2 (.inl b)
    · exact ⟨a, by rw [hk] at h1; simpa using h1⟩
    · have := hR (.inr x); rw [h1] at this; exact absurd hb this

theorem maxpairs {V : Type*} [Fintype V] (S : Finset V) (r : V → V → Prop) :
    ∃ (t : ℕ) (h : Fin t × Bool → V), h.Injective ∧ (∀ x, h x ∈ S) ∧
      (∀ j, r (h (j, false)) (h (j, true))) ∧
      ∀ x ∈ S, ∀ y ∈ S, (∀ s, h s ≠ x) → (∀ s, h s ≠ y) → x ≠ y → ¬ r x y := by
  by_contra! hc
  have key : ∀ t, ∃ h : Fin t × Bool → V, h.Injective ∧ (∀ x, h x ∈ S) ∧
      ∀ j, r (h (j, false)) (h (j, true)) := fun t => by
    induction t with
    | zero => exact ⟨fun x => x.1.elim0, fun x => x.1.elim0, fun x => x.1.elim0, fun x => x.elim0⟩
    | succ t ih =>
      obtain ⟨h, h1, h2, h3⟩ := ih
      obtain ⟨x, hx, y, hy, h4, h5, h6, h7⟩ := hc t h h1 h2 h3
      let k : Fin (t + 1) × Bool → V := fun s =>
        Fin.lastCases (motive := fun _ => V) (if s.2 then y else x) (fun j => h (j, s.2)) s.1
      have k1 : ∀ j b, k (Fin.castSucc j, b) = h (j, b) := fun j b => by simp [k]
      have k2 : ∀ b, k (Fin.last t, b) = if b then y else x := fun b => by simp [k]
      refine ⟨k, ?_, ?_, fun j => ?_⟩
      · rintro ⟨i, b⟩ ⟨j, c⟩ hij
        induction i using Fin.lastCases with
        | last =>
          induction j using Fin.lastCases with
          | last => rw [k2, k2] at hij; cases b <;> cases c <;> simp_all
          | cast j =>
            rw [k2, k1] at hij; rcases b
            exacts [(h4 _ hij.symm).elim, (h5 _ hij.symm).elim]
        | cast i =>
          induction j using Fin.lastCases with
          | last =>
            rw [k2, k1] at hij; rcases c
            exacts [(h4 _ hij).elim, (h5 _ hij).elim]
          | cast j => rw [k1, k1] at hij; have := h1 hij; simp_all
      · rintro ⟨i, b⟩
        induction i using Fin.lastCases with
        | last => rw [k2]; cases b <;> simp [hx, hy]
        | cast i => rw [k1]; exact h2 _
      · induction j using Fin.lastCases with
        | last => simpa [k2] using h7
        | cast j => simpa [k1] using h3 j
  obtain ⟨h, h1, -⟩ := key (Fintype.card V + 1)
  have := Fintype.card_le_of_injective h h1
  simp at this
  omega

theorem starts {V Ω : Type*} [Fintype V] [Fintype Ω] (X : Ω → List V)
    (h : ∀ v, ∑ ω, en (some v) (X ω) ≤ 2) :
    ∃ st : Ω → Option V, (∀ ω, en (st ω) (X ω) ≠ 0) ∧
      ∀ v, ∑ ω, hit (st ω) v ≤ 1 := by
  obtain ⟨f, hf, hW⟩ := whall (fun (ω : {ω // X ω ≠ []}) v => en (some v) (X ω.1))
    (fun ω => by rw [sum_en ω.2]; omega) (fun ω ω' h' => by rw [sum_en ω.2] at h'; omega)
    fun v => by
      refine le_trans ?_ (h v)
      rw [← sum_subtype ({ω | X ω ≠ []} : Finset Ω) (by simp) (fun ω => en (some v) (X ω))]
      exact sum_le_sum_of_subset (subset_univ _)
  refine ⟨fun ω => if h' : X ω ≠ [] then some (f ⟨ω, h'⟩) else none, fun ω => ?_, fun v => ?_⟩
  · dsimp only
    split_ifs with h'
    · exact hW ⟨ω, h'⟩
    · exact en_none.2 (not_not.1 h')
  · simp only [hit]
    rw [← card_filter]
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [mem_filter, mem_univ, true_and] at ha hb
    split_ifs at ha hb with h1 h2
    have := hf (Option.some.inj (ha.trans hb.symm))
    simpa using this
end Eleccion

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

theorem en_map {Y : Type*} (f : V → Y) (hf : f.Injective) (v : V) (l : List V) :
    en (some (f v)) (l.map f) = en (some v) l := by
  simp [en, hf.eq_iff]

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

theorem ed_support {G : SimpleGraph V} {x y : V} (w : G.Walk x y) (e : Sym2 V) :
    ed e w.support = w.edges.count e := by
  induction w with
  | nil => simp [ed, lk]
  | @cons a b c h w ih =>
    rw [Walk.support_cons, ed, ih, Walk.edges_cons, List.count_cons]
    cases w <;> simp [lk]

def Dec {ι : Type*} [Fintype ι] (G : SimpleGraph V) (L : ι → List V) : Prop :=
  (∀ i, (L i).Nodup ∧ L i ≠ []) ∧ ∀ x y, ∑ i, ed s(x, y) (L i) = if G.Adj x y then 1 else 0

theorem splits_of {κ : Type*} [Fintype κ] (G : SimpleGraph V) (L : κ → List V)
    (h1 : ∀ i, (L i).Nodup ∧ 2 ≤ (L i).length)
    (h2 : ∀ x y, ∑ i, ed s(x, y) (L i) = if G.Adj x y then 1 else 0) :
    Splits G (Fintype.card κ) := by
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
  let φ := (Fintype.equivFin κ).symm
  refine ⟨fun i => a (φ i), fun i => b (φ i), fun i => w (φ i), fun i => ⟨?_, ?_⟩, fun e he => ?_⟩
  · rw [Walk.isPath_def, h3]; exact (h1 _).1
  · have := (w (φ i)).length_support; rw [h3] at this; have := (h1 (φ i)).2
    change 0 < (w (φ i)).length; omega
  · induction e with | _ u v
    have h5 := h2 u v
    rw [ite_eq_left (by simpa using he)] at h5
    simp only [← h4] at h5
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (h5 ▸ one_ne_zero)
    obtain ⟨i, rfl⟩ := φ.surjective i
    refine ⟨i, List.count_pos_iff.1 (Nat.pos_of_ne_zero hi), fun j hj => by_contra fun hij => ?_⟩
    have hij' : φ i ≠ φ j := fun h => hij (φ.injective h).symm
    have h6 := sum_le_sum_of_subset (f := fun i => (w i).edges.count s(u, v))
      (subset_univ ({φ i, φ j} : Finset κ))
    rw [sum_pair hij', h5] at h6
    have := List.count_pos_iff.2 (show s(u, v) ∈ (w (φ j)).edges from hj)
    omega

theorem lists_of {G : SimpleGraph V} {k : ℕ} (h : Splits G k) :
    ∃ L : Fin k → List V, Dec G L := by
  obtain ⟨a, b, w, h1, h2⟩ := h
  refine ⟨fun i => (w i).support, fun i => ⟨(Walk.isPath_def _).1 (h1 i).1, by simp⟩,
    fun x y => ?_⟩
  simp only [ed_support]
  split_ifs with h
  · obtain ⟨i, h3, h4⟩ := h2 s(x, y) h
    rw [sum_eq_single i (fun j _ hj => List.count_eq_zero.2 fun h5 => hj (h4 j h5)) (by simp)]
    exact List.count_eq_one_of_mem (h1 i).1.isTrail.edges_nodup h3
  · exact sum_eq_zero fun i _ => List.count_eq_zero.2 fun h3 => h ((w i).edges_subset_edgeSet h3)

variable [Fintype V]

theorem thru {ι : Type*} [Fintype ι] {G : SimpleGraph V} {L : ι → List V} (h : Dec G L) (v : V) :
    2 * #{i | v ∈ L i} = G.degree v + ∑ i, en (some v) (L i) := by
  have h1 : ∑ i, ∑ y, ed s(v, y) (L i) = G.degree v := by
    rw [sum_comm, sum_congr rfl fun y _ => h.2 v y, ← card_filter, ← card_neighborFinset_eq_degree]
    congr 1; ext; simp
  rw [← h1, ← sum_add_distrib, sum_congr rfl fun i _ => ed_sum v (h.1 i).1, ← mul_sum, card_filter]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h2
  · rw [List.count_eq_one_of_mem (h.1 i).1 h2]
  · rw [List.count_eq_zero.2 h2]

theorem ends_sum {ι : Type*} [Fintype ι] {G : SimpleGraph V} {L : ι → List V} (h : Dec G L) :
    ∑ v, ∑ i, en (some v) (L i) = 2 * Fintype.card ι := by
  rw [sum_comm, sum_congr rfl fun i _ => sum_en (h.1 i).2]; simp [mul_comm]

theorem below {G : SimpleGraph V} {k : ℕ} (h : Splits G k) (u : V)
    (hu : ∀ v, v ≠ u → G.Adj u v) : Fintype.card V / 2 ≤ k := by
  obtain ⟨L, hL⟩ := lists_of h
  have h1 := thru hL u
  have h2 : G.degree u + 1 = Fintype.card V := by
    rw [← card_neighborFinset_eq_degree, ← card_univ, ← card_erase_add_one (mem_univ u)]
    congr 2; ext v; simp only [mem_neighborFinset, mem_erase, mem_univ, and_true]
    exact ⟨fun h => h.ne', hu v⟩
  have h3 := card_filter_le (univ : Finset (Fin k)) fun i => u ∈ L i
  rw [card_univ, Fintype.card_fin] at h3
  omega

structure PF (G : SimpleGraph V) (u : V) {κ : Type*} [Fintype κ] (A B : κ → List V)
    (z y : κ → Option V) : Prop where
  nd : ∀ k, (A k ++ B k).Nodup
  nu : ∀ k, u ∉ A k ++ B k
  zn : ∀ k, z k ≠ none
  ez : ∀ k, en (z k) (A k) ≠ 0
  ey : ∀ k, en (y k) (B k) ≠ 0
  cov : ∀ x, ∑ k, (hit (z k) x + hit (y k) x) ≤ 1
  edg : ∀ a b, a ≠ u → b ≠ u →
    ∑ k, (ed s(a, b) (A k) + ed s(a, b) (B k)) = if G.Adj a b then 1 else 0

theorem glue0 {G : SimpleGraph V} {u : V} (hu : ∀ v, v ≠ u → G.Adj u v) {κ : Type*} [Fintype κ]
    {A B : κ → List V} {z y : κ → Option V} (h : PF G u A B z y)
    (h0 : ∀ x, x ≠ u → ∑ k, (hit (z k) x + hit (y k) x) ≠ 0)
    (h1 : #{k | y k = none} ≤ 1) : p G ≤ Fintype.card V / 2 := by
  choose l l1 l2 l3 l4 l5 using fun k => join1 u (h.nd k) (h.nu k) (h.ez k) (h.ey k)
  have hz : ∀ k, z k ≠ some u := fun k hk => h.nu k (List.mem_append_left _ (en_mem (hk ▸ h.ez k)))
  have hy : ∀ k, y k ≠ some u := fun k hk => h.nu k (List.mem_append_right _ (en_mem (hk ▸ h.ey k)))
  have h2 : Splits G (Fintype.card κ) := by
    refine splits_of G l (fun k => ⟨l1 k, ?_⟩) fun x y' => ?_
    · have : A k ≠ [] := fun h' => h.zn k (by
        have := h.ez k
        rcases h3 : z k with _ | x
        · rfl
        · rw [h3, h'] at this; simp [en] at this)
      have := List.length_pos_iff.2 this
      rw [l2]; omega
    · have key : ∀ x, ∑ k, ed s(u, x) (l k) = if G.Adj u x then 1 else 0 := fun x => by
        simp only [l5]
        by_cases hx : x = u
        · subst hx; simp [hit_zero.2 (hz _), hit_zero.2 (hy _)]
        · have := h.cov x; have := h0 x hx
          rw [ite_eq_left (hu x hx)]; omega
      by_cases hx : x = u
      · subst hx; exact key y'
      by_cases hy' : y' = u
      · subst hy'; rw [Sym2.eq_swap, key, G.adj_comm]
      · rw [sum_congr rfl fun k _ => l4 k x y' hx hy', h.edg x y' hx hy']
  refine (Nat.sInf_le h2).trans ?_
  have h3 : ∑ x, ∑ k, (hit (z k) x + hit (y k) x) + 1 ≤
      Fintype.card V := by
    have h4 := h.cov
    rw [← add_sum_erase _ _ (mem_univ u)]
    have h5 := sum_le_sum fun x (_ : x ∈ univ.erase u) => h4 x
    rw [sum_eq_zero (s := (univ : Finset κ)) (by simp [hit_zero.2 (hz _), hit_zero.2 (hy _)])]
    rw [← card_eq_sum_ones, card_erase_of_mem (mem_univ u), card_univ] at h5
    have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨u⟩
    omega
  have h6 : 2 * Fintype.card κ = ∑ x, ∑ k, (hit (z k) x + hit (y k) x) + #{k | y k = none} := by
    rw [sum_comm, card_filter, ← sum_add_distrib, ← card_univ, card_eq_sum_ones, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have h7 := sum_hit (z k)
    have h8 := sum_hit (y k)
    rw [ite_eq_right (h.zn k)] at h7
    rw [sum_add_distrib]; omega
  omega

theorem glue {G : SimpleGraph V} {u : V} (hu : ∀ v, v ≠ u → G.Adj u v) (r : ℕ) :
    ∀ {κ : Type} [Fintype κ] {A B : κ → List V} {z y : κ → Option V}, PF G u A B z y →
      #{x | x ≠ u ∧ ∑ k, (hit (z k) x + hit (y k) x) = 0} = r →
      #{k | y k = none} ≤ 1 → (r ≠ 0 → ∀ k, y k ≠ none) → p G ≤ Fintype.card V / 2 := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro κ _ A B z y h hr h1 h2
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · refine glue0 hu h (fun x hx h3 => ?_) h1
    rw [card_eq_zero, filter_eq_empty_iff] at hr
    exact hr (mem_univ x) ⟨hx, h3⟩
  obtain ⟨v, hv⟩ := card_pos.1 (hr ▸ hr0)
  have hv' := (mem_filter.1 hv).2
  by_cases hr1 : r = 1
  · refine ih 0 (by omega) (κ := Option κ) (A := fun k => k.elim [v] A) (B := fun k => k.elim [] B)
      (z := fun k => k.elim (some v) z) (y := fun k => k.elim none y)
      ⟨?_, ?_, ?_, ?_, ?_, fun x => ?_, fun a b ha hb => ?_⟩ ?_ ?_ (by simp)
    · rintro (_ | k); exacts [by simp, h.nd k]
    · rintro (_ | k); exacts [by simpa using hv'.1.symm, h.nu k]
    · rintro (_ | k); exacts [by simp, h.zn k]
    · rintro (_ | k); exacts [by simp [en], h.ez k]
    · rintro (_ | k); exacts [by simp [en], h.ey k]
    · rw [Fintype.sum_option]
      by_cases hx : v = x
      · subst hx; simp [hv'.2]
      · simpa [hx] using h.cov x
    · rw [Fintype.sum_option]
      simpa [ed, lk] using h.edg a b ha hb
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro x - ⟨hx, h3⟩
      rw [Fintype.sum_option] at h3
      have h4 : x ∈ ({x | x ≠ u ∧ ∑ k, (hit (z k) x + hit (y k) x) = 0} : Finset V) := by
        rw [mem_filter]; exact ⟨mem_univ x, hx, (Nat.add_eq_zero_iff.1 h3).2⟩
      have h5 := card_le_one.1 (hr.trans hr1).le x h4 v hv
      subst h5; simp at h3
    · rw [card_filter, Fintype.sum_option, sum_eq_zero fun k _ => by simp [h2 hr0.ne' k]]; simp
  · obtain ⟨w, hw, hvw⟩ := exists_mem_ne (hr.symm ▸ (by omega : 1 < r)) v
    have hw' := (mem_filter.1 hw).2
    refine ih (r - 2) (by omega) (κ := Option κ) (A := fun k => k.elim [v] A)
      (B := fun k => k.elim [w] B) (z := fun k => k.elim (some v) z)
      (y := fun k => k.elim (some w) y)
      ⟨?_, ?_, ?_, ?_, ?_, fun x => ?_, fun a b ha hb => ?_⟩ ?_ ?_ ?_
    · rintro (_ | k); exacts [by simpa using hvw.symm, h.nd k]
    · rintro (_ | k); exacts [by simpa using ⟨hv'.1.symm, hw'.1.symm⟩, h.nu k]
    · rintro (_ | k); exacts [by simp, h.zn k]
    · rintro (_ | k); exacts [by simp [en], h.ez k]
    · rintro (_ | k); exacts [by simp [en], h.ey k]
    · rw [Fintype.sum_option]
      by_cases hx : v = x
      · subst hx; simp [hv'.2, hvw]
      · by_cases hx' : w = x
        · subst hx'; simp [hw'.2, hx]
        · simpa [hx, hx'] using h.cov x
    · rw [Fintype.sum_option]
      simpa [ed, lk] using h.edg a b ha hb
    · rw [← hr]
      have : #((({x | x ≠ u ∧ ∑ k, (hit (z k) x + hit (y k) x) = 0} : Finset V).erase v).erase w) =
          r - 2 := by
        rw [card_erase_of_mem (mem_erase.2 ⟨hvw, hw⟩), card_erase_of_mem hv, hr]; omega
      rw [hr, ← this]
      congr 1; ext x
      simp only [mem_filter, mem_univ, true_and, mem_erase, Fintype.sum_option]
      by_cases hx : v = x
      · subst hx; simp
      · by_cases hx' : w = x
        · subst hx'; simp
        · simp [hx, hx', Ne.symm hx, Ne.symm hx']
    · rw [card_filter, Fintype.sum_option, sum_eq_zero fun k _ => by simp [h2 (by omega) k]]; simp
    · rintro - (_ | k); exacts [by simp, h2 (by omega) k]
end Caminos

section Lov

theorem lov (lovasz : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      #{v : W | Even (H.degree v)} ≤ 1 → ∃ k ≤ Fintype.card W / 2, Splits H k)
    {V : Type} [Fintype V] (H : SimpleGraph V) (Q : Finset V) {u : V} (hu : u ∈ Q)
    (hQ : ∀ x y, H.Adj x y → x ∈ Q) (odd : ∀ v ∈ Q, v ≠ u → Odd (H.degree v)) :
    ∃ L : Fin (#Q / 2) → List V, Dec H L ∧ (∀ i, ∀ v ∈ L i, v ∈ Q) ∧
      (∀ v ∈ Q, v ≠ u → ∑ i, en (some v) (L i) = 1) ∧ ∑ i, en (some u) (L i) ≤ 1 := by
  obtain ⟨H', hH⟩ : ∃ H' : SimpleGraph {v // v ∈ Q}, ∀ x y, H'.Adj x y ↔ H.Adj x.1 y.1 :=
    ⟨H.comap Subtype.val, fun _ _ => Iff.rfl⟩
  have hdeg : ∀ v, H'.degree v = H.degree v.1 := fun v => by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      ← card_map (.subtype (· ∈ Q))]
    congr 1; ext x
    simp only [mem_map, mem_neighborFinset, Function.Embedding.subtype_apply, hH]
    exact ⟨by rintro ⟨x, h, rfl⟩; exact h, fun h => ⟨⟨x, hQ _ _ h.symm⟩, h, rfl⟩⟩
  obtain ⟨k, hk, hs⟩ := lovasz {v // v ∈ Q} H' (card_le_one.2 fun a ha b hb => by
    have key : ∀ a ∈ ({v | Even (H'.degree v)} : Finset {v // v ∈ Q}), a.1 = u := fun a ha => by
      by_contra h
      have := odd a.1 a.2 h
      rw [mem_filter, hdeg] at ha
      exact Nat.not_even_iff_odd.2 this ha.2
    exact Subtype.ext ((key a ha).trans (key b hb).symm))
  rw [Fintype.card_coe] at hk
  obtain ⟨L, hL⟩ := lists_of hs
  have h1 := ends_sum hL
  let u0 : {v // v ∈ Q} := ⟨u, hu⟩
  have h2 : ∀ v ∈ (univ : Finset {v // v ∈ Q}).erase u0, ∑ i, en (some v) (L i) =
      2 * ((∑ i, en (some v) (L i)) / 2) + 1 := fun v hv => by
    have h3 := thru hL v
    rw [hdeg] at h3
    obtain ⟨d, hd⟩ := odd v.1 v.2 fun h => (mem_erase.1 hv).1 (Subtype.ext h)
    omega
  rw [← add_sum_erase _ _ (mem_univ u0), sum_congr rfl h2, sum_add_distrib, ← mul_sum,
    ← card_eq_sum_ones, card_erase_of_mem (mem_univ u0), card_univ, Fintype.card_coe,
    Fintype.card_fin] at h1
  have h3 : 0 < #Q := card_pos.2 ⟨u, hu⟩
  obtain rfl : k = #Q / 2 := by omega
  have h4 : ∑ v ∈ (univ : Finset {v // v ∈ Q}).erase u0, (∑ i, en (some v) (L i)) / 2 = 0 := by
    omega
  have hm : ∀ i x, x ∉ Q → x ∉ (L i).map Subtype.val := fun i x hx h => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 h; exact hx y.2
  refine ⟨fun i => (L i).map Subtype.val, ⟨fun i => ⟨?_, fun h => (hL.1 i).2 (List.map_eq_nil_iff.1 h)⟩,
    fun x y => ?_⟩,
    fun i v hv => by_contra fun h => hm i v h hv, fun v hv hvu => ?_, ?_⟩
  · exact (hL.1 i).1.map Subtype.val_injective
  · by_cases hx : x ∈ Q
    · by_cases hy : y ∈ Q
      · have h5 := hL.2 ⟨x, hx⟩ ⟨y, hy⟩
        simp only [hH] at h5
        refine Eq.trans (sum_congr rfl fun i _ => ?_) h5
        exact ed_map Subtype.val Subtype.val_injective s(⟨x, hx⟩, ⟨y, hy⟩) (L i)
      · rw [sum_eq_zero fun i _ => ed_zero_right x (hm i y hy),
          ite_eq_right fun h => hy (hQ _ _ h.symm)]
    · rw [sum_eq_zero fun i _ => ed_zero_left y (hm i x hx), ite_eq_right fun h => hx (hQ _ _ h)]
  · have h5 : (⟨v, hv⟩ : {v // v ∈ Q}) ∈ univ.erase u0 :=
      mem_erase.2 ⟨fun h => hvu (congrArg Subtype.val h), mem_univ _⟩
    have h6 := h2 _ h5
    rw [sum_eq_zero_iff.1 h4 _ h5] at h6
    refine Eq.trans ?_ h6
    exact sum_congr rfl fun i _ => en_map Subtype.val Subtype.val_injective ⟨v, hv⟩ (L i)
  · have h6 : ∑ i, en (some u) ((L i).map Subtype.val) = ∑ i, en (some u0) (L i) :=
      sum_congr rfl fun i _ => en_map Subtype.val Subtype.val_injective u0 (L i)
    rw [h6]; omega
end Lov

theorem rot_sum {ι : Type*} [Fintype ι] (g : ι × Bool → ℕ) :
    ∑ s, g s = ∑ i, (g (i, false) + g (i, true)) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => by rw [Fintype.sum_bool, add_comm]

theorem rot_inj {Ω X : Type*} [Fintype Ω] {o : Ω → Option X} {v : X}
    (h : ∑ s, hit (o s) v ≤ 1) {s s' : Ω} (h1 : o s = some v) (h2 : o s' = some v) : s = s' := by
  by_contra hne
  have h3 := sum_le_sum_of_subset (f := fun s => hit (o s) v) (subset_univ ({s, s'} : Finset Ω))
  rw [sum_pair hne, h1, h2, hit_some, ite_eq_left rfl] at h3
  omega

theorem rot_piece {X : Type*} {l A B : List X} {z y : Option X} (a : X) (hl : l.Nodup ∧ l ≠ [])
    (h1 : (A ++ B).Nodup) (h2 : a ∉ A ++ B) (h4 : a ∉ l → A = l ∧ B = [])
    (hz : z ≠ none → en z A ≠ 0) (hy : y ≠ none → en y B ≠ 0)
    (hz' : a ∈ l → z = none → A = []) (hy' : a ∈ l → y = none → B = []) :
    ∃ l' : List X, (l'.Nodup ∧ l' ≠ []) ∧
      (∀ x, x ≠ a → en (some x) l' + (hit z x + hit y x) = en (some x) A + en (some x) B) ∧
      (∀ x y, x ≠ a → y ≠ a → ed s(x, y) l' = ed s(x, y) A + ed s(x, y) B) ∧
      ∀ x, ed s(a, x) l' = hit z x + hit y x := by
  have key : ∀ (w : Option X) (C : List X), (w ≠ none → en w C ≠ 0) → (w = none → C = []) →
      en w C ≠ 0 := fun w C h h' => by
    by_cases hw : w = none
    · rw [hw]; exact en_none.2 (h' hw)
    · exact h hw
  by_cases h : en z A ≠ 0 ∧ en y B ≠ 0
  · obtain ⟨l', h5, h6, h7⟩ := join1 a h1 h2 h.1 h.2
    exact ⟨l', ⟨h5, fun h8 => by simp [h8] at h6⟩, h7⟩
  · have hal : a ∉ l := fun hal => h ⟨key z A hz (hz' hal), key y B hy (hy' hal)⟩
    obtain ⟨h5, h6⟩ := h4 hal
    have hy0 : y = none := by
      rcases y with _ | y
      · rfl
      · exact absurd (h6 ▸ en_nil y) (hy (by simp))
    have hz0 : z = none := by
      by_contra h7
      exact h ⟨hz h7, by rw [hy0]; exact en_none.2 h6⟩
    rw [hy0, hz0, h5, h6]
    exact ⟨l, hl, fun x _ => by simp [en_nil], fun x y _ _ => by simp [ed],
      fun x => by simp [ed_zero_left _ hal]⟩

theorem rot {V ι δ : Type*} [Fintype V] [Fintype ι] {F : SimpleGraph V} {L : ι → List V}
    (hL : Dec F L) (a : V) (κ : V → Option δ) (D : Finset δ) (κa : κ a = none)
    (nb : ∀ v, F.Adj a v → ∃ z ∈ D, κ v = some z ∧ ∀ w, κ w = some z → w = v)
    (w1 : ∀ z ∈ D, 1 ≤ ∑ v with κ v = some z,
      (∑ i, en (some v) (L i) + if F.Adj a v then 1 else 0))
    (w2 : ∀ z ∈ D, ∀ z' ∈ D,
      ∑ v with κ v = some z, (∑ i, en (some v) (L i) + if F.Adj a v then 1 else 0) < 2 →
      ∑ v with κ v = some z', (∑ i, en (some v) (L i) + if F.Adj a v then 1 else 0) < 2 →
      z = z') :
    ∃ (τ : δ → V) (L' : ι → List V), (∀ z ∈ D, κ (τ z) = some z) ∧
      (∀ i, (L' i).Nodup ∧ L' i ≠ []) ∧
      (∀ v, v ≠ a → ∑ i, en (some v) (L' i) + #{z ∈ D | τ z = v} =
        ∑ i, en (some v) (L i) + if F.Adj a v then 1 else 0) ∧
      (∀ x y, x ≠ a → y ≠ a → ∑ i, ed s(x, y) (L' i) = ∑ i, ed s(x, y) (L i)) ∧
      ∀ y, ∑ i, ed s(a, y) (L' i) = #{z ∈ D | τ z = y} := by
  choose A B c1 c2 c3 c4 c5 c6 c7 using fun i => cut a (hL.1 i).1
  let seg : ι × Bool → List V := fun s => cond s.2 (B s.1) (A s.1)
  let m : ι × Bool → Option V := fun s =>
    if a ∈ L s.1 then cond s.2 (B s.1).head? (A s.1).getLast? else none
  have hadj : ∀ v, ∑ i, ed s(a, v) (L i) = if F.Adj a v then 1 else 0 := hL.2 a
  have hseg : ∀ v, v ≠ a → ∑ s, en (some v) (seg s) =
      ∑ i, en (some v) (L i) + if F.Adj a v then 1 else 0 := fun v hv => by
    rw [rot_sum, ← hadj v, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => c3 i v hv
  have hm : ∀ v, ∑ s, hit (m s) v = if F.Adj a v then 1 else 0 := fun v => by
    rw [rot_sum, ← hadj v]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : a ∈ L i
    · rw [c5 i h v]; simp [m, h]
    · rw [ed_zero_left _ h]; simp [m, h]
  have hm1 : ∀ s v, m s = some v → en (some v) (seg s) ≠ 0 := by
    rintro ⟨i, b⟩ v h1
    by_cases h : a ∈ L i
    · cases b <;> simp only [m, h, ite_true, Bool.cond_true, Bool.cond_false] at h1 <;> simp [seg, en, h1]
    · simp [m, h] at h1
  have hm2 : ∀ i b, a ∈ L i → m (i, b) = none → seg (i, b) = [] := fun i b h h1 => by
    cases b <;> simpa [m, seg, h] using h1
  let W : {z // z ∈ D} → ι × Bool → ℕ := fun z s => ∑ v with κ v = some z.1, en (some v) (seg s)
  have hW : ∀ z, ∑ s, W z s = ∑ v with κ v = some z.1,
      (∑ i, en (some v) (L i) + if F.Adj a v then 1 else 0) := fun z => by
    refine Finset.sum_comm.trans (sum_congr rfl fun v hv => hseg v fun h => ?_)
    rw [h, mem_filter, κa] at hv
    simp at hv
  obtain ⟨f₀, hf₀, hf₁⟩ := whall W (fun z => by rw [hW]; exact w1 z.1 z.2)
    (fun z z' h h' => by
      rw [hW] at h h'; exact Subtype.ext (w2 z.1 z.2 z'.1 z'.2 h h'))
    (fun s => by
      refine le_trans ?_ (sum_en_le (seg s))
      refine le_trans (sum_biUnion (s := (univ : Finset {z // z ∈ D}))
        (t := fun z => ({v | κ v = some z.1} : Finset V)) (f := fun v => en (some v) (seg s))
        ?_).ge (sum_le_sum_of_subset (subset_univ _))
      intro z _ z' _ h
      refine disjoint_left.2 fun v h1 h2 => h (Subtype.ext (Option.some.inj ?_))
      exact (mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  have hg : ∀ s : ({s | m s ≠ none} : Set (ι × Bool)), ∃ z : {z // z ∈ D}, W z s ≠ 0 ∧
      ∃ v, m s = some v ∧ κ v = some z.1 ∧ ∀ w, κ w = some z.1 → w = v := fun s => by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 s.2
    have h1 : F.Adj a v := by
      by_contra h
      have h2 := hm v
      rw [ite_eq_right h, sum_eq_zero_iff] at h2
      exact hit_zero.1 (h2 s.1 (mem_univ _)) hv
    obtain ⟨z, hz, h2, h3⟩ := nb v h1
    exact ⟨⟨z, hz⟩, fun h4 => hm1 _ _ hv (sum_eq_zero_iff.1 h4 v (mem_filter.2 ⟨mem_univ _, h2⟩)),
      v, hv, h2, h3⟩
  choose g hg1 n hg2 hg3 hg4 using hg
  obtain ⟨f, hf, hf1, hf2⟩ := both (fun z s => W z s ≠ 0) {s | m s ≠ none} f₀ hf₀ hf₁ g
    (fun s s' h => by
      have h1 : n s = n s' := hg4 s' _ (h ▸ hg3 s)
      refine Subtype.ext (rot_inj (o := m) (v := n s') ?_ (h1 ▸ hg2 s) (hg2 s'))
      rw [hm]; split_ifs <;> omega) hg1
  have hτ : ∀ z, ∃ v, ∀ h : z ∈ D, κ v = some z ∧ en (some v) (seg (f ⟨z, h⟩)) ≠ 0 := fun z => by
    by_cases h : z ∈ D
    · obtain ⟨v, hv, h1⟩ := exists_ne_zero_of_sum_ne_zero (hf1 ⟨z, h⟩)
      exact ⟨v, fun _ => ⟨(mem_filter.1 hv).2, h1⟩⟩
    · exact ⟨a, fun h' => absurd h' h⟩
  choose τ hτ using hτ
  let o : ι × Bool → Option V := Function.extend f (fun z => some (τ z.1)) fun _ => none
  have o1 : ∀ z, o (f z) = some (τ z.1) := fun z => hf.extend_apply _ _ z
  have o2 : ∀ s, (¬ ∃ z, f z = s) → o s = none := fun s hs => Function.extend_apply' _ _ s hs
  have o3 : ∀ s, o s ≠ none → en (o s) (seg s) ≠ 0 := fun s hs => by
    by_cases h : ∃ z, f z = s
    · obtain ⟨z, rfl⟩ := h
      rw [o1]; exact (hτ z.1 z.2).2
    · exact absurd (o2 s h) hs
  have o4 : ∀ i b, a ∈ L i → o (i, b) = none → seg (i, b) = [] := fun i b h h1 => by
    refine hm2 i b h (by_contra fun h2 => ?_)
    obtain ⟨z, hz⟩ := hf2 (i, b) h2
    rw [← hz, o1] at h1
    cases h1
  have o5 : ∀ y, ∑ i, (hit (o (i, false)) y + hit (o (i, true)) y) = #{z ∈ D | τ z = y} :=
      fun y => by
    rw [← rot_sum fun s => hit (o s) y, card_filter, ← sum_coe_sort D]
    refine (Fintype.sum_of_injective f hf _ _ (fun s hs => ?_) fun z => ?_).symm
    · rw [o2 s hs, hit_none]
    · rw [o1, hit_some]
  choose L' p1 p2 p3 p4 using fun i => rot_piece a (hL.1 i) (c1 i) (c2 i) (c7 i)
    (o3 (i, false)) (o3 (i, true)) (o4 i false) (o4 i true)
  refine ⟨τ, L', fun z hz => (hτ z hz).1, p1, fun v hv => ?_, fun x y hx hy => ?_, fun y => ?_⟩
  · rw [← o5 v, ← hadj v, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => (p2 i v hv).trans (c3 i v hv)
  · exact sum_congr rfl fun i _ => (p3 i x y hx hy).trans (c4 i x y hx hy)
  · rw [← o5 y]
    exact sum_congr rfl fun i _ => p4 i y

section InsPaso

theorem ins_card {α : Type*} (s : Finset α) (q : α → Prop)
    (h : ∀ a ∈ s, ∀ b ∈ s, q a → q b → a = b) :
    #{a ∈ s | q a} = if ∃ a ∈ s, q a then 1 else 0 := by
  split_ifs with h1
  · obtain ⟨a, ha, hq⟩ := h1
    refine card_eq_one.2 ⟨a, ?_⟩
    ext b
    simp only [mem_filter, mem_singleton]
    exact ⟨fun hb => h b hb.1 a ha hb.2 hq, by rintro rfl; exact ⟨ha, hq⟩⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun a ha hq => h1 ⟨a, ha, hq⟩

theorem ins_step {V ι β : Type*} [Fintype V] [Fintype ι] [Fintype β] {F : SimpleGraph V}
    {L : ι → List V} (hL : Dec F L) (a u : V) (r : V → β → Prop)
    (r1 : ∀ v j j', r v j → r v j' → j = j') (r2 : ∀ v j, r v j → v ≠ a ∧ ¬ F.Adj a v)
    (K : Finset β) (h1 : ∀ v, F.Adj a v → v ≠ u → 1 ≤ ∑ i, en (some v) (L i))
    (h2 : ∀ j ∈ K, 2 ≤ ∑ v with r v j, ∑ i, en (some v) (L i)) :
    ∃ τ : β → V, (∀ j ∈ K, r (τ j) j) ∧ ∀ F' : SimpleGraph V,
      (∀ x y, F'.Adj x y ↔ F.Adj x y ∨ ∃ j ∈ K, s(x, y) = s(a, τ j)) →
      ∃ L' : ι → List V, Dec F' L' ∧
        (∀ v, v ≠ a → ∑ i, en (some v) (L' i) + (if ∃ j ∈ K, τ j = v then 1 else 0) =
          ∑ i, en (some v) (L i)) ∧
        ∑ i, en (some a) (L' i) = ∑ i, en (some a) (L i) + #K := by
  obtain ⟨q, hq⟩ : ∃ q : V → Option β, ∀ v j, q v = some j ↔ r v j := by
    refine ⟨fun v => if hv : ∃ j, r v j then some hv.choose else none, fun v j => ?_⟩
    by_cases hv : ∃ j, r v j
    · simp only [dite_eq_left hv, Option.some.injEq]
      exact ⟨fun h' => h' ▸ hv.choose_spec, fun h' => r1 v _ _ hv.choose_spec h'⟩
    · simp only [dite_eq_right hv]
      exact ⟨fun h' => by simp at h', fun h' => absurd ⟨j, h'⟩ hv⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : V → Option (V ⊕ β),
      ∀ v, κ v = if F.Adj a v then some (.inl v) else (q v).map .inr := ⟨_, fun _ => rfl⟩
  have k1 : ∀ v w, κ w = some (.inl v) ↔ F.Adj a v ∧ w = v := fun v w => by
    rw [hκ]
    split_ifs with h
    · simp only [Option.some.injEq, Sum.inl.injEq]
      exact ⟨by rintro rfl; exact ⟨h, rfl⟩, fun h' => h'.2⟩
    · simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false, false_iff]
      rintro ⟨h', rfl⟩
      exact h h'
  have k2 : ∀ j w, κ w = some (.inr j) ↔ r w j := fun j w => by
    rw [hκ]
    split_ifs with h
    · simp only [Option.some.injEq, reduceCtorEq, false_iff]
      exact fun h' => (r2 w j h').2 h
    · simp [hq]
  obtain ⟨D, d1, d2⟩ : ∃ D : Finset (V ⊕ β), (∀ v, .inl v ∈ D ↔ F.Adj a v) ∧
      ∀ j, .inr j ∈ D ↔ j ∈ K :=
    ⟨univ.filter fun z => Sum.elim (F.Adj a) (· ∈ K) z, fun v => by simp, fun j => by simp⟩
  have hw : ∀ z ∈ D, 1 ≤ ∑ v with κ v = some z,
      (∑ i, en (some v) (L i) + if F.Adj a v then 1 else 0) ∧
      (∑ v with κ v = some z, (∑ i, en (some v) (L i) + if F.Adj a v then 1 else 0) < 2 →
        z = .inl u) := by
    rintro (v | j) hz
    · have h3 := (d1 v).1 hz
      have h4 : ({w | κ w = some (.inl v)} : Finset V) = {v} := by
        ext w; simp [k1, h3]
      rw [h4, sum_singleton, ite_eq_left h3]
      refine ⟨by omega, fun h5 => ?_⟩
      by_contra h6
      have := h1 v h3 fun h7 => h6 (h7 ▸ rfl)
      omega
    · have h3 := h2 j ((d2 j).1 hz)
      have h4 : ({w | κ w = some (.inr j)} : Finset V) = ({w | r w j} : Finset V) := by
        ext w; simp [k2]
      have h5 : ∑ v with r v j, ∑ i, en (some v) (L i) ≤
          ∑ v with r v j, (∑ i, en (some v) (L i) + if F.Adj a v then 1 else 0) :=
        sum_le_sum fun v _ => Nat.le_add_right _ _
      rw [h4]
      exact ⟨by omega, fun h6 => by omega⟩
  obtain ⟨τ, L', t1, t2, t3, t4, t5⟩ := rot hL a κ D
    (by
      rw [hκ, ite_eq_right (F.loopless.irrefl a), Option.map_eq_none_iff]
      rcases h3 : q a with _ | j
      · rfl
      · exact absurd rfl (r2 a j ((hq a j).1 h3)).1)
    (fun v hv => ⟨.inl v, (d1 v).2 hv, (k1 v v).2 ⟨hv, rfl⟩, fun w hw => ((k1 v w).1 hw).2⟩)
    (fun z hz => by convert (hw z hz).1)
    (fun z hz z' hz' h3 h4 => 
      ((hw z hz).2 (by convert h3)).trans ((hw z' hz').2 (by convert h4)).symm)
  have t6 : ∀ v, F.Adj a v → τ (.inl v) = v := fun v hv =>
    ((k1 v _).1 (t1 _ ((d1 v).2 hv))).2
  have t7 : ∀ j ∈ K, r (τ (.inr j)) j := fun j hj => (k2 j _).1 (t1 _ ((d2 j).2 hj))
  have cnt : ∀ v, #{z ∈ D | τ z = v} =
      (if F.Adj a v then 1 else 0) + if ∃ j ∈ K, τ (.inr j) = v then 1 else 0 := fun v => by
    have h3 : ({z ∈ D | τ z = v} : Finset (V ⊕ β)) =
        (if F.Adj a v then {v} else ∅ : Finset V).disjSum {j ∈ K | τ (.inr j) = v} := by
      ext (x | j)
      · simp only [mem_filter, d1, inl_mem_disjSum]
        constructor
        · rintro ⟨h3, h4⟩
          rw [t6 x h3] at h4
          subst h4
          simp [h3]
        · intro h3
          split_ifs at h3 with h4
          · obtain rfl := mem_singleton.1 h3
            exact ⟨h4, t6 x h4⟩
          · simp at h3
      · simp [d2]
    rw [h3, card_disjSum, ins_card K (fun j => τ (.inr j) = v) fun j hj j' hj' h4 h5 =>
      r1 v j j' (h4 ▸ t7 j hj) (h5 ▸ t7 j' hj')]
    congr 1
    split_ifs <;> simp
  refine ⟨fun j => τ (.inr j), t7, fun F' hF' => ?_⟩
  have h3 : ∀ y, ∑ i, ed s(a, y) (L' i) = if F'.Adj a y then 1 else 0 := fun y => by
    have h4 : F'.Adj a y ↔ F.Adj a y ∨ ∃ j ∈ K, τ (.inr j) = y := by
      rw [hF']; simp only [Sym2.congr_right, eq_comm]
    rw [t5, cnt]
    by_cases h5 : F.Adj a y
    · have h6 : ¬ ∃ j ∈ K, τ (.inr j) = y := by
        rintro ⟨j, hj, rfl⟩
        exact (r2 _ j (t7 j hj)).2 h5
      rw [ite_eq_left h5, ite_eq_right h6, ite_eq_left (h4.2 (.inl h5))]
    · by_cases h6 : ∃ j ∈ K, τ (.inr j) = y
      · rw [ite_eq_right h5, ite_eq_left h6, ite_eq_left (h4.2 (.inr h6))]
      · rw [ite_eq_right h5, ite_eq_right h6, ite_eq_right fun h7 => (h4.1 h7).elim h5 h6]
  have hd : Dec F' L' := by
    refine ⟨t2, fun x y => ?_⟩
    by_cases hx : x = a
    · rw [hx]; exact h3 y
    by_cases hy : y = a
    · rw [hy, Sym2.eq_swap, h3, F'.adj_comm]
    rw [t4 x y hx hy, hL.2]
    congr 1
    rw [eq_iff_iff, hF']
    refine ⟨.inl, ?_⟩
    rintro (h4 | ⟨j, -, h4⟩)
    · exact h4
    · rcases Sym2.eq_iff.1 h4 with ⟨h5, -⟩ | ⟨-, h5⟩
      · exact absurd h5 hx
      · exact absurd h5 hy
  have h4 : ∀ v, v ≠ a → ∑ i, en (some v) (L' i) +
      (if ∃ j ∈ K, τ (.inr j) = v then 1 else 0) = ∑ i, en (some v) (L i) := fun v hv => by
    have h5 := t3 v hv
    rw [cnt] at h5
    omega
  refine ⟨L', hd, h4, ?_⟩
  have h5 := ends_sum hL
  have h6 := ends_sum hd
  have h7 : #K = ∑ v, if ∃ j ∈ K, τ (.inr j) = v then 1 else 0 := by
    rw [card_eq_sum_card_fiberwise (f := fun j => τ (.inr j)) (t := univ) fun _ _ => by simp]
    exact sum_congr rfl fun v _ => ins_card K (fun j => τ (.inr j) = v)
      fun j hj j' hj' h4 h5 =>
      r1 v j j' (h4 ▸ t7 j hj) (h5 ▸ t7 j' hj')
  rw [← add_sum_erase _ _ (mem_univ a)] at h5 h6 h7
  have h8 : ¬ ∃ j ∈ K, τ (.inr j) = a := by
    rintro ⟨j, hj, h9⟩
    exact (r2 _ j (t7 j hj)).1 h9
  have h9 := sum_congr rfl fun v (hv : v ∈ univ.erase a) => h4 v (mem_erase.1 hv).1
  rw [sum_add_distrib] at h9
  rw [ite_eq_right h8] at h7
  omega

end InsPaso

section InsEstado
variable {V : Type} [Fintype V] {t : ℕ}

def InsF (H : SimpleGraph V) (c : Fin t → V) (h : Fin t × Bool → V) (A B : Finset (Fin t))
    (ε : Fin t → Bool) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ ∀ j b, s(x, y) = s(c j, h (j, b)) → if b = ε j then j ∈ A else j ∈ B
  symm := ⟨fun _ _ hx => ⟨hx.1.symm, fun j b hj => hx.2 j b (Sym2.eq_swap.trans hj)⟩⟩
  loopless := ⟨fun x hx => H.loopless.irrefl x hx.1⟩

structure InsC (H : SimpleGraph V) (Q W : Finset V) (u : V) (h : Fin t × Bool → V)
    (c : Fin t → V) : Prop where
  huW : u ∉ W
  hWQ : W ⊆ Q
  hQ : ∀ x y, H.Adj x y → x ∈ Q
  hi : h.Injective
  hhu : ∀ s, h s ≠ u
  hhW : ∀ s, h s ∉ W
  hcW : ∀ j, c j ∈ W
  hc : ∀ j b, H.Adj (c j) (h (j, b))
  nb : ∀ j b x, H.Adj x (h (j, b)) → x ∈ W

structure InsSt (H : SimpleGraph V) (Q : Finset V) (u : V) (h : Fin t × Bool → V) (c : Fin t → V)
    (A B : Finset (Fin t)) (ε : Fin t → Bool) (L : Fin (#Q / 2) → List V) : Prop where
  dec : Dec (InsF H c h A B ε) L
  out : ∀ v ∉ Q, ∑ i, en (some v) (L i) = 0
  pu : ∑ i, en (some u) (L i) ≤ 1
  ord : ∀ v ∈ Q, v ≠ u → (∀ s, h s ≠ v) → ∑ i, en (some v) (L i) = 1 + #{j ∈ A \ B | c j = v}
  lo : ∀ j, ∑ i, en (some (h (j, ε j))) (L i) = if j ∈ A then 0 else 1
  hi : ∀ j, ∑ i, en (some (h (j, !ε j))) (L i) = if j ∈ B then 2 else 1

variable {H : SimpleGraph V} {Q W : Finset V} {u : V} {h : Fin t × Bool → V} {c : Fin t → V}
  {A B : Finset (Fin t)} {ε : Fin t → Bool} {L : Fin (#Q / 2) → List V}

omit [Fintype V] in
theorem InsC.inj (C : InsC H Q W u h c) {j j' : Fin t} {b b' : Bool}
    (h' : h (j, b) = h (j', b')) : j = j' ∧ b = b' := by
  simpa using C.hi h'

omit [Fintype V] in
theorem InsC.edge (C : InsC H Q W u h c) {j j' : Fin t} {b b' : Bool}
    (h' : s(c j, h (j, b)) = s(c j', h (j', b'))) : j = j' ∧ b = b' := by
  rcases Sym2.eq_iff.1 h' with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact C.inj h2
  · exact absurd (h1 ▸ C.hcW j) (C.hhW _)

omit [Fintype V] in
theorem InsC.pair (C : InsC H Q W u h c) {j : Fin t} {b : Bool} :
    (InsF H c h A B ε).Adj (c j) (h (j, b)) ↔ if b = ε j then j ∈ A else j ∈ B :=
  ⟨fun h' => h'.2 j b rfl, fun h' => ⟨C.hc j b, fun j' b' h2 => by
    obtain ⟨rfl, rfl⟩ := C.edge h2
    exact h'⟩⟩

omit [Fintype V] in
theorem InsC.ne (C : InsC H Q W u h c) (s : Fin t × Bool) (j : Fin t) : c j ≠ h s :=
  fun h' => C.hhW s (h' ▸ C.hcW j)

theorem InsC.second (C : InsC H Q W u h c) (S : InsSt H Q u h c A B ε L) {j : Fin t}
    (hA : j ∈ A) (hB : j ∉ B) : ∃ L', InsSt H Q u h c A (insert j B) ε L' := by
  have n2 : (!ε j) ≠ ε j := by simp
  have p1 : ¬ (InsF H c h A B ε).Adj (h (j, !ε j)) (c j) := fun h' => by
    have h1 := C.pair.1 h'.symm
    rw [ite_eq_right n2] at h1
    exact hB h1
  have fc : ∀ v ∈ W, ∑ i, en (some v) (L i) = 1 + #{j ∈ A \ B | c j = v} := fun v hv =>
    S.ord v (C.hWQ hv) (by rintro rfl; exact C.huW hv) fun s h' => C.hhW s (h' ▸ hv)
  obtain ⟨τ, t1, t2⟩ := ins_step S.dec (h (j, !ε j)) u (fun v (_ : Unit) => v = c j)
    (fun _ _ _ _ _ => rfl) (by rintro v - rfl; exact ⟨C.ne _ _, p1⟩) {()}
    (fun v hv _ => by rw [fc v (C.nb _ _ _ hv.1.symm)]; omega)
    (fun _ _ => by
      refine le_trans ?_ (single_le_sum (f := fun v => ∑ i, en (some v) (L i))
        (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ (c j), rfl⟩))
      have h1 : 0 < #{j' ∈ A \ B | c j' = c j} := card_pos.2 ⟨j, by simp [hA, hB]⟩
      have h2 := fc _ (C.hcW j)
      omega)
  have t3 : τ () = c j := t1 () (by simp)
  obtain ⟨L', d, e1, e2⟩ := t2 (InsF H c h A (insert j B) ε) (fun x y => by
    have h0 : (∃ z ∈ ({()} : Finset Unit), s(x, y) = s(h (j, !ε j), τ z)) ↔
        s(x, y) = s(h (j, !ε j), c j) := by simp [t3]
    rw [h0]
    constructor
    · intro h1
      by_cases h2 : s(x, y) = s(h (j, !ε j), c j)
      · exact .inr h2
      · refine .inl ⟨h1.1, fun j' b' h3 => ?_⟩
        have h4 := h1.2 j' b' h3
        split_ifs at h4 ⊢ with h5
        · exact h4
        · rcases mem_insert.1 h4 with rfl | h6
          · refine absurd (h3.trans ?_) h2
            rw [Sym2.eq_swap, Bool.eq_not_of_ne h5]
          · exact h6
    · rintro (h1 | h1)
      · refine ⟨h1.1, fun j' b' h3 => ?_⟩
        have h4 := h1.2 j' b' h3
        split_ifs at h4 ⊢
        exacts [h4, mem_insert_of_mem h4]
      · have h2 : (InsF H c h A (insert j B) ε).Adj (c j) (h (j, !ε j)) :=
          C.pair.2 (by rw [ite_eq_right n2]; exact mem_insert_self _ _)
        rcases Sym2.eq_iff.1 h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [h3, h4]; exact h2.symm
        · rw [h3, h4]; exact h2)
  have e3 : ∀ v, v ≠ h (j, !ε j) → ∑ i, en (some v) (L' i) + (if c j = v then 1 else 0) =
      ∑ i, en (some v) (L i) := fun v hv => by simpa [t3] using e1 v hv
  refine ⟨L', d, fun v hv => ?_, ?_, fun v hv hvu hvh => ?_, fun j' => ?_, fun j' => ?_⟩
  · have h1 := e3 v fun h' => hv (h' ▸ C.hQ _ _ (C.hc j _).symm)
    have h2 := S.out v hv
    omega
  · have h1 := e3 u (C.hhu _).symm
    have h2 := S.pu
    omega
  · have h1 := e3 v (hvh _).symm
    have h2 := S.ord v hv hvu hvh
    have h3 : #{j' ∈ A \ insert j B | c j' = v} + (if c j = v then 1 else 0) =
        #{j' ∈ A \ B | c j' = v} := by
      have h4 : ({j' ∈ A \ insert j B | c j' = v} : Finset (Fin t)) =
          ({j' ∈ A \ B | c j' = v} : Finset (Fin t)).erase j := by
        ext; simp; tauto
      rw [h4]
      split_ifs with h5
      · exact card_erase_add_one (by simp [hA, hB, h5])
      · rw [erase_eq_of_notMem (by simp [h5]), add_zero]
    omega
  · have h1 := e3 (h (j', ε j')) fun h' => by
      obtain ⟨rfl, h2⟩ := C.inj h'
      exact n2 h2.symm
    rw [ite_eq_right (C.ne _ _), S.lo] at h1
    exact h1
  · by_cases hj : j' = j
    · subst hj
      rw [e2, S.hi, ite_eq_right hB, ite_eq_left (mem_insert_self _ _)]
      rfl
    · have h1 := e3 (h (j', !ε j')) fun h' => hj (C.inj h').1
      rw [ite_eq_right (C.ne _ _), S.hi] at h1
      simpa [hj] using h1

theorem InsC.first (C : InsC H Q W u h c) (S : InsSt H Q u h c A A ε L) {a : V} (ha : a ∈ W)
    (hA : ∀ j b, H.Adj a (h (j, b)) → j ∉ A) :
    ∃ ε' L', InsSt H Q u h c (A ∪ ({j | c j = a} : Finset (Fin t))) A ε' L' := by
  have f1 : ∀ j b, j ∉ A → ∑ i, en (some (h (j, b))) (L i) = 1 := fun j b hj => by
    by_cases hb : b = ε j
    · rw [hb, S.lo, ite_eq_right hj]
    · rw [Bool.eq_not_of_ne hb, S.hi, ite_eq_right hj]
  have k1 : ∀ j, c j = a → j ∉ A := fun j hj => hA j true (hj ▸ C.hc j true)
  have p1 : ∀ j b, c j = a → ¬ (InsF H c h A A ε).Adj a (h (j, b)) := fun j b hj h' => by
    have h1 := h'.2 j b (by rw [hj])
    rw [ite_self] at h1
    exact k1 j hj h1
  obtain ⟨K, hK⟩ : ∃ K : Finset (Fin t), K = ({j | c j = a} : Finset (Fin t)) := ⟨_, rfl⟩
  have mK : ∀ j, j ∈ K ↔ c j = a := fun j => by simp [hK]
  rw [← hK]
  obtain ⟨τ, t1, t2⟩ := ins_step S.dec a u (fun v j => c j = a ∧ ∃ b, h (j, b) = v)
    (by
      rintro v j j' ⟨-, b, rfl⟩ ⟨-, b', h'⟩
      exact (C.inj h').1.symm)
    (by
      rintro v j ⟨hj, b, rfl⟩
      exact ⟨fun h' => C.hhW _ (h' ▸ ha), p1 j b hj⟩)
    K
    (fun v hv hvu => by
      by_cases h1 : ∃ s, h s = v
      · obtain ⟨⟨j, b⟩, rfl⟩ := h1
        rw [f1 j b (hA j b hv.1)]
      · rw [S.ord v (C.hQ _ _ hv.1.symm) hvu fun s hs => h1 ⟨s, hs⟩]
        omega)
    (fun j hj => by
      have hj := (mK j).1 hj
      refine le_trans ?_ (sum_le_sum_of_subset (s := {h (j, true), h (j, false)}) fun v hv => ?_)
      · rw [sum_pair (C.hi.ne (by simp)), f1 _ _ (k1 j hj), f1 _ _ (k1 j hj)]
      · rw [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [hj])
  obtain ⟨ε', h1, h2⟩ : ∃ ε' : Fin t → Bool, (∀ j, c j = a → h (j, ε' j) = τ j) ∧
      ∀ j, c j ≠ a → ε' j = ε j := by
    have h1 : ∀ j, ∃ b, (c j = a → h (j, b) = τ j) ∧ (c j ≠ a → b = ε j) := fun j => by
      by_cases hj : c j = a
      · obtain ⟨-, b, hb⟩ := t1 j ((mK j).2 hj)
        exact ⟨b, fun _ => hb, fun h' => absurd hj h'⟩
      · exact ⟨ε j, fun h' => absurd h' hj, fun _ => rfl⟩
    choose e h2 using h1
    exact ⟨e, fun j => (h2 j).1, fun j => (h2 j).2⟩
  obtain ⟨L', d, e1, e2⟩ := t2 (InsF H c h (A ∪ K) A ε') (fun x y => by
    constructor
    · intro h3
      by_cases h4 : ∃ j ∈ K, s(x, y) = s(a, τ j)
      · exact .inr h4
      · refine .inl ⟨h3.1, fun j b h5 => ?_⟩
        have h6 := h3.2 j b h5
        rw [ite_self]
        split_ifs at h6 with h7
        · rcases mem_union.1 h6 with h8 | h8
          · exact h8
          · exact absurd ⟨j, h8, by rw [h5, h7, h1 j ((mK j).1 h8), (mK j).1 h8]⟩ h4
        · exact h6
    · rintro (h3 | ⟨j, hj, h3⟩)
      · refine ⟨h3.1, fun j b h5 => ?_⟩
        have h6 := h3.2 j b h5
        rw [ite_self] at h6
        split_ifs
        exacts [mem_union_left _ h6, h6]
      · have h4 : (InsF H c h (A ∪ K) A ε').Adj (c j) (h (j, ε' j)) :=
          C.pair.2 (by rw [ite_eq_left rfl]; exact mem_union_right _ hj)
        rw [h1 j ((mK j).1 hj), (mK j).1 hj] at h4
        rcases Sym2.eq_iff.1 h3 with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · rw [h5, h6]; exact h4
        · rw [h5, h6]; exact h4.symm)
  have g1 : ∀ v, (∀ s, h s ≠ v) → ¬ ∃ j ∈ K, τ j = v := by
    rintro v hv ⟨j, hj, rfl⟩
    exact hv _ (h1 j ((mK j).1 hj))
  have g2 : ∀ j b, (∃ j' ∈ K, τ j' = h (j, b)) ↔ c j = a ∧ b = ε' j := fun j b => by
    constructor
    · rintro ⟨j', hj', h'⟩
      rw [← h1 j' ((mK j').1 hj')] at h'
      obtain ⟨rfl, rfl⟩ := C.inj h'
      exact ⟨(mK j').1 hj', rfl⟩
    · rintro ⟨hj, rfl⟩
      exact ⟨j, (mK j).2 hj, (h1 j hj).symm⟩
  have e3 : ∀ j b, ∑ i, en (some (h (j, b))) (L' i) + (if c j = a ∧ b = ε' j then 1 else 0) =
      ∑ i, en (some (h (j, b))) (L i) := fun j b => by
    have h3 := e1 (h (j, b)) fun h' => C.hhW _ (h' ▸ ha)
    simpa only [g2] using h3
  refine ⟨ε', L', d, fun v hv => ?_, ?_, fun v hv hvu hvh => ?_, fun j => ?_, fun j => ?_⟩
  · have h3 := e1 v (by rintro rfl; exact hv (C.hWQ ha))
    have h4 := S.out v hv
    omega
  · have h3 := e1 u (by rintro rfl; exact C.huW ha)
    have h4 := S.pu
    omega
  · by_cases hva : v = a
    · have h3 : ({j ∈ (A ∪ K) \ A | c j = v} : Finset (Fin t)) = K := by
        ext j
        simp only [mem_filter, mem_sdiff, mem_union, mK, hva]
        exact ⟨fun h' => h'.2, fun h' => ⟨⟨.inr h', k1 j h'⟩, h'⟩⟩
      rw [h3, hva, e2, ← hva, S.ord v hv hvu hvh]
      simp
    · have h3 : ({j ∈ (A ∪ K) \ A | c j = v} : Finset (Fin t)) = ∅ := by
        ext j
        simp only [mem_filter, mem_sdiff, mem_union, mK, notMem_empty, iff_false]
        rintro ⟨⟨h4 | h4, h5⟩, h6⟩
        · exact h5 h4
        · exact hva (h6.symm.trans h4)
      have h4 := e1 v hva
      rw [ite_eq_right (g1 v hvh), S.ord v hv hvu hvh] at h4
      rw [h3]
      simpa using h4
  · have h3 := e3 j (ε' j)
    by_cases hj : c j = a
    · rw [ite_eq_left ⟨hj, rfl⟩, f1 _ _ (k1 j hj)] at h3
      rw [ite_eq_left (mem_union_right _ ((mK j).2 hj))]
      omega
    · rw [ite_eq_right fun h' => hj h'.1, h2 j hj, S.lo] at h3
      rw [h2 j hj]
      simpa [mK, hj] using h3
  · have h3 := e3 j (!ε' j)
    rw [ite_eq_right (by simp)] at h3
    by_cases hj : c j = a
    · rw [f1 _ _ (k1 j hj)] at h3
      rw [ite_eq_right (k1 j hj)]
      exact h3
    · rw [h2 j hj, S.hi] at h3
      rw [h2 j hj]
      exact h3

theorem InsC.all (C : InsC H Q W u h c) (n : ℕ) : ∀ {B : Finset (Fin t)}
    {L : Fin (#Q / 2) → List V}, B ⊆ A → #(A \ B) = n → InsSt H Q u h c A B ε L →
      ∃ L', InsSt H Q u h c A A ε L' := by
  induction n with
  | zero =>
    intro B L h1 h2 S
    obtain rfl := h1.antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h2))
    exact ⟨L, S⟩
  | succ n ih =>
    intro B L h1 h2 S
    obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < #(A \ B))
    have hj' := mem_sdiff.1 hj
    obtain ⟨L', S'⟩ := C.second S hj'.1 hj'.2
    refine ih (insert_subset hj'.1 h1) ?_ S'
    rw [sdiff_insert, card_erase_of_mem hj, h2]
    rfl

theorem InsC.down (C : InsC H Q W u h c) (ρ : V → ℕ) (hρ : ρ.Injective)
    (first : ∀ j b x, H.Adj x (h (j, b)) → x ∈ W ∧ ρ (c j) ≤ ρ x) (n : ℕ)
    (S : ∃ ε L, InsSt H Q u h c {j | n + 1 ≤ ρ (c j)} {j | n + 1 ≤ ρ (c j)} ε L) :
    ∃ ε L, InsSt H Q u h c {j | n ≤ ρ (c j)} {j | n ≤ ρ (c j)} ε L := by
  obtain ⟨ε, L, S⟩ := S
  by_cases hn : ∃ j, ρ (c j) = n
  · obtain ⟨j₀, hj⟩ := hn
    obtain ⟨ε', L', S'⟩ := C.first S (C.hcW j₀) fun j b h' => by
      have := (first j b _ h').2
      simp only [mem_filter, mem_univ, true_and]
      omega
    have h1 : (({j | n + 1 ≤ ρ (c j)} : Finset (Fin t)) ∪ ({j | c j = c j₀} : Finset (Fin t))) =
        ({j | n ≤ ρ (c j)} : Finset (Fin t)) := by
      ext j
      simp only [mem_union, mem_filter, mem_univ, true_and, ← hρ.eq_iff, hj]
      omega
    rw [h1] at S'
    exact ⟨ε', C.all _ (fun j => by simp only [mem_filter, mem_univ, true_and]; omega) rfl S'⟩
  · have h1 : ({j | n ≤ ρ (c j)} : Finset (Fin t)) = ({j | n + 1 ≤ ρ (c j)} : Finset (Fin t)) := by
      ext j
      have : ρ (c j) ≠ n := fun h' => hn ⟨j, h'⟩
      simp only [mem_filter, mem_univ, true_and]
      omega
    rw [h1]
    exact ⟨ε, L, S⟩

theorem InsC.start (C : InsC H Q W u h c)
    (lovasz : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      #{v : W | Even (H.degree v)} ≤ 1 → ∃ k ≤ Fintype.card W / 2, Splits H k) (hu : u ∈ Q)
    (odd : ∀ v ∈ Q, v ≠ u → (∀ s, h s ≠ v) → Odd (H.degree v))
    (even : ∀ s, Even (H.degree (h s))) (ε : Fin t → Bool) :
    ∃ L, InsSt H Q u h c ∅ ∅ ε L := by
  obtain ⟨F, hF⟩ : ∃ F, F = InsF H c h ∅ ∅ ε := ⟨_, rfl⟩
  have aF : ∀ x y, F.Adj x y ↔ H.Adj x y ∧ ∀ j b, s(x, y) ≠ s(c j, h (j, b)) := fun x y => by
    subst hF
    simp [InsF]
  have d1 : ∀ s, H.degree (h s) = F.degree (h s) + 1 := fun s => by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      ← card_insert_of_notMem (a := c s.1) (s := F.neighborFinset (h s))
        (by
          rw [mem_neighborFinset, aF]
          exact fun h' => h'.2 s.1 s.2 Sym2.eq_swap)]
    congr 1
    ext y
    rw [mem_insert, mem_neighborFinset, mem_neighborFinset, aF]
    constructor
    · intro h1
      by_cases h2 : y = c s.1
      · exact .inl h2
      · refine .inr ⟨h1, fun j b h3 => ?_⟩
        rcases Sym2.eq_iff.1 h3 with ⟨h4, -⟩ | ⟨h4, h5⟩
        · exact C.ne _ _ h4.symm
        · exact h2 (by rw [h5, C.hi h4])
    · rintro (rfl | h1)
      · exact (C.hc s.1 s.2).symm
      · exact h1.1
  have d2 : ∀ v, (∀ s, h s ≠ v) → H.degree v = F.degree v + #{j | c j = v} * 2 := fun v hv => by
    have h1 : H.neighborFinset v = F.neighborFinset v ∪
        (({j | c j = v} : Finset (Fin t)) ×ˢ (univ : Finset Bool)).image h := by
      ext y
      simp only [mem_union, mem_neighborFinset, aF, mem_image, mem_product, mem_filter, mem_univ,
        true_and, and_true, Prod.exists]
      constructor
      · intro h1
        by_cases h2 : ∃ j b, s(v, y) = s(c j, h (j, b))
        · obtain ⟨j, b, h2⟩ := h2
          rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, -⟩
          · exact .inr ⟨j, b, h3.symm, h4.symm⟩
          · exact absurd h3.symm (hv _)
        · exact .inl ⟨h1, fun j b h3 => h2 ⟨j, b, h3⟩⟩
      · rintro (h1 | ⟨j, b, rfl, rfl⟩)
        · exact h1.1
        · exact C.hc j b
    have h2 : Disjoint (F.neighborFinset v)
        ((({j | c j = v} : Finset (Fin t)) ×ˢ (univ : Finset Bool)).image h) := by
      rw [Finset.disjoint_left]
      intro y h2 h3
      rw [mem_neighborFinset, aF] at h2
      obtain ⟨⟨j, b⟩, h4, rfl⟩ := mem_image.1 h3
      have h5 := (mem_filter.1 (mem_product.1 h4).1).2
      exact h2.2 j b (by rw [← h5])
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, h1,
      card_union_of_disjoint h2, card_image_of_injective _ C.hi, card_product, card_univ,
      Fintype.card_bool]
  obtain ⟨L, l1, l2, l3, l4⟩ := lov lovasz F Q hu (fun x y h' => C.hQ _ _ ((aF x y).1 h').1)
    fun v hv hvu => by
      by_cases h1 : ∃ s, h s = v
      · obtain ⟨s, rfl⟩ := h1
        have h2 := even s
        rw [d1, Nat.even_add_one, Nat.not_even_iff_odd] at h2
        exact h2
      · have h2 : ∀ s, h s ≠ v := fun s hs => h1 ⟨s, hs⟩
        obtain ⟨k, hk⟩ := odd v hv hvu h2
        rw [d2 v h2] at hk
        exact ⟨k - #{j | c j = v}, by omega⟩
  have l5 : ∀ s, ∑ i, en (some (h s)) (L i) = 1 := fun s =>
    l3 _ (C.hQ _ _ (C.hc s.1 s.2).symm) (C.hhu s)
  refine ⟨L, hF ▸ l1, fun v hv => sum_eq_zero fun i _ => ?_, l4, fun v hv hvu _ => ?_, fun j => ?_,
    fun j => ?_⟩
  · by_contra h'
    exact hv (l2 i v (en_mem h'))
  · rw [l3 v hv hvu]; simp
  · rw [l5]; simp
  · rw [l5]; simp

end InsEstado

theorem insertion (lovasz : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      #{v : W | Even (H.degree v)} ≤ 1 → ∃ k ≤ Fintype.card W / 2, Splits H k)
    {V : Type} [Fintype V] (H : SimpleGraph V) (Q W : Finset V) {u : V} (hu : u ∈ Q) (huW : u ∉ W)
    (hWQ : W ⊆ Q) (hQ : ∀ x y, H.Adj x y → x ∈ Q) {t : ℕ} (h : Fin t × Bool → V)
    (hi : h.Injective) (hhu : ∀ s, h s ≠ u) (hhW : ∀ s, h s ∉ W) (c : Fin t → V)
    (hcW : ∀ j, c j ∈ W) (hc : ∀ j b, H.Adj (c j) (h (j, b))) (ρ : V → ℕ) (hρ : ρ.Injective)
    (first : ∀ j b x, H.Adj x (h (j, b)) → x ∈ W ∧ ρ (c j) ≤ ρ x)
    (odd : ∀ v ∈ Q, v ≠ u → (∀ s, h s ≠ v) → Odd (H.degree v))
    (even : ∀ s, Even (H.degree (h s))) :
    ∃ L : Fin (#Q / 2) → List V, Dec H L ∧ (∀ v ∉ Q, ∑ i, en (some v) (L i) = 0) ∧
      (∀ v ∈ Q, v ≠ u → (∀ s, h s ≠ v) → ∑ i, en (some v) (L i) = 1) ∧
      ∑ i, en (some u) (L i) ≤ 1 ∧
      ∃ ε : Fin t → Bool, ∀ j, ∑ i, en (some (h (j, ε j))) (L i) = 0 ∧
        ∑ i, en (some (h (j, !ε j))) (L i) = 2 := by
  have C : InsC H Q W u h c :=
    ⟨huW, hWQ, hQ, hi, hhu, hhW, hcW, hc, fun j b x h' => (first j b x h').1⟩
  have key : ∀ n, (∃ ε L, InsSt H Q u h c {j | n ≤ ρ (c j)} {j | n ≤ ρ (c j)} ε L) →
      ∃ ε L, InsSt H Q u h c univ univ ε L := fun n => by
    induction n with
    | zero => intro h1; simpa using h1
    | succ n ih => exact fun h1 => ih (C.down ρ hρ first n h1)
  obtain ⟨L₀, S₀⟩ := C.start lovasz hu odd even fun _ => false
  obtain ⟨ε, L, S⟩ := key (univ.sup (fun j => ρ (c j)) + 1) ⟨fun _ => false, L₀, by
    have h1 : ({j | univ.sup (fun j => ρ (c j)) + 1 ≤ ρ (c j)} : Finset (Fin t)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro j _
      have := le_sup (f := fun j => ρ (c j)) (mem_univ j)
      omega
    rw [h1]
    exact S₀⟩
  have h1 : InsF H c h univ univ ε = H := by
    ext x y
    simp [InsF]
  refine ⟨L, h1 ▸ S.dec, S.out, fun v hv hvu hvh => ?_, S.pu, ε, fun j => ⟨?_, ?_⟩⟩
  · rw [S.ord v hv hvu hvh]; simp
  · rw [S.lo]; simp
  · rw [S.hi]; simp

theorem pa_two {ι : Type*} [Fintype ι] {g : ι → ℕ} (h : ∑ i, g i ≤ 1) {i j : ι} (hi : g i ≠ 0)
    (hj : g j ≠ 0) : i = j := by
  by_contra hij
  have h1 := sum_le_sum_of_subset (f := g) (subset_univ ({i, j} : Finset ι))
  rw [sum_pair hij] at h1
  omega

theorem pa_pick {α β : Type*} [Fintype α] [Fintype β] (r : α → β → Prop)
    (h : ∀ a, Fintype.card α ≤ #{b | r a b}) : ∃ f : α → β, f.Injective ∧ ∀ a, r a (f a) := by
  obtain ⟨f, hf, h1⟩ := (all_card_le_biUnion_card_iff_exists_injective
    fun a => ({b | r a b} : Finset β)).1 fun s => by
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · exact ((card_le_univ s).trans (h a)).trans
        (card_le_card (subset_biUnion_of_mem (fun a => ({b | r a b} : Finset β)) ha))
  exact ⟨f, hf, fun a => by simpa using h1 a⟩

theorem pa_head {X : Type*} (l : List X) : en l.head? l ≠ 0 := by simp [en]

theorem pa_last {X : Type*} (l : List X) : en l.getLast? l ≠ 0 := by simp [en]

theorem pa_en {X : Type*} (x : X) (l : List X) :
    en (some x) l = hit l.head? x + hit l.getLast? x := by simp [en, hit]

theorem pa_split {X : Type*} {l : List X} {y : X} (hl : l.Nodup) (h : y ∈ l)
    (h' : l.getLast? ≠ some y) :
    ∃ (y' : X) (A B : List X), (A ++ B).Nodup ∧ (∀ x ∈ A ++ B, x ∈ l) ∧ y' ∈ l ∧ y' ≠ y ∧
      A.head? = l.head? ∧ B.getLast? = l.getLast? ∧
      ∀ e, ed e A + ed e B + lk y e (some y') = ed e l := by
  obtain ⟨P, Q, rfl⟩ := List.append_of_mem h
  rcases Q with _ | ⟨y', Q⟩
  · simp at h'
  · have h1 : P ++ y :: y' :: Q = (P ++ [y]) ++ y' :: Q := by simp
    refine ⟨y', P ++ [y], y' :: Q, h1 ▸ hl, fun x hx => h1 ▸ hx, by simp, ?_, ?_, ?_, fun e => ?_⟩
    · rintro rfl
      simp [List.nodup_append] at hl
    · rcases P with _ | ⟨a, P⟩ <;> simp
    · rw [h1, List.getLast?_append]; simp [List.getLast?_cons]
    · have h2 : ed e ([] : List X) = 0 := rfl
      have h3 : lk y e none = 0 := by simp [lk]
      rw [ed_append, ed_append, h2, List.head?_nil, h3, List.head?_cons]; ring

theorem pa_tail {X S Lo : Type*} [Fintype S] [Fintype Lo] {f : Lo → S} (hf : f.Injective)
    (b : S → X) (c : Lo → X) (hc : ∀ i, c i ≠ b (f i)) :
    ∃ T : S → List X, (∀ j, (T j).head? = some (b j)) ∧ (∀ j, (T j).Nodup) ∧
      (∀ j, ∃ y, ∀ x ∈ T j, x = b j ∨ x = y ∧ ∃ i, f i = j ∧ c i = x) ∧
      ∀ e, ∑ j, ed e (T j) = ∑ i, lk (b (f i)) e (some (c i)) := by
  obtain ⟨g, h1, h2⟩ : ∃ g : S → List X, (∀ i, g (f i) = [c i]) ∧
      ∀ j, (¬ ∃ i, f i = j) → g j = [] :=
    ⟨Function.extend f (fun i => [c i]) fun _ => [], fun i => hf.extend_apply _ _ i,
      fun j hj => Function.extend_apply' _ _ j hj⟩
  refine ⟨fun j => b j :: g j, fun j => rfl, fun j => ?_, fun j => ?_, fun e => ?_⟩
  · by_cases h : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := h
      simp [h1, (hc i).symm]
    · simp [h2 j h]
  · by_cases h : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := h
      refine ⟨c i, fun x hx => ?_⟩
      simp only [h1, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · exact .inl hx
      · exact .inr ⟨hx, i, rfl, hx.symm⟩
    · exact ⟨b j, fun x hx => .inl (by simpa [h2 j h] using hx)⟩
  · refine (Fintype.sum_of_injective f hf _ _ (fun j hj => ?_) fun i => ?_).symm
    · simp [h2 j hj, ed, lk]
    · simp [h1, ed, lk]

theorem pa_short {R V : Type} [Fintype R] [Fintype V] {M : R → List V} {D : ℕ}
    (nd : ∀ i, (M i).Nodup) (ne : ∀ i, M i ≠ []) (one : ∀ x, ∑ i, en (some x) (M i) ≤ 1)
    (hc : ∀ x, 2 * #{i | x ∈ M i} ≤ D + 2) (hm : 6 * (D + 1) ≤ Fintype.card R) :
    ∃ (κ : Type) (_ : Fintype κ) (A B : κ → List V) (z y : κ → Option V),
      (∀ k, (A k ++ B k).Nodup) ∧ (∀ k, ∀ x ∈ A k ++ B k, ∃ i, x ∈ M i) ∧ (∀ k, z k ≠ none) ∧
      (∀ k, y k ≠ none) ∧ (∀ k, en (z k) (A k) ≠ 0) ∧ (∀ k, en (y k) (B k) ≠ 0) ∧
      (∀ x, ∑ k, (hit (z k) x + hit (y k) x) = ∑ i, en (some x) (M i)) ∧
      ∀ e, ∑ k, (ed e (A k) + ed e (B k)) = ∑ i, ed e (M i) := by
  have h1 : ∀ i, ∃ b, (M i).getLast? = some b := fun i =>
    ⟨(M i).getLast (ne i), List.getLast?_eq_some_getLast (ne i)⟩
  choose b hb using h1
  have hbi : b.Injective := fun i j hij => pa_two (one (b i))
    (by rw [← hb i]; exact pa_last _) (by rw [hij, ← hb j]; exact pa_last _)
  have hbm : ∀ i, b i ∈ M i := fun i => List.mem_of_getLast? (hb i)
  obtain ⟨lo, hlo⟩ : ∃ lo : R → Prop, ∀ i, lo i ↔
      Fintype.card R ≤ 2 * #{j | j ≠ i ∧ b j ∈ M i} := ⟨_, fun _ => Iff.rfl⟩
  have hq : #{i | lo i} ≤ D := by
    have h1 : ∀ j, 2 * #{i | j ≠ i ∧ b j ∈ M i} ≤ D := fun j => by
      have h2 := hc (b j)
      have h3 : ({i | j ≠ i ∧ b j ∈ M i} : Finset R) = ({i | b j ∈ M i} : Finset R).erase j := by
        ext i; simp [eq_comm]
      have h4 : j ∈ ({i | b j ∈ M i} : Finset R) := by simpa using hbm j
      have := card_pos.2 ⟨j, h4⟩
      rw [h3, card_erase_of_mem h4]
      omega
    have h2 : ∑ i, #{j | j ≠ i ∧ b j ∈ M i} = ∑ j, #{i | j ≠ i ∧ b j ∈ M i} := by
      simp only [card_filter]; exact sum_comm
    have h3 : #{i | lo i} * Fintype.card R ≤ ∑ i, 2 * #{j | j ≠ i ∧ b j ∈ M i} := by
      rw [← smul_eq_mul, ← sum_const]
      exact (sum_le_sum fun i hi => (hlo i).1 (mem_filter.1 hi).2).trans
        (sum_le_sum_of_subset (subset_univ _))
    rw [← mul_sum, h2, mul_sum] at h3
    have h4 := h3.trans (sum_le_sum fun j _ => h1 j)
    rw [sum_const, card_univ, smul_eq_mul, mul_comm] at h4
    exact Nat.le_of_mul_le_mul_left h4 (by omega)
  have cl : Fintype.card {i // lo i} = #{i | lo i} := Fintype.card_subtype lo
  have cs : Fintype.card {i // lo i} + Fintype.card {i // ¬ lo i} = Fintype.card R := by
    rw [Fintype.card_subtype_compl]; have := Fintype.card_subtype_le lo; omega
  have k0 : ∀ i : {i // lo i}, Fintype.card {i // lo i} ≤
      #{j : {i // ¬ lo i} | b j.1 ∈ M i.1} := fun i => by
    have h1 : ({j | j ≠ i.1 ∧ b j ∈ M i.1} : Finset R) ⊆
        ({j | b j.1 ∈ M i.1} : Finset {i // ¬ lo i}).map (.subtype _) ∪
          ({j | lo j} : Finset R) := by
      intro j hj
      by_cases h : lo j
      · exact mem_union_right _ (by simpa using h)
      · refine mem_union_left _ (mem_map.2 ⟨⟨j, h⟩, ?_, rfl⟩)
        simpa using (mem_filter.1 hj).2.2
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [card_map] at h2
    have h3 := (hlo i.1).1 i.2
    omega
  obtain ⟨f, hf, hfb⟩ := pa_pick (fun (i : {i // lo i}) (j : {i // ¬ lo i}) => b j.1 ∈ M i.1)
    fun i => by convert k0 i
  have h2 := fun i : {i // lo i} => pa_split (nd i.1) (hfb i) (by
    rw [hb i.1]
    exact fun h => (f i).2 (hbi (Option.some.inj h) ▸ i.2))
  choose c P Q p1 p2 p3 p4 p5 p6 p7 using h2
  obtain ⟨T, t1, t2, t3, t4⟩ := pa_tail hf (fun j => b j.1) c p4
  have k1 : ∀ i : {i // ¬ lo i}, #{j : {i // ¬ lo i} | ∃ x ∈ M i.1, x ∈ T j} ≤
      (Fintype.card R - 1) / 2 + 1 + Fintype.card {i // lo i} := fun i => by
    have h1 : ({j : {i // ¬ lo i} | ∃ x ∈ M i.1, x ∈ T j} : Finset {i // ¬ lo i}) ⊆
        ({j | b j.1 ∈ M i.1} : Finset {i // ¬ lo i}) ∪ univ.image f := by
      intro j hj
      obtain ⟨x, hx, hx'⟩ := (mem_filter.1 hj).2
      obtain ⟨y, hy⟩ := t3 j
      rcases hy x hx' with rfl | ⟨-, k, hk, -⟩
      · exact mem_union_left _ (by simpa using hx)
      · exact mem_union_right _ (mem_image.2 ⟨k, mem_univ _, hk⟩)
    have h2 : #({j | b j.1 ∈ M i.1} : Finset {i // ¬ lo i}) ≤
        #{j | j ≠ i.1 ∧ b j ∈ M i.1} + 1 := by
      rw [← card_map (.subtype _)]
      refine (card_le_card ?_).trans (card_insert_le i.1 _)
      intro j hj
      obtain ⟨j, hj', rfl⟩ := mem_map.1 hj
      by_cases h : j.1 = i.1
      · exact mem_insert.2 (.inl h)
      · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, h, (mem_filter.1 hj').2⟩)
    have h3 := (card_le_card h1).trans (card_union_le _ _)
    have h4 := card_image_le (s := univ) (f := f)
    have h5 := (hlo i.1).not.1 i.2
    rw [card_univ] at h4
    omega
  have k2 : ∀ j : {i // ¬ lo i}, #{i : {i // ¬ lo i} | ∃ x ∈ M i.1, x ∈ T j} ≤ D + 2 := fun j => by
    obtain ⟨y, hy⟩ := t3 j
    have h0 : ∀ x, 2 * #{i : {i // ¬ lo i} | x ∈ M i.1} ≤ D + 2 := fun x => by
      refine le_trans (Nat.mul_le_mul_left 2 ?_) (hc x)
      rw [← card_map (.subtype _)]
      refine card_le_card fun i hi => ?_
      obtain ⟨i, hi', rfl⟩ := mem_map.1 hi
      simpa using hi'
    have h1 : ({i : {i // ¬ lo i} | ∃ x ∈ M i.1, x ∈ T j} : Finset {i // ¬ lo i}) ⊆
        ({i | b j.1 ∈ M i.1} : Finset {i // ¬ lo i}) ∪ ({i | y ∈ M i.1} : Finset {i // ¬ lo i}) := by
      intro i hi
      obtain ⟨x, hx, hx'⟩ := (mem_filter.1 hi).2
      rcases hy x hx' with rfl | ⟨rfl, -⟩
      · exact mem_union_left _ (by simpa using hx)
      · exact mem_union_right _ (by simpa using hx)
    have h3 := (card_le_card h1).trans (card_union_le _ _)
    have h4 := h0 (b j.1)
    have h5 := h0 y
    omega
  obtain ⟨σ, hσ, hT⟩ := avoid (fun (i j : {i // ¬ lo i}) => ∃ x ∈ M i.1, x ∈ T j)
    (r := (Fintype.card R - 1) / 2 + 1 + Fintype.card {i // lo i}) (q := D + 2)
    (fun i => by convert k1 i) (fun j => by convert k2 j) (by omega) le_rfl
  have hσ' : σ.Bijective := Finite.injective_iff_bijective.1 hσ
  refine ⟨{i // lo i} ⊕ {i // ¬ lo i}, inferInstance, Sum.elim P fun i => M i.1,
    Sum.elim Q fun i => T (σ i), Sum.elim (fun i => (M i.1).head?) fun i => (M i.1).head?,
    Sum.elim (fun i => some (b i.1)) fun i => some (b (σ i).1), ?_, ?_, ?_, ?_, ?_, ?_,
    fun x => ?_, fun e => ?_⟩
  · rintro (i | i)
    · exact p1 i
    · exact List.nodup_append.2 ⟨nd _, t2 _, fun x hx y hy h => hT i ⟨x, hx, h ▸ hy⟩⟩
  · rintro (i | i) x hx
    · exact ⟨i.1, p2 i x hx⟩
    · rcases List.mem_append.1 hx with h | h
      · exact ⟨i.1, h⟩
      · obtain ⟨y, hy⟩ := t3 (σ i)
        rcases hy x h with rfl | ⟨-, k, -, rfl⟩
        · exact ⟨_, hbm _⟩
        · exact ⟨k.1, p3 k⟩
  · rintro (i | i) <;> simp [ne]
  · rintro (i | i) <;> simp
  · rintro (i | i)
    · simp only [Sum.elim_inl]; rw [← p5]; exact pa_head _
    · exact pa_head _
  · rintro (i | i)
    · simp only [Sum.elim_inl]; rw [← hb, ← p6]; exact pa_last _
    · simp only [Sum.elim_inr]; rw [← t1]; exact pa_head _
  · have h1 := Fintype.sum_subtype_add_sum_subtype lo fun i => en (some x) (M i)
    rw [← h1, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, pa_en, hb, sum_add_distrib]
    rw [hσ'.sum_comp fun j : {i // ¬ lo i} => hit (some (b j.1)) x]
  · have h1 := Fintype.sum_subtype_add_sum_subtype lo fun i => ed e (M i)
    rw [← h1, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← p7, sum_add_distrib]
    rw [hσ'.sum_comp fun j : {i // ¬ lo i} => ed e (T j), t4]
    ring

theorem pa_thru {X : Type*} {u : X} {l : List X} (hl : l.Nodup) (h : u ∈ l)
    (h1 : en (some u) l ≤ 1) :
    ∃ (A B : List X) (z y : Option X), (A ++ B).Nodup ∧ u ∉ A ++ B ∧ z ≠ none ∧ en z A ≠ 0 ∧
      en y B ≠ 0 ∧ (y = none → en (some u) l ≠ 0) ∧
      (∀ x, x ≠ u → hit z x + hit y x = en (some x) l) ∧
      ∀ a b, a ≠ u → b ≠ u → ed s(a, b) A + ed s(a, b) B = ed s(a, b) l := by
  obtain ⟨A, B, c1, c2, -, c3, -, c4, -⟩ := cut u hl
  obtain rfl := c4 h
  have hB : (B ≠ [] ∧ (A ++ u :: B).getLast? = B.getLast?) ∨
      (B = [] ∧ (A ++ u :: B).getLast? = some u) := by
    rcases B.eq_nil_or_concat with h | ⟨B, b, rfl⟩
    · subst h; simp
    · left; simp [List.getLast?_cons]
  rcases A with _ | ⟨a, A⟩
  · rcases hB with ⟨h2, h3⟩ | ⟨rfl, -⟩
    · refine ⟨B, [], B.getLast?, none, by simpa using c1, by simpa using c2, by simpa using h2,
        pa_last _, by simp [en], fun _ => by simp [en], fun x hx => ?_, fun a b ha hb => ?_⟩
      · rw [pa_en, h3]; simp [hx.symm]
      · rw [← c3 a b ha hb, add_comm]
    · simp [en] at h1
  · refine ⟨a :: A, B, some a, B.getLast?, c1, c2, by simp, by simp [en], pa_last _, fun h2 => ?_,
      fun x hx => ?_, c3⟩
    · rcases hB with ⟨h3, -⟩ | ⟨-, h3⟩
      · simp [h3] at h2
      · unfold en; rw [h3]; simp
    · rw [pa_en]
      rcases hB with ⟨-, h3⟩ | ⟨rfl, h3⟩
      · rw [h3]; simp
      · rw [h3]; simp [hx.symm]

theorem pa_main {ι V : Type} [Fintype ι] [Fintype V] {G H : SimpleGraph V} {u : V}
    {L : ι → List V} {D : ℕ} (hu : ∀ v, v ≠ u → G.Adj u v)
    (hH : ∀ a b, a ≠ u → b ≠ u → (H.Adj a b ↔ G.Adj a b)) (hL : Dec H L)
    (h1 : ∀ v, v ≠ u → ∑ i, en (some v) (L i) = 1) (h2 : ∑ i, en (some u) (L i) ≤ 1)
    (hd : ∀ v, v ≠ u → H.degree v ≤ D + 1)
    (hm : 6 * (D + 1) ≤ Fintype.card {i // ¬ u ∈ L i}) : p G ≤ Fintype.card V / 2 := by
  have hsum : ∀ g : ι → ℕ, ∑ i, g i =
      ∑ i : {i // u ∈ L i}, g i.1 + ∑ i : {i // ¬ u ∈ L i}, g i.1 := fun g =>
    (Fintype.sum_subtype_add_sum_subtype (fun i => u ∈ L i) g).symm
  obtain ⟨κ, _, A, B, z, y, s1, s2, s3, s4, s5, s6, s7, s8⟩ :=
    pa_short (M := fun i : {i // ¬ u ∈ L i} => L i.1) (D := D)
    (fun i => (hL.1 i.1).1) (fun i => (hL.1 i.1).2) (fun x => by
      have h3 := hsum fun i => en (some x) (L i)
      by_cases hx : x = u
      · subst hx; omega
      · have := h1 x hx; omega) (fun x => by
      by_cases hx : x = u
      · subst hx
        rw [filter_false_of_mem fun i _ => i.2]; simp
      · have h3 := thru hL x
        have h4 := hd x hx
        have h5 : #{i : {i // ¬ u ∈ L i} | x ∈ L i.1} ≤ #{i | x ∈ L i} := by
          rw [← card_map (.subtype _)]
          refine card_le_card fun i hi => ?_
          obtain ⟨i, hi', rfl⟩ := mem_map.1 hi
          simpa using hi'
        rw [h1 x hx] at h3
        omega) hm
  have h3 := fun i : {i // u ∈ L i} => pa_thru (hL.1 i.1).1 i.2
    ((single_le_sum (f := fun i => en (some u) (L i)) (fun _ _ => Nat.zero_le _)
      (mem_univ i.1)).trans h2)
  choose A' B' z' y' q1 q2 q3 q4 q5 q6 q7 q8 using h3
  have hs : ∀ x, x ≠ u → ∑ k, (hit (Sum.elim z' z k) x + hit (Sum.elim y' y k) x) = 1 :=
    fun x hx => by
      rw [← h1 x hx, hsum, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [s7, sum_congr rfl fun i _ => q7 i x hx]
  have hA : ∀ k, u ∉ Sum.elim A' A k ++ Sum.elim B' B k := by
    rintro (k | k)
    · exact q2 k
    · intro h; obtain ⟨i, hi⟩ := s2 k u h; exact i.2 hi
  have hz : ∀ k, en (Sum.elim z' z k) (Sum.elim A' A k) ≠ 0 := by rintro (k | k); exacts [q4 k, s5 k]
  have hy : ∀ k, en (Sum.elim y' y k) (Sum.elim B' B k) ≠ 0 := by rintro (k | k); exacts [q5 k, s6 k]
  refine glue0 hu (κ := {i // u ∈ L i} ⊕ κ) (A := Sum.elim A' A) (B := Sum.elim B' B)
    (z := Sum.elim z' z) (y := Sum.elim y' y)
    ⟨?_, hA, ?_, hz, hy, fun x => ?_, fun a b ha hb => ?_⟩ (fun x hx => by rw [hs x hx]; simp) ?_
  · rintro (k | k); exacts [q1 k, s1 k]
  · rintro (k | k); exacts [q3 k, s3 k]
  · by_cases hx : x = u
    · subst hx
      rw [sum_eq_zero fun k _ => ?_]
      · simp
      · exact Nat.add_eq_zero_iff.2
          ⟨hit_zero.2 fun h => hA k (List.mem_append_left _ (en_mem (h ▸ hz k))),
            hit_zero.2 fun h => hA k (List.mem_append_right _ (en_mem (h ▸ hy k)))⟩
    · exact (hs x hx).le
  · simp only [← hH a b ha hb]
    rw [← hL.2, hsum, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [s8, sum_congr rfl fun i _ => q8 i a b ha hb]
  · refine card_le_one.2 ?_
    rintro (i | i) hi (j | j) hj
    · have h4 := pa_two h2 (q6 i (mem_filter.1 hi).2) (q6 j (mem_filter.1 hj).2)
      rw [Subtype.ext h4]
    · exact (s4 j (mem_filter.1 hj).2).elim
    · exact (s4 i (mem_filter.1 hi).2).elim
    · exact (s4 i (mem_filter.1 hi).2).elim

theorem propA (lovasz : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      #{v : W | Even (H.degree v)} ≤ 1 → ∃ k ≤ Fintype.card W / 2, Splits H k)
    {V : Type} [Fintype V] {G J : SimpleGraph V} {u : V} (hu : ∀ v, v ≠ u → G.Adj u v)
    (hJ : ∀ x y, J.Adj x y ↔ x ≠ u ∧ y ≠ u ∧ G.Adj x y) {D : ℕ} (hD : ∀ v, J.degree v ≤ D)
    (hO : 12 * (D + 1) ≤ #{v | Odd (J.degree v)}) : p G ≤ Fintype.card V / 2 := by
  obtain ⟨H, a1, a2⟩ : ∃ H : SimpleGraph V, (∀ v, H.Adj u v ↔ v ≠ u ∧ Even (J.degree v)) ∧
      ∀ a b, a ≠ u → b ≠ u → (H.Adj a b ↔ J.Adj a b) := by
    refine ⟨SimpleGraph.fromRel fun x y => J.Adj x y ∨ x = u ∧ Even (J.degree y),
      fun v => ?_, fun a b ha hb => ?_⟩
    · rw [SimpleGraph.fromRel_adj]
      have h1 : ¬ J.Adj u v := fun h => ((hJ _ _).1 h).1 rfl
      have h2 : ¬ J.Adj v u := fun h => ((hJ _ _).1 h).2.1 rfl
      constructor
      · rintro ⟨h3, (h | h) | (h | h)⟩
        exacts [(h1 h).elim, ⟨h3.symm, h.2⟩, (h2 h).elim, (h3 h.1.symm).elim]
      · exact fun h => ⟨h.1.symm, .inl (.inr ⟨rfl, h.2⟩)⟩
    · rw [SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨-, (h | h) | (h | h)⟩
        exacts [h, (ha h.1).elim, h.symm, (hb h.1).elim]
      · exact fun h => ⟨h.ne, .inl (.inl h)⟩
  have h1 : ∀ v, v ≠ u → H.degree v = J.degree v + if Even (J.degree v) then 1 else 0 :=
    fun v hv => by
      have h2 : u ∉ J.neighborFinset v := fun h =>
        ((hJ _ _).1 ((J.mem_neighborFinset v u).1 h)).2.1 rfl
      rw [← card_neighborFinset_eq_degree H, ← card_neighborFinset_eq_degree J]
      split_ifs with h
      · rw [← card_insert_of_notMem h2]
        congr 1; ext x
        rw [mem_insert, mem_neighborFinset, mem_neighborFinset]
        by_cases hx : x = u
        · subst hx; rw [H.adj_comm, a1]
          rw [card_neighborFinset_eq_degree] at h
          simp [hv, h]
        · rw [a2 v x hv hx]; simp [hx]
      · rw [add_zero]
        congr 1; ext x
        rw [mem_neighborFinset, mem_neighborFinset]
        by_cases hx : x = u
        · subst hx; rw [H.adj_comm, a1]
          rw [card_neighborFinset_eq_degree] at h
          rw [mem_neighborFinset] at h2
          simp [h, h2]
        · rw [a2 v x hv hx]
  obtain ⟨L, hL, -, h2, h3⟩ := lov lovasz H univ (mem_univ u) (fun x _ _ => mem_univ x)
    fun v _ hv => by
      rw [h1 v hv]
      split_ifs with h
      · exact h.add_one
      · exact Nat.not_even_iff_odd.1 h
  refine pa_main hu (fun a b ha hb => ?_) hL (fun v hv => h2 v (mem_univ v) hv) h3 (D := D)
    (fun v hv => ?_) ?_
  · rw [a2 a b ha hb, hJ]; simp [ha, hb]
  · rw [h1 v hv]; have := hD v; split_ifs <;> omega
  · have h4 := thru hL u
    have h5 := ends_sum hL
    rw [← add_sum_erase _ _ (mem_univ u), sum_congr rfl fun v hv => h2 v (mem_univ v)
      (mem_erase.1 hv).1, ← card_eq_sum_ones, card_erase_of_mem (mem_univ u)] at h5
    have h6 : #(H.neighborFinset u) + #{v | Odd (J.degree v)} ≤ #((univ : Finset V).erase u) := by
      rw [← card_union_of_disjoint]
      · refine card_le_card fun v hv => mem_erase.2 ⟨?_, mem_univ v⟩
        rcases mem_union.1 hv with h | h
        · exact ((a1 v).1 ((mem_neighborFinset _ _ _).1 h)).1
        · rintro rfl
          have h7 : J.degree v = 0 := by
            rw [← card_neighborFinset_eq_degree, card_eq_zero]
            ext x
            simp [hJ]
          have h8 := (mem_filter.1 h).2
          rw [h7] at h8
          simp at h8
      · rw [Finset.disjoint_left]
        intro v h h'
        exact Nat.not_even_iff_odd.2 (mem_filter.1 h').2
          ((a1 v).1 ((mem_neighborFinset _ _ _).1 h)).2
    rw [card_neighborFinset_eq_degree, card_erase_of_mem (mem_univ u)] at h6
    have h7 := Fintype.card_subtype_compl fun i => u ∈ L i
    have h8 := Fintype.card_subtype fun i => u ∈ L i
    have h9 := card_le_univ ({i | u ∈ L i} : Finset (Fin (#(univ : Finset V) / 2)))
    omega

section Corte
variable {X : Type*}

noncomputable def pb_F (g b : X → Prop) : List X → ℕ
  | [] => 0
  | x :: l => if b x then 0 else if g x then pb_F g b l + 1 else pb_F g b l

theorem pb_next {g b : X → Prop} {P : List X}
    (he : ∀ x y, ed s(x, y) P ≠ 0 → g x ∨ b x ∨ g y ∨ b y) (h : pb_F g b P ≠ 0) :
    ∃ mid z P', P = mid ++ z :: P' ∧ g z ∧ (mid = [] ∨ ∃ y, mid = [y] ∧ ¬ g y ∧ ¬ b y) ∧
      pb_F g b P = pb_F g b P' + 1 := by
  rcases P with _ | ⟨x, P⟩
  · simp [pb_F] at h
  by_cases hb : b x
  · simp [pb_F, hb] at h
  by_cases hg : g x
  · exact ⟨[], x, P, rfl, hg, .inl rfl, by simp [pb_F, hb, hg]⟩
  rcases P with _ | ⟨y, P⟩
  · simp [pb_F, hb, hg] at h
  have h1 := he x y (by simp [ed, lk])
  by_cases hb' : b y
  · simp [pb_F, hb, hg, hb'] at h
  have hg' : g y := by tauto
  exact ⟨[x], y, P, rfl, hg', .inr ⟨x, rfl, hg, hb⟩, by simp [pb_F, hb, hg, hb', hg']⟩

theorem pb_cut {g b : X → Prop} {r : X → X → Prop} (hgb : ∀ x, g x → ¬ b x)
    (hr : ∀ x y z, r x y → r y z → z = x) (P : List X) :
    P.Nodup → (∀ x y, ed s(x, y) P ≠ 0 → g x ∨ b x ∨ g y ∨ b y) →
      (∀ P₁ z mid z' P₂, P = P₁ ++ z :: (mid ++ z' :: P₂) → g z → g z' →
        (mid = [] ∨ ∃ y, mid = [y] ∧ ¬ g y ∧ ¬ b y) → r z z') →
      P.countP (fun x => decide (g x)) ≤ 2 * P.countP (fun x => decide (b x)) + pb_F g b P ∧
        pb_F g b P ≤ 2 := by
  induction P with
  | nil => intros; simp [pb_F]
  | cons x P ih =>
    intro hn he hd
    have he' : ∀ x y, ed s(x, y) P ≠ 0 → g x ∨ b x ∨ g y ∨ b y :=
      fun y z h => he y z (by rw [ed]; omega)
    obtain ⟨h1, h2⟩ := ih hn.of_cons he' fun P₁ z mid z' P₂ h =>
      hd (x :: P₁) z mid z' P₂ (by rw [h]; rfl)
    rw [List.countP_cons, List.countP_cons, pb_F]
    by_cases hb : b x
    · have hg : ¬ g x := fun h => hgb x h hb
      simp [hb, hg]; omega
    by_cases hg : g x
    · have h3 : pb_F g b P ≤ 1 := by
        by_contra h3
        obtain ⟨m1, z1, P1, hP, hz1, hm1, hF⟩ := pb_next he' (by omega)
        obtain ⟨m2, z2, P2, hP2, hz2, hm2, -⟩ := pb_next (g := g) (b := b) (P := P1)
          (fun y z h => he' y z (by rw [hP, ed_append]; omega)) (by omega)
        have h4 := hd [] x m1 z1 P1 (by rw [hP]; rfl) hg hz1 hm1
        have h5 := hd (x :: m1) z1 m2 z2 P2 (by rw [hP, hP2]; simp) hz1 hz2 hm2
        have h6 := hr _ _ _ h4 h5
        exact (List.nodup_cons.1 hn).1 (by rw [hP, hP2, ← h6]; simp)
      simp [hb, hg]; omega
    · simp [hb, hg]; omega

theorem pb_count [Fintype X] (g : X → Prop) {P : List X} (h : P.Nodup) :
    P.countP (fun x => decide (g x)) = #{x | x ∈ P ∧ g x} := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (h.filter _)]
  congr 1; ext x; simp

theorem pb_swap_ed (e : Sym2 X) (x z z' x' : X) (mid P₁ P₂ : List X) :
    ed e (P₁ ++ [z]) + ed e (z' :: P₂) + ed e (x :: z :: (mid ++ [z', x'])) =
      ed e (P₁ ++ z :: (mid ++ z' :: P₂)) + ed e [x, z] + ed e [z', x'] := by
  have h : (mid ++ [z', x']).head? = (mid ++ z' :: P₂).head? := by simp [List.head?_append]
  simp only [ed_append, ed, List.head?_cons, List.head?_nil, h]
  ring

theorem pb_swap_en (v : X) (x z z' x' : X) (mid P₁ P₂ : List X) :
    en (some v) (P₁ ++ [z]) + en (some v) (z' :: P₂) +
        en (some v) (x :: z :: (mid ++ [z', x'])) =
      en (some v) (P₁ ++ z :: (mid ++ z' :: P₂)) + en (some v) [x, z] + en (some v) [z', x'] := by
  have h1 : (P₁ ++ z :: (mid ++ z' :: P₂)).getLast? = (z' :: P₂).getLast? := by
    rw [show P₁ ++ z :: (mid ++ z' :: P₂) = (P₁ ++ z :: mid) ++ z' :: P₂ by simp,
      List.getLast?_append]
    simp [List.getLast?_cons]
  have h2 : (P₁ ++ z :: (mid ++ z' :: P₂)).head? = (P₁ ++ [z]).head? := by
    simp [List.head?_append]
  have h3 : (P₁ ++ [z]).getLast? = some z := by simp
  have h4 : (x :: z :: (mid ++ [z', x'])).getLast? = some x' := by
    rw [show x :: z :: (mid ++ [z', x']) = (x :: z :: (mid ++ [z'])) ++ [x'] by simp]
    exact List.getLast?_concat
  have h5 : [x, z].getLast? = some z := by simp
  have h6 : [z', x'].getLast? = some x' := by simp
  have h7 : ∀ l : List X, en (some v) l = hit l.head? v + hit l.getLast? v := fun l => by
    simp [en, hit]
  rw [h7, h7, h7, h7, h7, h7, h1, h2, h3, h4, h5, h6]
  simp only [List.head?_cons]
  ring

theorem pb_piece (u : X) {l : List X} (hl : l.Nodup) (h0 : l ≠ []) (h1 : en (some u) l ≤ 1) :
    ∃ A B : List X, (A ++ B).Nodup ∧ u ∉ A ++ B ∧ A ≠ [] ∧
      (u ∉ l → A = l ∧ B = []) ∧ (u ∈ l → B = [] → en (some u) l ≠ 0) ∧
      (∀ x, x ≠ u → en (some x) A + en (some x) B = en (some x) l + ed s(u, x) l) ∧
      ∀ x y, x ≠ u → y ≠ u → ed s(x, y) A + ed s(x, y) B = ed s(x, y) l := by
  obtain ⟨A, B, h2, h3, h4, h5, -, h6, h7⟩ := cut u hl
  by_cases hu : u ∈ l
  · have h8 := h6 hu
    by_cases hA : A = []
    · subst hA
      have hB : B ≠ [] := by rintro rfl; rw [h8] at h1; simp [en] at h1
      refine ⟨B, [], by simpa using h2, by simpa using h3, hB, fun h => absurd hu h,
        fun _ _ => by rw [h8]; simp [en], fun x hx => by rw [← h4 x hx]; ring,
        fun x y hx hy => by rw [← h5 x y hx hy]; ring⟩
    · exact ⟨A, B, h2, h3, hA, fun h => absurd hu h,
        fun _ hB => by subst hB; rw [h8]; simp [en], h4, h5⟩
  · obtain ⟨hA, hB⟩ := h7 hu
    rw [hA, hB] at h2 h3 h4 h5
    exact ⟨l, [], h2, h3, h0, fun _ => ⟨rfl, rfl⟩, fun h => absurd h hu, h4, h5⟩

theorem pb_none {z : Option X} (h : en z [] ≠ 0) : z = none := by
  rcases z with _ | x
  · rfl
  · exact absurd (en_nil x) h

theorem pb_upd {ι Y : Type*} [Fintype ι] [DecidableEq ι] (F : Y → ℕ) (T : ι → Y) (a : ι) (c : Y) :
    ∑ j, F (Function.update T a c j) + F (T a) = ∑ j, F (T j) + F c := by
  rw [← add_sum_erase _ (fun j => F (Function.update T a c j)) (mem_univ a),
    ← add_sum_erase _ (fun j => F (T j)) (mem_univ a)]
  have : ∑ j ∈ univ.erase a, F (Function.update T a c j) = ∑ j ∈ univ.erase a, F (T j) :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this]
  simp only [Function.update_self]
  ring

end Corte

section Estado

theorem pb_state {V ι : Type*} [Fintype ι] {t : ℕ} {h : Fin t × Bool → V} (hi : h.Injective)
    {u : V} (hhu : ∀ s, h s ≠ u) (A0 B0 : ι → List V) (S : Finset ι)
    (h0 : ∀ i ∈ S, (A0 i).Nodup ∧ u ∉ A0 i ∧ B0 i = [])
    (hc : ∀ i ∈ S, ∀ U : Finset (Fin t), #U + 2 ≤ 2 * #S → ∃ s s' mid P₁ P₂,
      s.1 ∉ U ∧ s'.1 ∉ U ∧ s.1 ≠ s'.1 ∧ A0 i = P₁ ++ h s :: (mid ++ h s' :: P₂) ∧
        (mid = [] ∨ ∃ y, mid = [y] ∧ ∀ s, h s ≠ y)) (S' : Finset ι) :
    S' ⊆ S → ∃ (A B : ι → List V) (T : Fin t → List V) (U : Finset (Fin t)),
      #U ≤ 2 * #S' ∧ (∀ i ∉ S', A i = A0 i ∧ B i = B0 i) ∧
      (∀ i ∈ S', (A i ++ B i).Nodup ∧ u ∉ A i ++ B i ∧ A i ≠ [] ∧ B i ≠ []) ∧
      (∀ j ∉ U, T j = [h (j, false), h (j, true)]) ∧
      (∀ j, (T j).Nodup ∧ u ∉ T j ∧ (T j).length ≤ 5) ∧
      ∑ j, (if T j = [] then 1 else 0) = #S' ∧
      (∀ v, ∑ i, (en (some v) (A i) + en (some v) (B i)) + ∑ j, en (some v) (T j) =
        ∑ i, (en (some v) (A0 i) + en (some v) (B0 i)) +
          ∑ j, en (some v) [h (j, false), h (j, true)]) ∧
      ∀ e, ∑ i, (ed e (A i) + ed e (B i)) + ∑ j, ed e (T j) =
        ∑ i, (ed e (A0 i) + ed e (B0 i)) + ∑ j, ed e [h (j, false), h (j, true)] := by
  induction S' using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨A0, B0, fun j => [h (j, false), h (j, true)], ∅, by simp, by simp, by simp, by simp,
      fun j => ⟨by simp [hi.eq_iff], by simp [(hhu _).symm], by simp⟩, by simp, fun v => rfl,
      fun e => rfl⟩
  | insert a S' ha ih =>
    intro hS
    obtain ⟨A, B, T, U, k1, k2, k3, k4, k5, k6, k7, k8⟩ := ih ((subset_insert _ _).trans hS)
    have haS := hS (mem_insert_self _ _)
    have hcard := card_le_card hS
    rw [card_insert_of_notMem ha] at hcard
    obtain ⟨s, s', mid, P₁, P₂, hs, hs', hss, hP, hm⟩ := hc a haS U (by omega)
    obtain ⟨n1, n2, n3⟩ := h0 a haS
    obtain ⟨q1, q2⟩ := k2 a ha
    obtain ⟨C, hC⟩ : ∃ C, C = h (s.1, !s.2) :: h s :: (mid ++ [h s', h (s'.1, !s'.2)]) := ⟨_, rfl⟩
    have hsub : ((P₁ ++ [h s]) ++ (h s' :: P₂)).Sublist (A0 a) := by
      rw [hP, List.append_assoc]
      exact ((List.sublist_append_right mid _).cons_cons (h s)).append_left P₁
    have hCn : C.Nodup ∧ u ∉ C ∧ C.length ≤ 5 := by
      obtain ⟨j, b⟩ := s
      obtain ⟨j', b'⟩ := s'
      have hss' : j ≠ j' := hss
      rcases hm with rfl | ⟨y, rfl, hy⟩
      · subst hC
        refine ⟨?_, ?_, by simp⟩
        · simp [hi.eq_iff, hss']
        · simp [(hhu _).symm]
      · have hyu : u ≠ y := by
          rintro rfl; exact n2 (by rw [hP]; simp)
        subst hC
        refine ⟨?_, ?_, by simp⟩
        · simp [hi.eq_iff, hss', hy, (hy _).symm]
        · simp [(hhu _).symm, hyu]
    have hT : ∀ F : List V → ℕ,
        ∑ j, F (Function.update (Function.update T s.1 C) s'.1 [] j) +
          (F [h (s.1, false), h (s.1, true)] + F [h (s'.1, false), h (s'.1, true)]) =
        ∑ j, F (T j) + (F C + F []) := fun F => by
      have e3 := pb_upd F T s.1 C
      have e4 := pb_upd F (Function.update T s.1 C) s'.1 []
      rw [Function.update_of_ne hss.symm, k4 _ hs'] at e4
      rw [k4 _ hs] at e3
      omega
    have hAB : ∀ F : List V → ℕ,
        ∑ i, (F (Function.update A a (P₁ ++ [h s]) i) + F (Function.update B a (h s' :: P₂) i)) +
          (F (P₁ ++ h s :: (mid ++ h s' :: P₂)) + F []) =
        ∑ i, (F (A i) + F (B i)) + (F (P₁ ++ [h s]) + F (h s' :: P₂)) := fun F => by
      have e1 := pb_upd F A a (P₁ ++ [h s])
      have e2 := pb_upd F B a (h s' :: P₂)
      rw [q1, hP] at e1
      rw [q2, n3] at e2
      rw [sum_add_distrib, sum_add_distrib]
      omega
    have hE1 : ∀ e s, ed e [h (s.1, false), h (s.1, true)] = ed e [h (s.1, !s.2), h s] := by
      rintro e ⟨j, _ | _⟩
      · exact ed_reverse e [h (j, true), h (j, false)]
      · rfl
    have hE2 : ∀ e s, ed e [h (s.1, false), h (s.1, true)] = ed e [h s, h (s.1, !s.2)] := by
      rintro e ⟨j, _ | _⟩
      · rfl
      · exact ed_reverse e [h (j, true), h (j, false)]
    have hN1 : ∀ v s, en (some v) [h (s.1, false), h (s.1, true)] =
        en (some v) [h (s.1, !s.2), h s] := by
      rintro v ⟨j, _ | _⟩
      · exact en_reverse (some v) [h (j, true), h (j, false)]
      · rfl
    have hN2 : ∀ v s, en (some v) [h (s.1, false), h (s.1, true)] =
        en (some v) [h s, h (s.1, !s.2)] := by
      rintro v ⟨j, _ | _⟩
      · rfl
      · exact en_reverse (some v) [h (j, true), h (j, false)]
    refine ⟨Function.update A a (P₁ ++ [h s]), Function.update B a (h s' :: P₂),
      Function.update (Function.update T s.1 C) s'.1 [], insert s.1 (insert s'.1 U),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := card_insert_le s.1 (insert s'.1 U)
      have := card_insert_le s'.1 U
      rw [card_insert_of_notMem ha]
      omega
    · intro i hi'
      rw [mem_insert, not_or] at hi'
      rw [Function.update_of_ne hi'.1, Function.update_of_ne hi'.1]
      exact k2 i hi'.2
    · intro i hi'
      by_cases hia : i = a
      · subst hia
        rw [Function.update_self, Function.update_self]
        exact ⟨hsub.nodup n1, fun h' => n2 (hsub.subset h'), by simp, by simp⟩
      · rw [Function.update_of_ne hia, Function.update_of_ne hia]
        exact k3 i ((mem_insert.1 hi').resolve_left hia)
    · intro j hj
      simp only [mem_insert, not_or] at hj
      rw [Function.update_of_ne hj.2.1, Function.update_of_ne hj.1]
      exact k4 j hj.2.2
    · intro j
      by_cases h1 : j = s'.1
      · rw [h1, Function.update_self]; simp
      · rw [Function.update_of_ne h1]
        by_cases h2 : j = s.1
        · rw [h2, Function.update_self]; exact hCn
        · rw [Function.update_of_ne h2]; exact k5 j
    · have h1 := hT fun l => if l = [] then 1 else 0
      have h2 : C ≠ [] := by rw [hC]; simp
      simp only [h2, k6, reduceCtorEq, ite_false, ite_true] at h1
      rw [card_insert_of_notMem ha]
      omega
    · intro v
      have h1 := hT (en (some v))
      have h2 := hAB (en (some v))
      have h3 := pb_swap_en v (h (s.1, !s.2)) (h s) (h s') (h (s'.1, !s'.2)) mid P₁ P₂
      rw [← hC, ← hN1, ← hN2] at h3
      have h4 := k7 v
      omega
    · intro e
      have h1 := hT (ed e)
      have h2 := hAB (ed e)
      have h3 := pb_swap_ed e (h (s.1, !s.2)) (h s) (h s') (h (s'.1, !s'.2)) mid P₁ P₂
      rw [← hC, ← hE1, ← hE2] at h3
      have h4 := k8 e
      omega

end Estado

section Armado

theorem pb_match {V ι β : Type*} [Fintype V] [Fintype ι] [Fintype β] {G : SimpleGraph V} {u : V}
    (hu : ∀ v, v ≠ u → G.Adj u v) (A B : ι → List V) (zA zB : ι → Option V) (S : Finset ι)
    (ob : β → List V) (sb : β → Option V)
    (h1 : ∀ i, (A i ++ B i).Nodup ∧ u ∉ A i ++ B i) (z1 : ∀ i, zA i ≠ none)
    (z2 : ∀ i, en (zA i) (A i) ≠ 0) (z3 : ∀ i, en (zB i) (B i) ≠ 0) (h2 : ∀ i ∈ S, B i = [])
    (z4 : ∀ i i', i ∉ S → i' ∉ S → zB i = none → zB i' = none → i = i')
    (b1 : ∀ b, (ob b).Nodup ∧ u ∉ ob b ∧ sb b ≠ none ∧ en (sb b) (ob b) ≠ 0)
    (h5 : ∀ v, ∑ i, (hit (zA i) v + hit (zB i) v) + ∑ b, hit (sb b) v = if v = u then 0 else 1)
    (h6 : ∀ a b, a ≠ u → b ≠ u → ∑ i, (ed s(a, b) (A i) + ed s(a, b) (B i)) +
      ∑ x, ed s(a, b) (ob x) = if G.Adj a b then 1 else 0)
    (hc : Fintype.card β = #S) {r q : ℕ}
    (h8 : ∀ i ∈ S, #{b | ¬ (A i).Disjoint (ob b)} ≤ r)
    (h9 : ∀ b, #{i ∈ S | ¬ (A i).Disjoint (ob b)} ≤ q) (h10 : r + q ≤ #S) :
    p G ≤ Fintype.card V / 2 := by
  obtain ⟨f, f1, f2⟩ := avoid (fun (a : {i // i ∈ S}) b => ¬ (A a.1).Disjoint (ob b)) (r := r)
    (q := q) (fun a => by convert h8 a.1 a.2)
    (fun b => (card_le_card_of_injOn Subtype.val
      (fun a ha => mem_filter.2 ⟨a.2, by simpa using ha⟩) Subtype.val_injective.injOn).trans (h9 b))
    (by rw [hc]; exact h10) (by rw [hc, Fintype.card_coe])
  have f3 : f.Bijective :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨f1, by rw [Fintype.card_coe, hc]⟩
  have key : ∀ (φ : ι → ℕ) (ψ : β → ℕ), (∀ i ∈ S, φ i = 0) →
      ∑ i, (if hi : i ∈ S then ψ (f ⟨i, hi⟩) else φ i) = ∑ i, φ i + ∑ b, ψ b := fun φ ψ h => by
    rw [← f3.sum_comp ψ, ← sum_add_sum_compl S, ← sum_add_sum_compl S φ, sum_eq_zero h, zero_add,
      add_comm]
    congr 1
    · exact sum_congr rfl fun i hi => dite_eq_right (mem_compl.1 hi)
    · rw [← sum_coe_sort S]; exact sum_congr rfl fun i _ => dite_eq_left i.2
  have z5 : ∀ i ∈ S, zB i = none := fun i hi => pb_none (by have := z3 i; rwa [h2 i hi] at this)
  have kc : ∀ x, ∑ i, (hit (zA i) x + hit (if hi : i ∈ S then sb (f ⟨i, hi⟩) else zB i) x) =
      if x = u then 0 else 1 := fun x => by
    rw [← h5 x, sum_add_distrib, sum_add_distrib, add_assoc,
      ← key (fun i => hit (zB i) x) (fun b => hit (sb b) x) fun i hi => by rw [z5 i hi, hit_none]]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  refine glue0 hu (A := A) (B := fun i => if hi : i ∈ S then ob (f ⟨i, hi⟩) else B i) (z := zA)
    (y := fun i => if hi : i ∈ S then sb (f ⟨i, hi⟩) else zB i)
    ⟨fun i => ?_, fun i => ?_, z1, z2, fun i => ?_, fun x => ?_, fun a b ha hb => ?_⟩
    (fun x hx => ?_) ?_
  · by_cases hi : i ∈ S
    · simp only [hi, dite_eq_left]
      have := (h1 i).1
      rw [h2 i hi, List.append_nil] at this
      exact this.append (b1 _).1 (not_not.1 (f2 ⟨i, hi⟩))
    · simp only [hi, dite_eq_right, not_false_eq_true]; exact (h1 i).1
  · by_cases hi : i ∈ S
    · simp only [hi, dite_eq_left]
      have := (h1 i).2
      rw [h2 i hi, List.append_nil] at this
      rw [List.mem_append, not_or]
      exact ⟨this, (b1 _).2.1⟩
    · simp only [hi, dite_eq_right, not_false_eq_true]; exact (h1 i).2
  · by_cases hi : i ∈ S
    · simp only [hi, dite_eq_left]; exact (b1 _).2.2.2
    · simp only [hi, dite_eq_right, not_false_eq_true]; exact z3 i
  · rw [kc]; split_ifs <;> omega
  · rw [← h6 a b ha hb, sum_add_distrib, sum_add_distrib, add_assoc,
      ← key (fun i => ed s(a, b) (B i)) (fun x => ed s(a, b) (ob x))
        fun i hi => by rw [h2 i hi]; rfl]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  · rw [kc]; simp [hx]
  · refine card_le_one.2 fun i hi i' hi' => ?_
    have key2 : ∀ i, (if hi : i ∈ S then sb (f ⟨i, hi⟩) else zB i) = none →
        i ∉ S ∧ zB i = none := fun i hi => by
      by_cases h : i ∈ S
      · simp only [h, dite_eq_left] at hi; exact absurd hi (b1 _).2.2.1
      · simp only [h, dite_eq_right, not_false_eq_true] at hi; exact ⟨h, hi⟩
    obtain ⟨a1, a2⟩ := key2 i (mem_filter.1 hi).2
    obtain ⟨a3, a4⟩ := key2 i' (mem_filter.1 hi').2
    exact z4 i i' a1 a3 a2 a4

theorem pb_fin {V ι : Type*} [Fintype V] [Fintype ι] {G : SimpleGraph V} {u : V}
    (hu : ∀ v, v ≠ u → G.Adj u v) {t : ℕ} (A B : ι → List V) (T : Fin t → List V) (S : Finset ι)
    (O : Finset V) (hO : u ∉ O) (h1 : ∀ i, (A i ++ B i).Nodup ∧ u ∉ A i ++ B i ∧ A i ≠ [])
    (h2 : ∀ i ∈ S, B i = []) (h3 : ∀ i i', i ∉ S → i' ∉ S → B i = [] → B i' = [] → i = i')
    (h4 : ∀ j, (T j).Nodup ∧ u ∉ T j ∧ (T j).length ≤ 5)
    (h5 : ∀ v, v ≠ u → ∑ i, (en (some v) (A i) + en (some v) (B i)) + ∑ j, en (some v) (T j) =
      if v ∈ O then 1 else 2)
    (h6 : ∀ a b, a ≠ u → b ≠ u → ∑ i, (ed s(a, b) (A i) + ed s(a, b) (B i)) +
      ∑ j, ed s(a, b) (T j) = if G.Adj a b then 1 else 0)
    (h7 : 2 * #S = 2 * #{j | T j ≠ []} + #O) {r q : ℕ}
    (h8 : ∀ i ∈ S, #{j | T j ≠ [] ∧ ¬ (A i).Disjoint (T j)} ≤ r)
    (h9 : ∀ v, #{i ∈ S | v ∈ A i} ≤ q) (h10 : 2 * r + #O + 10 * q ≤ 2 * #S) :
    p G ≤ Fintype.card V / 2 := by
  obtain ⟨X, hX1, hX2, hX3⟩ : ∃ X : ι × Bool ⊕ Fin t → List V, (∀ i, X (.inl (i, false)) = A i) ∧
      (∀ i, X (.inl (i, true)) = B i) ∧ ∀ j, X (.inr j) = T j :=
    ⟨Sum.elim (fun x => if x.2 then B x.1 else A x.1) T, by simp, by simp, by simp⟩
  have hX : ∀ F : ι × Bool ⊕ Fin t → ℕ, ∑ ω, F ω =
      ∑ i, (F (.inl (i, false)) + F (.inl (i, true))) + ∑ j, F (.inr j) := fun F => by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [add_comm]
  have hXu : ∀ ω, u ∉ X ω := by
    rintro (⟨i, _ | _⟩ | j)
    · rw [hX1]; exact fun h => (h1 i).2.1 (List.mem_append_left _ h)
    · rw [hX2]; exact fun h => (h1 i).2.1 (List.mem_append_right _ h)
    · rw [hX3]; exact (h4 j).2.1
  have hen : ∀ v, ∑ ω, en (some v) (X ω) = if v = u then 0 else if v ∈ O then 1 else 2 :=
    fun v => by
    by_cases h : v = u
    · subst h
      rw [ite_eq_left rfl]
      exact sum_eq_zero fun ω _ => by_contra fun h => hXu ω (en_mem h)
    · rw [ite_eq_right h, ← h5 v h, hX]
      simp only [hX1, hX2, hX3]
  obtain ⟨st, s1, s2⟩ := starts X fun v => by rw [hen]; split_ifs <;> omega
  have s3 : ∀ ω, st ω = none ↔ X ω = [] := fun ω => by
    have := s1 ω
    constructor
    · intro h; rw [h] at this; exact en_none.1 this
    · intro h; rw [h] at this; exact pb_none this
  have s5 : ∑ ω, hit (st ω) u = 0 := sum_eq_zero fun ω _ => hit_zero.2 fun h =>
    hXu ω (en_mem (h ▸ s1 ω))
  obtain ⟨Fr, hF⟩ : ∃ Fr : Finset V, ∀ v, v ∈ Fr ↔ v ≠ u ∧ ∑ ω, hit (st ω) v = 0 :=
    ⟨univ.filter fun v => v ≠ u ∧ ∑ ω, hit (st ω) v = 0, by simp⟩
  have hFr : 2 * #Fr = #O := by
    have c1 : ∀ ω, 2 * ∑ v, hit (st ω) v = ∑ v, en (some v) (X ω) := fun ω => by
      by_cases h : X ω = []
      · rw [h, (s3 ω).2 h]; simp [en_nil]
      · have := sum_hit (st ω)
        rw [ite_eq_right fun h' => h ((s3 ω).1 h')] at this
        rw [sum_en h]; omega
    have c2 : 2 * ∑ v, ∑ ω, hit (st ω) v = ∑ v, ∑ ω, en (some v) (X ω) := by
      rw [sum_comm, sum_comm (f := fun v ω => en (some v) (X ω)), mul_sum]
      exact sum_congr rfl fun ω _ => c1 ω
    have c3 : ∀ v, 2 * (if v ∈ Fr then 1 else 0) + 2 * ∑ ω, hit (st ω) v =
        ∑ ω, en (some v) (X ω) + if v ∈ O then 1 else 0 := fun v => by
      by_cases h : v = u
      · subst h; simp [hF, hen, s5, hO]
      · have c4 := s2 v
        have c5 := hF v
        rw [hen, ite_eq_right h]
        by_cases c6 : ∑ ω, hit (st ω) v = 0
        · rw [ite_eq_left (c5.2 ⟨h, c6⟩), c6]; split_ifs <;> rfl
        · rw [ite_eq_right fun h' => c6 (c5.1 h').2]; split_ifs <;> omega
    have c4 := sum_congr rfl fun v (_ : v ∈ (univ : Finset V)) => c3 v
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at c4
    have c5 : ∀ W : Finset V, ∑ v, (if v ∈ W then 1 else 0) = #W := fun W => by simp
    rw [c5, c5] at c4
    omega
  have sub : ∀ F : Fin t → ℕ, (∀ j, T j = [] → F j = 0) →
      ∑ j : {j // T j ≠ []}, F j.1 = ∑ j, F j := fun F h => by
    rw [← sum_subtype ({j | T j ≠ []} : Finset (Fin t)) (by simp) F]
    exact sum_filter_of_ne fun j _ h' h'' => h' (h j h'')
  refine pb_match hu A B (fun i => st (.inl (i, false))) (fun i => st (.inl (i, true))) S
    (Sum.elim (fun j : {j // T j ≠ []} => T j.1) fun v : {v // v ∈ Fr} => [v.1])
    (Sum.elim (fun j => st (.inr j.1)) fun v => some v.1)
    (fun i => ⟨(h1 i).1, (h1 i).2.1⟩) (fun i h => (h1 i).2.2 ?_) (fun i => ?_) (fun i => ?_) h2
    (fun i i' hi hi' h h' => h3 i i' hi hi' ?_ ?_) ?_ (fun v => ?_) (fun a b ha hb => ?_) ?_
    (r := r + #Fr) (q := 5 * q) (fun i hi => ?_) (fun b => ?_) ?_
  · rw [← hX1]; exact (s3 _).1 h
  · have := s1 (.inl (i, false)); rwa [hX1] at this
  · have := s1 (.inl (i, true)); rwa [hX2] at this
  · rw [← hX2]; exact (s3 _).1 h
  · rw [← hX2]; exact (s3 _).1 h'
  · rintro (j | v)
    · refine ⟨(h4 _).1, (h4 _).2.1, fun h => j.2 ?_, ?_⟩
      · rw [← hX3]; exact (s3 _).1 h
      · have := s1 (.inr j.1); rwa [hX3] at this
    · refine ⟨by simp, ?_, by simp, by simp [en]⟩
      simpa using ((hF v.1).1 v.2).1.symm
  · rw [Fintype.sum_sum_type, ← add_assoc]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [sub (fun j => hit (st (.inr j)) v) fun j hj => by
      rw [(s3 _).2 ((hX3 j).trans hj), hit_none]]
    rw [← hX fun ω => hit (st ω) v, sum_coe_sort Fr fun w => hit (some w) v]
    have c1 : ∑ w ∈ Fr, hit (some w) v = if v ∈ Fr then 1 else 0 := by simp [hit]
    rw [c1]
    by_cases h : v = u
    · subst h; simp [hF, s5]
    · have c4 := s2 v
      have c5 := hF v
      rw [ite_eq_right h]
      by_cases c6 : ∑ ω, hit (st ω) v = 0
      · rw [ite_eq_left (c5.2 ⟨h, c6⟩), c6]
      · rw [ite_eq_right fun h' => c6 (c5.1 h').2]; omega
  · rw [Fintype.sum_sum_type, ← add_assoc]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [sub (fun j => ed s(a, b) (T j)) fun j hj => by rw [hj]; rfl, h6 a b ha hb]
    simp [ed, lk]
  · rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_coe]
    omega
  · rw [card_filter, Fintype.sum_sum_type]
    refine add_le_add ((le_of_eq ?_).trans (h8 i hi)) ?_
    · rw [card_filter]
      refine Eq.trans ?_ (sub (fun j => if T j ≠ [] ∧ ¬ (A i).Disjoint (T j) then 1 else 0)
        fun j hj => by simp [hj])
      refine sum_congr rfl fun j _ => ?_
      by_cases c2 : (A i).Disjoint (T j.1) <;> simp [j.2, c2]
    · refine (sum_le_card_nsmul _ _ 1 fun v _ => by split_ifs <;> omega).trans ?_
      simp
  · have c1 : ∀ l : List V, l.length ≤ 5 → #{i ∈ S | ¬ (A i).Disjoint l} ≤ 5 * q := fun l hl => by
      have c2 : ({i ∈ S | ¬ (A i).Disjoint l} : Finset ι) ⊆
          l.toFinset.biUnion fun v => {i ∈ S | v ∈ A i} := fun i hi => by
        obtain ⟨c3, c4⟩ := mem_filter.1 hi
        rw [List.disjoint_left] at c4
        push Not at c4
        obtain ⟨v, c5, c6⟩ := c4
        exact mem_biUnion.2 ⟨v, List.mem_toFinset.2 c6, mem_filter.2 ⟨c3, c5⟩⟩
      refine (card_le_card c2).trans ((card_biUnion_le_card_mul _ _ q fun v _ => h9 v).trans ?_)
      exact Nat.mul_le_mul_right _ ((List.toFinset_card_le l).trans hl)
    rcases b with j | v
    · exact c1 _ (h4 j.1).2.2
    · exact c1 _ (by simp)
  · omega

end Armado

theorem pb_graph {V : Type*} [Fintype V] {J : SimpleGraph V} {u : V} (hJu : ∀ x, ¬ J.Adj u x)
    {t : ℕ} {h : Fin t × Bool → V} (hi : h.Injective) (hhu : ∀ s, h s ≠ u)
    (hM : ∀ j, J.Adj (h (j, false)) (h (j, true))) :
    ∃ H : SimpleGraph V, (∀ x y, H.Adj x y ↔
        (J.Adj x y ∧ ¬ ∃ s : Fin t × Bool, x = h s ∧ y = h (s.1, !s.2)) ∨
        (x = u ∧ y ≠ u ∧ Even (J.degree y) ∧ ∀ s, h s ≠ y) ∨
        (y = u ∧ x ≠ u ∧ Even (J.degree x) ∧ ∀ s, h s ≠ x)) ∧
      (∀ s, H.degree (h s) + 1 = J.degree (h s)) ∧
      (∀ v, v ≠ u → ¬ Even (J.degree v) → (∀ s, h s ≠ v) → H.degree v = J.degree v) ∧
      (∀ v, v ≠ u → Even (J.degree v) → (∀ s, h s ≠ v) → H.degree v = J.degree v + 1) ∧
      H.degree u = #{v | v ≠ u ∧ Even (J.degree v) ∧ ∀ s, h s ≠ v} := by
  have mts : ∀ x y, (∃ s : Fin t × Bool, x = h s ∧ y = h (s.1, !s.2)) →
      ∃ s : Fin t × Bool, y = h s ∧ x = h (s.1, !s.2) := by
    rintro _ _ ⟨s, rfl, rfl⟩; exact ⟨(s.1, !s.2), rfl, by simp⟩
  have mtJ : ∀ s : Fin t × Bool, J.Adj (h s) (h (s.1, !s.2)) := by
    rintro ⟨j, _ | _⟩
    exacts [hM j, (hM j).symm]
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph V, ∀ x y, H.Adj x y ↔
      (J.Adj x y ∧ ¬ ∃ s : Fin t × Bool, x = h s ∧ y = h (s.1, !s.2)) ∨
      (x = u ∧ y ≠ u ∧ Even (J.degree y) ∧ ∀ s, h s ≠ y) ∨
      (y = u ∧ x ≠ u ∧ Even (J.degree x) ∧ ∀ s, h s ≠ x) := by
    refine ⟨SimpleGraph.fromRel fun x y =>
      (J.Adj x y ∧ ¬ ∃ s : Fin t × Bool, x = h s ∧ y = h (s.1, !s.2)) ∨
      (x = u ∧ y ≠ u ∧ Even (J.degree y) ∧ ∀ s, h s ≠ y), fun x y => ?_⟩
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, (⟨h1, h2⟩ | h1) | (⟨h1, h2⟩ | h1)⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr (.inl h1)
      · exact .inl ⟨h1.symm, fun h => h2 (mts _ _ h)⟩
      · exact .inr (.inr h1)
    · rintro (h1 | h1 | h1)
      · exact ⟨h1.1.ne, .inl (.inl h1)⟩
      · exact ⟨fun h => h1.2.1 (h.symm.trans h1.1), .inl (.inr h1)⟩
      · exact ⟨fun h => h1.2.1 (h.trans h1.1), .inr (.inr h1)⟩
  refine ⟨H, hH, fun s => ?_, fun v hv h1 h2 => ?_, fun v hv h1 h2 => ?_, ?_⟩
  · rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    have : J.neighborFinset (h s) = insert (h (s.1, !s.2)) (H.neighborFinset (h s)) := by
      ext y
      simp only [mem_insert, mem_neighborFinset, hH]
      constructor
      · intro hy
        by_cases h1 : y = h (s.1, !s.2)
        · exact .inl h1
        · refine .inr (.inl ⟨hy, ?_⟩)
          rintro ⟨s', h2, h3⟩
          rw [← hi h2] at h3; exact h1 h3
      · rintro (h1 | h1 | h1 | h1)
        · exact h1 ▸ mtJ s
        · exact h1.1
        · exact absurd h1.1 (hhu s)
        · exact absurd rfl (h1.2.2.2 s)
    rw [this, card_insert_of_notMem]
    rw [mem_neighborFinset, hH]
    rintro (h1 | h1 | h1)
    · exact h1.2 ⟨s, rfl, rfl⟩
    · exact hhu s h1.1
    · exact hhu _ h1.1
  · rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp only [mem_neighborFinset, hH]
    constructor
    · rintro (h3 | h3 | h3)
      · exact h3.1
      · exact absurd h3.1 hv
      · exact absurd h3.2.2.1 h1
    · intro h3
      refine .inl ⟨h3, ?_⟩
      rintro ⟨s, h4, -⟩; exact h2 s h4.symm
  · rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    have : H.neighborFinset v = insert u (J.neighborFinset v) := by
      ext y
      simp only [mem_insert, mem_neighborFinset, hH]
      constructor
      · rintro (h3 | h3 | h3)
        · exact .inr h3.1
        · exact absurd h3.1 hv
        · exact .inl h3.1
      · rintro (h3 | h3)
        · exact .inr (.inr ⟨h3, hv, h1, h2⟩)
        · refine .inl ⟨h3, ?_⟩
          rintro ⟨s, h4, -⟩; exact h2 s h4.symm
    rw [this, card_insert_of_notMem]
    rw [mem_neighborFinset]
    exact fun h3 => hJu v h3.symm
  · rw [← card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp only [mem_neighborFinset, hH, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h3 | h3 | h3)
      · exact absurd h3.1 (hJu y)
      · exact h3
      · exact absurd rfl h3.2.1
    · exact fun h3 => .inr (.inl h3)

theorem pb_find {V : Type*} [Fintype V] {J : SimpleGraph V} {u : V} {t : ℕ}
    {h : Fin t × Bool → V} (hi : h.Injective) (he : ∀ s, Even (J.degree (h s)))
    (mx : ∀ x y, x ≠ u → y ≠ u → Even (J.degree x) → Even (J.degree y) → (∀ s, h s ≠ x) →
      (∀ s, h s ≠ y) → ¬ J.Adj x y) {P : List V} (hP : P.Nodup) (hu : u ∉ P)
    (hJ : ∀ x y, ed s(x, y) P ≠ 0 → J.Adj x y) (U : Finset (Fin t))
    (hc : 2 * #{v | Odd (J.degree v)} + 6 * #U + 2 < #{s | h s ∈ P}) :
    ∃ s s' mid P₁ P₂, s.1 ∉ U ∧ s'.1 ∉ U ∧ s.1 ≠ s'.1 ∧ P = P₁ ++ h s :: (mid ++ h s' :: P₂) ∧
      (mid = [] ∨ ∃ y, mid = [y] ∧ ∀ s, h s ≠ y) := by
  by_contra hcon
  obtain ⟨h1, h2⟩ := pb_cut (g := fun v => ∃ s, h s = v ∧ s.1 ∉ U)
    (b := fun v => Odd (J.degree v) ∨ ∃ s, h s = v ∧ s.1 ∈ U)
    (r := fun x y => ∃ s : Fin t × Bool, x = h s ∧ y = h (s.1, !s.2))
    (by
      rintro _ ⟨s, rfl, h1⟩ (h2 | ⟨s', h2, h3⟩)
      · exact Nat.not_even_iff_odd.2 h2 (he s)
      · exact h1 (hi h2 ▸ h3))
    (by
      rintro _ _ _ ⟨s, rfl, rfl⟩ ⟨s', h1, rfl⟩
      rw [← hi h1]; simp) P hP
    (fun x y hxy => by
      by_contra h3
      push Not at h3
      obtain ⟨g1, ⟨b1, b1'⟩, g2, b2, b2'⟩ := h3
      obtain ⟨m1, m2⟩ := ed_mem hxy
      refine mx x y (fun h' => hu (h' ▸ m1)) (fun h' => hu (h' ▸ m2)) (Nat.not_odd_iff_even.1 b1)
        (Nat.not_odd_iff_even.1 b2) (fun s hs => b1' s hs (g1 s hs))
        (fun s hs => b2' s hs (g2 s hs)) (hJ x y hxy))
    (by
      rintro P₁ z mid z' P₂ hdec ⟨s, rfl, hs⟩ ⟨s', rfl, hs'⟩ hm
      by_contra h3
      refine hcon ⟨s, s', mid, P₁, P₂, hs, hs', fun h4 => h3 ⟨s, rfl, ?_⟩, hdec, ?_⟩
      · obtain ⟨j, b⟩ := s
        obtain ⟨j', b'⟩ := s'
        obtain rfl : j = j' := h4
        by_cases hb : b' = !b
        · rw [hb]
        · obtain rfl : b' = b := by cases b <;> cases b' <;> simp_all
          rw [hdec, List.nodup_append, List.nodup_cons] at hP
          exact absurd (by simp) hP.2.1.1
      · rcases hm with hm | ⟨y, hm, hy1, hy2⟩
        · exact .inl hm
        · refine .inr ⟨y, hm, fun s hs => hy1 ⟨s, hs, fun h5 => hy2 (.inr ⟨s, hs, h5⟩)⟩⟩)
  rw [pb_count _ hP, pb_count _ hP] at h1
  have h3 : #{x | x ∈ P ∧ ∃ s, h s = x ∧ s.1 ∉ U} ≤
      2 * #{x | x ∈ P ∧ (Odd (J.degree x) ∨ ∃ s, h s = x ∧ s.1 ∈ U)} + 2 := by
    refine le_trans ?_ (Nat.add_le_add_left h2 _)
    convert h1
  have hU: #({s | s.1 ∈ U} : Finset (Fin t × Bool)) = 2 * #U := by
    have : ({s | s.1 ∈ U} : Finset (Fin t × Bool)) = U ×ˢ univ := by ext; simp
    rw [this, card_product]; simp [mul_comm]
  have c1 : #{s | h s ∈ P} ≤ #{x | x ∈ P ∧ ∃ s, h s = x ∧ s.1 ∉ U} + 2 * #U := by
    rw [← hU, ← card_filter_add_card_filter_not (s := ({s | h s ∈ P} : Finset (Fin t × Bool)))
      (p := fun s => s.1 ∉ U)]
    refine add_le_add (card_le_card_of_injOn h (fun s hs => ?_) hi.injOn)
      (card_le_card fun s hs => ?_)
    · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
      exact ⟨hs.1, s, rfl, hs.2⟩
    · simp only [mem_filter, mem_univ, true_and, not_not] at hs ⊢
      exact hs.2
  have c2 : #{x | x ∈ P ∧ (Odd (J.degree x) ∨ ∃ s, h s = x ∧ s.1 ∈ U)} ≤
      #{v | Odd (J.degree v)} + 2 * #U := by
    rw [← hU]
    refine (card_le_card (t := ({v | Odd (J.degree v)} : Finset V) ∪
      ({s | s.1 ∈ U} : Finset (Fin t × Bool)).image h) fun x hx => ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image] at hx ⊢
    rcases hx.2 with h3 | ⟨s, h3, h4⟩
    · exact .inl h3
    · exact .inr ⟨s, h4, h3⟩
  omega

theorem propB (lovasz : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      #{v : W | Even (H.degree v)} ≤ 1 → ∃ k ≤ Fintype.card W / 2, Splits H k)
    {V : Type} [Fintype V] {G J : SimpleGraph V} {u : V} (hu : ∀ v, v ≠ u → G.Adj u v)
    (hJ : ∀ x y, J.Adj x y ↔ x ≠ u ∧ y ≠ u ∧ G.Adj x y) {D : ℕ} (hD : ∀ v, J.degree v ≤ D)
    (hO : #{v | Odd (J.degree v)} < 12 * (D + 1)) {t : ℕ} (h : Fin t × Bool → V)
    (hi : h.Injective) (hhu : ∀ s, h s ≠ u) (he : ∀ s, Even (J.degree (h s)))
    (hM : ∀ j, J.Adj (h (j, false)) (h (j, true)))
    (mx : ∀ x y, x ≠ u → y ≠ u → Even (J.degree x) → Even (J.degree y) → (∀ s, h s ≠ x) →
      (∀ s, h s ≠ y) → ¬ J.Adj x y)
    (ht : 50 * (D + 1) ≤ t) : p G ≤ Fintype.card V / 2 := by
  have hJu : ∀ x, ¬ J.Adj u x := fun x hx => ((hJ u x).1 hx).1 rfl
  have hu0 : J.degree u = 0 := by
    rw [← card_neighborFinset_eq_degree, card_eq_zero]
    ext y; simp [hJu]
  obtain ⟨H, hH, dB, dO, dY, dU⟩ := pb_graph hJu hi hhu hM
  obtain ⟨ι, _, L, hL, L1, L2⟩ : ∃ (ι : Type) (_ : Fintype ι) (L : ι → List V), Dec H L ∧
      (∀ v, v ≠ u → ∑ i, en (some v) (L i) = 1) ∧ ∑ i, en (some u) (L i) ≤ 1 := by
    obtain ⟨L, h1, -, h2, h3⟩ := lov lovasz H univ (mem_univ u) (fun _ _ _ => mem_univ _)
      fun v _ hv => by
        by_cases h1 : ∃ s, h s = v
        · obtain ⟨s, rfl⟩ := h1
          have := he s
          rw [← dB s, Nat.even_add_one] at this
          exact Nat.not_even_iff_odd.1 this
        · push Not at h1
          by_cases h2 : Even (J.degree v)
          · rw [dY v hv h2 h1]; exact h2.add_one
          · rw [dO v hv h2 h1]; exact Nat.not_even_iff_odd.1 h2
    exact ⟨_, _, L, h1, fun v hv => h2 v (mem_univ v) hv, h3⟩
  obtain ⟨O, hOm⟩ : ∃ O : Finset V, O = ({v | Odd (J.degree v)} : Finset V) := ⟨_, rfl⟩
  have hOv : ∀ v, v ∈ O ↔ Odd (J.degree v) := fun v => by rw [hOm]; simp
  rw [← hOm] at hO
  have f1 : ∀ s, 2 * #{i | h s ∈ L i} ≤ D := fun s => by
    rw [thru hL (h s), L1 _ (hhu s), dB s]; exact hD _
  have f2 : ∀ v, v ≠ u → 2 * #{i | v ∈ L i} ≤ D + 2 := fun v hv => by
    rw [thru hL v, L1 v hv]
    have h3 := hD v
    by_cases h1 : ∃ s, h s = v
    · obtain ⟨s, rfl⟩ := h1
      have := dB s; omega
    · push Not at h1
      by_cases h2 : Even (J.degree v)
      · rw [dY v hv h2 h1]; omega
      · rw [dO v hv h2 h1]; omega
  have hcard : #{v | v ≠ u ∧ Even (J.degree v) ∧ ∀ s, h s ≠ v} + #O + 2 * t + 1 =
      Fintype.card V := by
    have c1 : ∀ v, (if v ≠ u ∧ Even (J.degree v) ∧ ∀ s, h s ≠ v then 1 else 0) +
        (if v ∈ O then 1 else 0) + (if v ∈ univ.image h then 1 else 0) +
        (if v = u then 1 else 0) = 1 := fun v => by
      by_cases h1 : v = u
      · have h2 : v ∉ univ.image h := by
          rw [mem_image]; rintro ⟨s, -, h2⟩; exact hhu s (h2.trans h1)
        have h3 : v ∉ O := by rw [hOv, h1, hu0]; simp
        simp [h1, h1 ▸ h2, h1 ▸ h3]
      · by_cases h2 : v ∈ univ.image h
        · obtain ⟨s, -, rfl⟩ := mem_image.1 h2
          have h3 : h s ∉ O := by rw [hOv]; exact Nat.not_odd_iff_even.2 (he s)
          have h4 : ¬ (h s ≠ u ∧ Even (J.degree (h s)) ∧ ∀ s', h s' ≠ h s) :=
            fun h4 => h4.2.2 s rfl
          rw [ite_eq_right h4, ite_eq_right h3, ite_eq_left h2, ite_eq_right h1]
        · have h3 : ∀ s, h s ≠ v := fun s hs => h2 (mem_image.2 ⟨s, mem_univ s, hs⟩)
          rw [ite_eq_right h2, ite_eq_right h1]
          by_cases h4 : Even (J.degree v)
          · rw [ite_eq_left ⟨h1, h4, h3⟩, ite_eq_right fun h5 =>
              Nat.not_odd_iff_even.2 h4 ((hOv v).1 h5)]
          · rw [ite_eq_right fun h5 => h4 h5.2.1,
              ite_eq_left ((hOv v).2 (Nat.not_even_iff_odd.1 h4))]
    have c2 := sum_congr rfl fun v (_ : v ∈ (univ : Finset V)) => c1 v
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← card_filter] at c2
    have c3 : ∀ W : Finset V, ∑ v, (if v ∈ W then 1 else 0) = #W := fun W => by simp
    have c4 : ∑ v, (if v = u then 1 else 0) = 1 := by simp
    rw [c3, c3, c4, card_image_of_injective _ hi, ← card_eq_sum_ones, card_univ, card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at c2
    omega
  have hR : 2 * #{i | u ∉ L i} = #O + 2 * t := by
    have c1 := thru hL u
    have c2 := ends_sum hL
    rw [← add_sum_erase _ _ (mem_univ u), sum_congr rfl fun v hv => L1 v (ne_of_mem_erase hv),
      ← card_eq_sum_ones, card_erase_of_mem (mem_univ u), card_univ] at c2
    have c3 := card_filter_add_card_filter_not (s := (univ : Finset ι)) (p := fun i => u ∈ L i)
    rw [card_univ] at c3
    rw [dU] at c1
    omega
  obtain ⟨R, hRm⟩ : ∃ R : Finset ι, R = ({i | u ∉ L i} : Finset ι) := ⟨_, rfl⟩
  have hRv : ∀ i, i ∈ R ↔ u ∉ L i := fun i => by rw [hRm]; simp
  rw [← hRm] at hR
  obtain ⟨Lg, hLg⟩ : ∃ Lg : Finset ι, Lg = {i ∈ R | 7 * t ≤ 8 * #{s | h s ∈ L i}} := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset ι, S = {i ∈ R | ¬ 7 * t ≤ 8 * #{s | h s ∈ L i}} := ⟨_, rfl⟩
  have hLgv : ∀ i, i ∈ Lg ↔ u ∉ L i ∧ 7 * t ≤ 8 * #{s | h s ∈ L i} := fun i => by
    rw [hLg, mem_filter, hRv]
  have hSv : ∀ i, i ∈ S ↔ u ∉ L i ∧ ¬ 7 * t ≤ 8 * #{s | h s ∈ L i} := fun i => by
    rw [hS, mem_filter, hRv]
  have hLS : #Lg + #S = #R := by rw [hLg, hS]; exact card_filter_add_card_filter_not _
  have hq : 7 * #Lg ≤ 8 * D := by
    have d1 : ∑ i, #{s | h s ∈ L i} = ∑ s, #{i | h s ∈ L i} := by
      simp only [card_filter]; exact sum_comm
    have d2 : 2 * ∑ s, #{i | h s ∈ L i} ≤ 2 * (t * D) := by
      rw [mul_sum]
      refine (sum_le_card_nsmul _ _ D fun s _ => f1 s).trans (le_of_eq ?_)
      simp; ring
    have d3 : #Lg * (7 * t) ≤ 8 * ∑ i, #{s | h s ∈ L i} := by
      rw [← smul_eq_mul, ← sum_const, mul_sum]
      exact (sum_le_sum fun i hi' => ((hLgv i).1 hi').2).trans
        (sum_le_sum_of_subset (subset_univ _))
    have d4 : t * (7 * #Lg) ≤ t * (8 * D) := by
      calc t * (7 * #Lg) = #Lg * (7 * t) := by ring
        _ ≤ 8 * (t * D) := by omega
        _ = t * (8 * D) := by ring
    exact Nat.le_of_mul_le_mul_left d4 (by omega)
  choose A0 B0 p1 p2 p3 p4 p5 p6 p7 using fun i => pb_piece u (hL.1 i).1 (hL.1 i).2
    (le_trans (single_le_sum (f := fun i => en (some u) (L i)) (fun _ _ => Nat.zero_le _)
      (mem_univ i)) L2)
  have hJe : ∀ i, u ∉ L i → ∀ x y, ed s(x, y) (L i) ≠ 0 → J.Adj x y := fun i hiu x y hxy => by
    have h1 : H.Adj x y := by
      by_contra h2
      have := hL.2 x y
      rw [ite_eq_right h2, sum_eq_zero_iff] at this
      exact hxy (this i (mem_univ i))
    obtain ⟨h2, h3⟩ := ed_mem hxy
    rcases (hH x y).1 h1 with h4 | h4 | h4
    · exact h4.1
    · exact absurd (h4.1 ▸ h2) hiu
    · exact absurd (h4.1 ▸ h3) hiu
  obtain ⟨A, B, T, U, k1, k2, k3, k4, k5, k6, k7, k8⟩ := pb_state hi hhu A0 B0 Lg
    (fun i hi' => by
      obtain ⟨e1, e2⟩ := p4 i ((hLgv i).1 hi').1
      rw [e1, e2]; exact ⟨(hL.1 i).1, ((hLgv i).1 hi').1, rfl⟩)
    (fun i hi' U hU => by
      obtain ⟨e1, e2⟩ := (hLgv i).1 hi'
      rw [(p4 i e1).1]
      refine pb_find hi he mx (hL.1 i).1 e1 (hJe i e1) U ?_
      rw [← hOm]
      omega) Lg subset_rfl
  have hE1 : ∀ v, ∑ j, en (some v) [h (j, false), h (j, true)] =
      if v ∈ univ.image h then 1 else 0 := fun v => by
    have c1 : ∀ j, en (some v) [h (j, false), h (j, true)] =
        ∑ b : Bool, if h (j, b) = v then 1 else 0 := fun j => by
      rw [Fintype.sum_bool]
      by_cases c2 : h (j, false) = v <;> by_cases c3 : h (j, true) = v <;> simp [en, c2, c3]
    rw [sum_congr rfl fun j _ => c1 j, ← Fintype.sum_prod_type (f := fun s : Fin t × Bool =>
      if h s = v then 1 else 0)]
    split_ifs with h1
    · obtain ⟨s, -, rfl⟩ := mem_image.1 h1
      simp [hi.eq_iff]
    · exact sum_eq_zero fun s _ => ite_eq_right fun h2 => h1 (mem_image.2 ⟨s, mem_univ s, h2⟩)
  have hE2 : ∀ a b, ∑ j, ed s(a, b) [h (j, false), h (j, true)] =
      if ∃ s : Fin t × Bool, a = h s ∧ b = h (s.1, !s.2) then 1 else 0 := fun a b => by
    have c1 : ∀ j, ed s(a, b) [h (j, false), h (j, true)] =
        ∑ c : Bool, if a = h (j, c) ∧ b = h (j, !c) then 1 else 0 := fun j => by
      have c2 : h (j, false) ≠ h (j, true) := (hM j).ne
      simp only [ed, lk, List.head?_cons, List.head?_nil, Option.map_some, Option.map_none,
        Option.some.injEq, Sym2.eq_iff, Fintype.sum_bool, Bool.not_true, Bool.not_false]
      by_cases c3 : a = h (j, false) ∧ b = h (j, true)
      · obtain ⟨rfl, rfl⟩ := c3; simp [c2]
      · by_cases c4 : a = h (j, true) ∧ b = h (j, false)
        · obtain ⟨rfl, rfl⟩ := c4; simp [c2.symm]
        · have c5 : ¬ (h (j, false) = a ∧ h (j, true) = b ∨ h (j, false) = b ∧ h (j, true) = a) := by
            rintro (⟨c5, c6⟩ | ⟨c5, c6⟩)
            exacts [c3 ⟨c5.symm, c6.symm⟩, c4 ⟨c6.symm, c5.symm⟩]
          simp [c3, c4, c5]
    rw [sum_congr rfl fun j _ => c1 j, ← Fintype.sum_prod_type (f := fun s : Fin t × Bool =>
      if a = h s ∧ b = h (s.1, !s.2) then 1 else 0)]
    split_ifs with h1
    · obtain ⟨s, rfl, rfl⟩ := h1
      rw [sum_eq_single s (fun s' _ h2 => ite_eq_right fun h3 => h2 (hi h3.1).symm) (by simp)]
      simp
    · exact sum_eq_zero fun s _ => ite_eq_right fun h2 => h1 ⟨s, h2⟩
  have hSB : ∀ i ∈ S, A i = L i ∧ B i = [] := fun i hi' => by
    obtain ⟨e1, e2⟩ := (hSv i).1 hi'
    obtain ⟨e3, e4⟩ := k2 i fun h' => e2 ((hLgv i).1 h').2
    obtain ⟨e5, e6⟩ := p4 i e1
    exact ⟨e3.trans e5, e4.trans e6⟩
  have hTn : #{j | T j ≠ []} + #Lg = t := by
    have c1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin t)))
      (p := fun j => T j = [])
    rw [card_univ, Fintype.card_fin, card_filter, k6] at c1
    have c2 : #{j | T j ≠ []} = #{j | ¬ T j = []} := rfl
    omega
  have hU1 : #{j ∈ U | T j ≠ []} ≤ #Lg := by
    have c1 := card_filter_add_card_filter_not (s := U) (p := fun j => T j = [])
    have c2 : #{j ∈ U | T j = []} = #Lg := by
      rw [← k6, ← card_filter]
      congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro c3
      by_contra c4
      rw [k4 j c4] at c3
      simp at c3
    have c3 : #{j ∈ U | T j ≠ []} = #{j ∈ U | ¬ T j = []} := rfl
    omega
  refine pb_fin hu A B T S O (by rw [hOv, hu0]; simp) (fun i => ?_) (fun i hi' => (hSB i hi').2)
    (fun i i' h1 h2 h3 h4 => ?_) k5 (fun v hv => ?_) (fun a b ha hb => ?_) ?_
    (r := 7 * t / 8 + #Lg) (q := (D + 2) / 2) (fun i hi' => ?_) (fun v => ?_) ?_
  · by_cases h1 : i ∈ Lg
    · obtain ⟨e1, e2, e3, -⟩ := k3 i h1
      exact ⟨e1, e2, e3⟩
    · obtain ⟨e1, e2⟩ := k2 i h1
      rw [e1, e2]; exact ⟨p1 i, p2 i, p3 i⟩
  · have key : ∀ i, i ∉ S → B i = [] → en (some u) (L i) ≠ 0 := fun i h1 h2 => by
      by_cases h3 : i ∈ Lg
      · exact absurd h2 (k3 i h3).2.2.2
      · by_cases h4 : u ∈ L i
        · exact p5 i h4 ((k2 i h3).2 ▸ h2)
        · exact absurd ((hSv i).2 ⟨h4, fun h5 => h3 ((hLgv i).2 ⟨h4, h5⟩)⟩) h1
    by_contra h5
    have h6 := key i h1 h3
    have h7 := key i' h2 h4
    have h8 := sum_le_sum_of_subset (f := fun i => en (some u) (L i))
      (subset_univ ({i, i'} : Finset ι))
    rw [sum_pair h5] at h8
    omega
  · rw [k7, hE1, sum_congr rfl fun i _ => p6 i v hv, sum_add_distrib, L1 v hv, hL.2 u v]
    by_cases h1 : v ∈ univ.image h
    · obtain ⟨s, -, rfl⟩ := mem_image.1 h1
      have h2 : ¬ H.Adj u (h s) := by
        rw [hH]
        rintro (h2 | h2 | h2)
        · exact hJu _ h2.1
        · exact h2.2.2.2 s rfl
        · exact hhu s h2.1
      rw [ite_eq_right h2, ite_eq_left h1, ite_eq_right fun h3 =>
        Nat.not_odd_iff_even.2 (he s) ((hOv _).1 h3)]
    · have h3 : ∀ s, h s ≠ v := fun s hs => h1 (mem_image.2 ⟨s, mem_univ s, hs⟩)
      rw [ite_eq_right h1]
      by_cases h4 : Even (J.degree v)
      · rw [ite_eq_left ((hH u v).2 (.inr (.inl ⟨rfl, hv, h4, h3⟩))),
          ite_eq_right fun h5 => Nat.not_odd_iff_even.2 h4 ((hOv v).1 h5)]
      · have h2 : ¬ H.Adj u v := by
          rw [hH]
          rintro (h2 | h2 | h2)
          · exact hJu _ h2.1
          · exact h4 h2.2.2.1
          · exact hv h2.1
        rw [ite_eq_right h2, ite_eq_left ((hOv v).2 (Nat.not_even_iff_odd.1 h4))]
  · rw [k8, hE2, sum_congr rfl fun i _ => p7 i a b ha hb, hL.2 a b]
    have h1 : J.Adj a b ↔ G.Adj a b := by rw [hJ]; simp [ha, hb]
    have h2 := hH a b
    by_cases h3 : ∃ s : Fin t × Bool, a = h s ∧ b = h (s.1, !s.2)
    · have h4 : G.Adj a b := by
        rw [← h1]
        obtain ⟨⟨j, _ | _⟩, rfl, rfl⟩ := h3
        exacts [hM j, (hM j).symm]
      have h5 : ¬ H.Adj a b := by
        rw [h2]
        rintro (h5 | h5 | h5)
        exacts [h5.2 h3, ha h5.1, hb h5.1]
      rw [ite_eq_right h5, ite_eq_left h3, ite_eq_left h4]
    · have h5 : H.Adj a b ↔ G.Adj a b := by
        rw [h2, ← h1]
        constructor
        · rintro (h5 | h5 | h5)
          exacts [h5.1, absurd h5.1 ha, absurd h5.1 hb]
        · exact fun h5 => .inl ⟨h5, h3⟩
      rw [ite_eq_right h3, add_zero]
      by_cases h6 : G.Adj a b
      · rw [ite_eq_left h6, ite_eq_left (h5.2 h6)]
      · rw [ite_eq_right h6, ite_eq_right fun h7 => h6 (h5.1 h7)]
  · omega
  · obtain ⟨e1, e2⟩ := (hSv i).1 hi'
    rw [(hSB i hi').1]
    have c1 : ({j | T j ≠ [] ∧ ¬ (L i).Disjoint (T j)} : Finset (Fin t)) ⊆
        ({s | h s ∈ L i} : Finset (Fin t × Bool)).image Prod.fst ∪ {j ∈ U | T j ≠ []} := by
      intro j hj
      obtain ⟨-, c2, c3⟩ := mem_filter.1 hj
      by_cases c4 : j ∈ U
      · exact mem_union_right _ (mem_filter.2 ⟨c4, c2⟩)
      · rw [k4 j c4, List.disjoint_left] at c3
        push Not at c3
        obtain ⟨v, c5, c6⟩ := c3
        refine mem_union_left _ (mem_image.2 ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at c6
        rcases c6 with rfl | rfl
        · exact ⟨(j, false), by simpa using c5, rfl⟩
        · exact ⟨(j, true), by simpa using c5, rfl⟩
    have c2 := (card_le_card c1).trans (card_union_le _ _)
    have c3 : #(({s | h s ∈ L i} : Finset (Fin t × Bool)).image Prod.fst) ≤ _ := card_image_le
    omega
  · by_cases hv : v = u
    · rw [card_eq_zero.2]
      · exact Nat.zero_le _
      · rw [filter_eq_empty_iff]
        intro i hi' h1
        rw [(hSB i hi').1, hv] at h1
        exact ((hSv i).1 hi').1 h1
    · have c1 : #{i ∈ S | v ∈ A i} ≤ #{i | v ∈ L i} := card_le_card fun i hi' => by
        obtain ⟨c2, c3⟩ := mem_filter.1 hi'
        rw [(hSB i c2).1] at c3
        exact mem_filter.2 ⟨mem_univ i, c3⟩
      have := f2 v hv
      omega
  · omega

theorem pc_alt {V : Type*} (W : Finset V) (l : List V)
    (h : ∀ x y, ed s(x, y) l ≠ 0 → x ∈ W ∨ y ∈ W) :
    l.countP (· ∉ W) ≤ l.countP (· ∈ W) + if ∃ x, l.head? = some x ∧ x ∉ W then 1 else 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := ih fun a b hab => h a b (by rw [ed]; omega)
    rw [List.countP_cons, List.countP_cons]
    rcases l with _ | ⟨y, l⟩
    · by_cases hx : x ∈ W <;> simp [hx]
    · have h2 := h x y (by rw [ed]; simp [lk])
      by_cases hx : x ∈ W
      · have h3 : (if ∃ v, (y :: l).head? = some v ∧ v ∉ W then 1 else 0) ≤ 1 := by
          split_ifs <;> omega
        simp only [hx, not_true_eq_false, decide_false, decide_true, ite_true]
        simp only [Bool.false_eq_true, ite_false]
        omega
      · have hy : y ∈ W := h2.resolve_left hx
        simp [hy] at h1
        simp [hx, hy]
        omega

theorem pc_count {V : Type*} (W : Finset V) {l : List V} (hl : l.Nodup)
    (h : ∀ x y, ed s(x, y) l ≠ 0 → x ∈ W ∨ y ∈ W) (F : Finset V) (hF : ∀ v ∈ F, v ∈ l) :
    #{v ∈ F | v ∉ W} ≤ #W + 1 := by
  have h1 := pc_alt W l h
  have h2 : #{v ∈ F | v ∉ W} ≤ l.countP (· ∉ W) := by
    rw [List.countP_eq_length_filter]
    refine (card_le_card fun v hv => ?_).trans (List.toFinset_card_le _)
    rw [mem_filter] at hv
    simp [hF v hv.1, hv.2]
  have h3 : l.countP (· ∈ W) ≤ #W := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter _)]
    exact card_le_card fun v hv => by simp at hv; exact hv.2
  split_ifs at h1 <;> omega

theorem pc_close {V : Type} [Fintype V] {G J H : SimpleGraph V} {u : V}
    (hu : ∀ v, v ≠ u → G.Adj u v) (hJ : ∀ x y, J.Adj x y ↔ x ≠ u ∧ y ≠ u ∧ G.Adj x y) {D : ℕ}
    (hD : ∀ v, J.degree v ≤ D) (W : Finset V) (hW : ∀ x y, J.Adj x y → x ∈ W ∨ y ∈ W)
    {ι : Type} [Fintype ι] {L : ι → List V} (hL : Dec H L) (Y : Finset V) (huY : u ∉ Y)
    (hH : ∀ x y, H.Adj x y ↔ J.Adj x y ∨ (x = u ∧ y ∈ Y) ∨ (y = u ∧ x ∈ Y))
    (f2 : ∀ v, v ≠ u → ∑ i, en (some v) (L i) + (if v ∈ Y then 1 else 0) ≤ 2)
    (fu : ∑ i, en (some u) (L i) ≤ 1) (Z : Finset V)
    (hZ : ∀ v ∈ Z, v ≠ u ∧ v ∉ W ∧ v ∉ Y ∧ ∑ i, en (some v) (L i) = 0)
    (hc : 2 * #W + D + 4 ≤ 2 * #Z) (hι : 2 * Fintype.card ι ≤ Fintype.card V) :
    p G ≤ Fintype.card V / 2 := by
  have hJu : ∀ x, ¬ J.Adj u x := fun x h => ((hJ _ _).1 h).1 rfl
  have hHu : ∀ x, H.Adj u x ↔ x ∈ Y := fun x => by
    rw [hH]
    constructor
    · rintro (h | ⟨-, h⟩ | ⟨-, h⟩)
      exacts [absurd h (hJu x), h, absurd h huY]
    · exact fun h => .inr (.inl ⟨rfl, h⟩)
  have hHd : ∀ v, v ≠ u → H.degree v ≤ D + if v ∈ Y then 1 else 0 := fun v hv => by
    have h1 : H.neighborFinset v ⊆ J.neighborFinset v ∪ if v ∈ Y then {u} else ∅ := fun x hx => by
      rw [mem_neighborFinset, hH] at hx
      rw [mem_union, mem_neighborFinset]
      rcases hx with h | ⟨h, -⟩ | ⟨h, h'⟩
      exacts [.inl h, absurd h hv, .inr (by simp [h, h'])]
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at h2
    have := hD v
    split_ifs at h2 ⊢ <;> simp at h2 <;> omega
  choose A B a1 a2 a3 a4 a5 a6 a7 using fun i => cut u (hL.1 i).1
  have hAu : ∀ i, u ∉ A i := fun i h => a2 i (List.mem_append_left _ h)
  have hBu : ∀ i, u ∉ B i := fun i h => a2 i (List.mem_append_right _ h)
  have hne : ∀ i, ¬ (A i = [] ∧ B i = []) := fun i h => by
    by_cases h1 : u ∈ L i
    · have h2 := a6 i h1
      rw [h.1, h.2] at h2
      have h3 : en (some u) (L i) ≤ ∑ i, en (some u) (L i) :=
        single_le_sum (f := fun i => en (some u) (L i)) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have h4 : en (some u) (L i) = 2 := by rw [h2]; simp [en]
      omega
    · exact (hL.1 i).2 ((a7 i h1).1 ▸ h.1)
  have hAB : ∀ v, v ≠ u → ∑ i, (en (some v) (A i) + en (some v) (B i)) =
      ∑ i, en (some v) (L i) + if v ∈ Y then 1 else 0 := fun v hv => by
    rw [sum_congr rfl fun i _ => a3 i v hv, sum_add_distrib, hL.2]
    simp only [hHu]
  obtain ⟨st, s1, s2⟩ := starts (Ω := ι ⊕ ι) (Sum.elim A B) fun v => by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← sum_add_distrib]
    by_cases hv : v = u
    · subst hv
      rw [sum_eq_zero fun i _ => ?_]
      · omega
      · have h1 : en (some v) (A i) = 0 := by_contra fun h => hAu i (en_mem h)
        have h2 : en (some v) (B i) = 0 := by_contra fun h => hBu i (en_mem h)
        omega
    · rw [hAB v hv]; exact f2 v hv
  obtain ⟨z, hz⟩ : ∃ z : ι → Option V, ∀ i, z i = st (.inl i) := ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ι → Option V, ∀ i, y i = st (.inr i) := ⟨_, fun _ => rfl⟩
  have z1 : ∀ i, en (z i) (A i) ≠ 0 := fun i => by rw [hz]; exact s1 (.inl i)
  have y1 : ∀ i, en (y i) (B i) ≠ 0 := fun i => by rw [hy]; exact s1 (.inr i)
  have zy : ∀ v, ∑ i, (hit (z i) v + hit (y i) v) ≤ 1 := fun v => by
    have := s2 v
    rw [Fintype.sum_sum_type, ← sum_add_distrib] at this
    simpa only [hz, hy] using this
  have z0 : ∀ i, z i = none ↔ A i = [] := fun i => by
    constructor
    · intro h; have := z1 i; rw [h] at this; exact en_none.1 this
    · intro h; have := z1 i; rw [h] at this
      rcases h1 : z i with _ | a
      · rfl
      · rw [h1, en_nil] at this; exact absurd rfl this
  have y0 : ∀ i, y i = none ↔ B i = [] := fun i => by
    constructor
    · intro h; have := y1 i; rw [h] at this; exact en_none.1 this
    · intro h; have := y1 i; rw [h] at this
      rcases h1 : y i with _ | a
      · rfl
      · rw [h1, en_nil] at this; exact absurd rfl this
  have zu : ∀ i, z i ≠ some u := fun i h => hAu i (en_mem (h ▸ z1 i))
  have yu : ∀ i, y i ≠ some u := fun i h => hBu i (en_mem (h ▸ y1 i))
  obtain ⟨F, hF⟩ : ∃ F : Finset V, ∀ v, v ∈ F ↔ v ≠ u ∧ ∑ i, (hit (z i) v + hit (y i) v) = 0 :=
    ⟨univ.filter fun v => v ≠ u ∧ ∑ i, (hit (z i) v + hit (y i) v) = 0, fun v => by
      rw [mem_filter]; exact and_iff_right (mem_univ v)⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset ι, ∀ i, i ∈ S ↔ A i = [] ∨ B i = [] :=
    ⟨univ.filter fun i => A i = [] ∨ B i = [], fun i => by
      rw [mem_filter]; exact and_iff_right (mem_univ i)⟩
  have hFS : #F + 2 * Fintype.card ι + 1 = Fintype.card V + #S := by
    have h1 : ∑ v, ∑ i, (hit (z i) v + hit (y i) v) + #S = 2 * Fintype.card ι := by
      rw [sum_comm]
      have h2 : #S = ∑ i, if i ∈ S then 1 else 0 := by simp
      rw [h2, ← sum_add_distrib, ← card_univ, card_eq_sum_ones, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have h3 := sum_hit (z i)
      have h4 := sum_hit (y i)
      have h5 := hne i
      rw [sum_add_distrib]
      simp only [z0, y0] at h3 h4
      simp only [hS]
      split_ifs at * <;> simp_all
    have h2 : #F + ∑ v, ∑ i, (hit (z i) v + hit (y i) v) + 1 = Fintype.card V := by
      have h3 : ∀ v, (if v ∈ F then 1 else 0) + ∑ i, (hit (z i) v + hit (y i) v) +
          (if v = u then 1 else 0) = 1 := fun v => by
        by_cases hv : v = u
        · subst hv
          simp [hF, hit_zero.2 (zu _), hit_zero.2 (yu _)]
        · have := zy v
          simp only [hF, hv, ne_eq, not_false_eq_true, true_and, ite_false]
          split_ifs <;> omega
      have h4 := sum_congr rfl fun v (_ : v ∈ (univ : Finset V)) => h3 v
      rw [sum_add_distrib, sum_add_distrib] at h4
      simpa using h4
    omega
  obtain ⟨S', hS', hc1, hc2, hc3⟩ : ∃ S' ⊆ S, #S' ≤ #F ∧ #S ≤ #S' + 1 ∧ (#S' = #F ∨ S' = S) := by
    by_cases h : #S ≤ #F
    · exact ⟨S, Subset.rfl, h, by omega, .inr rfl⟩
    · obtain ⟨i, hi⟩ : S.Nonempty := card_pos.1 (by omega)
      have := card_erase_of_mem hi
      exact ⟨S.erase i, erase_subset _ _, by omega, by omega, .inl (by omega)⟩
  have hABl : ∀ i ∈ S, ∀ x y, ed s(x, y) (A i ++ B i) ≠ 0 → x ∈ W ∨ y ∈ W := fun i hi x y h => by
    have h1 : ed s(x, y) (A i ++ B i) = ed s(x, y) (A i) + ed s(x, y) (B i) := by
      rcases (hS i).1 hi with h | h <;> simp [h, ed]
    have h2 := ed_mem h
    have hx : x ≠ u := fun h' => a2 i (h' ▸ h2.1)
    have hy' : y ≠ u := fun h' => a2 i (h' ▸ h2.2)
    rw [h1, a4 i x y hx hy'] at h
    have h3 : H.Adj x y := by
      by_contra h3
      have h4 := hL.2 x y
      rw [ite_eq_right h3, sum_eq_zero_iff] at h4
      exact h (h4 i (mem_univ i))
    rcases (hH x y).1 h3 with h4 | ⟨h4, -⟩ | ⟨h4, -⟩
    exacts [hW x y h4, absurd h4 hx, absurd h4 hy']
  have hABL : ∀ i v, v ∈ A i ++ B i → v ∈ L i := fun i v hv => by
    by_cases h : u ∈ L i
    · rw [a6 i h]; simp at hv ⊢; tauto
    · have := a7 i h; simpa [this.1, this.2] using hv
  have hZF : Z ⊆ {v ∈ F | v ∉ W} := fun v hv => by
    obtain ⟨h1, h2, h3, h4⟩ := hZ v hv
    rw [mem_filter, hF]
    refine ⟨⟨h1, sum_eq_zero fun i _ => ?_⟩, h2⟩
    have h5 := hAB v h1
    rw [h4, ite_eq_right h3, Nat.add_zero, sum_eq_zero_iff] at h5
    have h6 := h5 i (mem_univ i)
    have h7 : z i ≠ some v := fun h => z1 i (by rw [h]; omega)
    have h8 : y i ≠ some v := fun h => y1 i (by rw [h]; omega)
    rw [hit_zero.2 h7, hit_zero.2 h8, Nat.add_zero]
  obtain ⟨φ, φi, hφ⟩ := avoid (α := {i // i ∈ S'}) (β := {v // v ∈ F})
    (fun i v => v.1 ∈ A i.1 ++ B i.1) (r := #{v ∈ F | v ∈ W} + (#W + 1)) (q := (D + 2) / 2)
    (fun i => by
      rw [← card_map (.subtype (· ∈ F))]
      refine le_trans ?_ (Nat.add_le_add_left (pc_count W (a1 i.1) (hABl i.1 (hS' i.2))
        {v ∈ F | v ∈ A i.1 ++ B i.1} fun v hv => (mem_filter.1 hv).2) _)
      refine le_trans (card_le_card fun v hv => ?_) (card_union_le _ _)
      obtain ⟨w, hw, rfl⟩ := mem_map.1 hv
      have h1 : w.1 ∈ A i.1 ++ B i.1 := by simpa using hw
      have h2 := w.2
      simp only [Function.Embedding.subtype_apply, mem_union, mem_filter]
      tauto)
    (fun v => by
      have h1 := thru hL v.1
      have h2 := ((hF v.1).1 v.2).1
      have h3 := hHd v.1 h2
      have h4 := f2 v.1 h2
      have h5 : #{i | v.1 ∈ L i} ≤ (D + 2) / 2 := by omega
      refine le_trans ?_ h5
      rw [← card_map (.subtype (· ∈ S'))]
      refine card_le_card fun i hi => ?_
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
      have h6 : v.1 ∈ A j.1 ++ B j.1 := by simpa using hj
      simpa using hABL j.1 v.1 h6)
    (by
      have h1 := card_filter_add_card_filter_not (s := F) (p := (· ∈ W))
      have h2 := card_le_card hZF
      rw [Fintype.card_coe]
      omega)
    (by simpa using hc1)
  let A' : ι → List V := fun i => if A i = [] then B i else A i
  let z' : ι → Option V := fun i => if A i = [] then y i else z i
  let B' : ι → List V := fun i => if h : i ∈ S' then [(φ ⟨i, h⟩).1] else
    if A i = [] then [] else B i
  let y' : ι → Option V := fun i => if h : i ∈ S' then some (φ ⟨i, h⟩).1 else
    if A i = [] then none else y i
  have hφF : ∀ i h, (φ ⟨i, h⟩).1 ∈ F := fun i h => (φ ⟨i, h⟩).2
  have hhit : ∀ i v, hit (z' i) v + hit (y' i) v = hit (z i) v + hit (y i) v +
      if ∃ h : i ∈ S', (φ ⟨i, h⟩).1 = v then 1 else 0 := fun i v => by
    by_cases h : i ∈ S'
    · rcases (hS i).1 (hS' h) with h1 | h1
      · simp [z', y', h, h1, (z0 i).2 h1]
      · by_cases h2 : A i = []
        · exact absurd ⟨h2, h1⟩ (hne i)
        · simp [z', y', h, h2, (y0 i).2 h1]
    · by_cases h1 : A i = []
      · simp [z', y', h, h1, (z0 i).2 h1]
      · simp [z', y', h, h1]
  have hsum : ∀ v, ∑ i, (if ∃ h : i ∈ S', (φ ⟨i, h⟩).1 = v then 1 else 0) =
      if ∃ i h, (φ ⟨i, h⟩).1 = v then 1 else 0 := fun v => by
    split_ifs with h
    · obtain ⟨i, h, rfl⟩ := h
      rw [sum_eq_single i, ite_eq_left ⟨h, rfl⟩]
      · intro j _ hj
        refine ite_eq_right ?_
        rintro ⟨h1, h2⟩
        exact hj (congrArg Subtype.val (φi (Subtype.ext h2)))
      · simp
    · exact sum_eq_zero fun i _ => ite_eq_right fun ⟨h1, h2⟩ => h ⟨i, h1, h2⟩
  have hcov : ∀ v, ∑ i, (hit (z' i) v + hit (y' i) v) = ∑ i, (hit (z i) v + hit (y i) v) +
      if ∃ i h, (φ ⟨i, h⟩).1 = v then 1 else 0 := fun v => by
    rw [sum_congr rfl fun i _ => hhit i v, sum_add_distrib, hsum]
  have hyn : ∀ i, y' i = none → i ∈ S ∧ i ∉ S' := fun i h => by
    by_cases h1 : i ∈ S'
    · simp [y', h1] at h
    · refine ⟨(hS i).2 ?_, h1⟩
      by_cases h2 : A i = []
      · exact .inl h2
      · simp only [y', h1, h2, dite_false, ite_false] at h
        exact .inr ((y0 i).1 h)
  refine glue hu (#F - #S') (κ := ι) (A := A') (B := B') (z := z') (y := y')
    ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun v => ?_,
      fun a b ha hb => ?_⟩ ?_ ?_ ?_
  · by_cases h : i ∈ S'
    · have h1 := hφ ⟨i, h⟩
      have h2 : A' i = A i ++ B i := by
        rcases (hS i).1 (hS' h) with h3 | h3
        · simp [A', h3]
        · by_cases h4 : A i = [] <;> simp [A', h3, h4]
      rw [h2]
      simp only [B', h, dite_true]
      rw [List.nodup_append]
      refine ⟨a1 i, by simp, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb
      subst hb
      exact fun h' => h1 (h' ▸ ha)
    · by_cases h1 : A i = []
      · simpa [A', B', h, h1] using a1 i
      · simpa [A', B', h, h1] using a1 i
  · have h1 : u ∉ A' i := by
      simp only [A']; split_ifs
      exacts [hBu i, hAu i]
    have h2 : u ∉ B' i := by
      simp only [B']; split_ifs with h h'
      · simpa using ((hF _).1 (hφF i h)).1.symm
      · simp
      · exact hBu i
    simp [h1, h2]
  · by_cases h1 : A i = []
    · intro h2
      simp only [z', h1, ite_true, y0] at h2
      exact hne i ⟨h1, h2⟩
    · simp [z', h1, z0]
  · by_cases h1 : A i = []
    · simpa [z', A', h1] using y1 i
    · simpa [z', A', h1] using z1 i
  · by_cases h : i ∈ S'
    · simp [y', B', h, en]
    · by_cases h1 : A i = []
      · simp [y', B', h, h1, en]
      · simpa [y', B', h, h1] using y1 i
  · rw [hcov]
    split_ifs with h
    · obtain ⟨i, h, rfl⟩ := h
      rw [((hF _).1 (hφF i h)).2]
    · exact zy v
  · have h1 : ∀ i, ed s(a, b) (A' i) + ed s(a, b) (B' i) = ed s(a, b) (L i) := fun i => by
      rw [← a4 i a b ha hb]
      by_cases h : i ∈ S'
      · rcases (hS i).1 (hS' h) with h3 | h3
        · simp [A', B', h, h3, ed, lk]
        · by_cases h4 : A i = [] <;> simp [A', B', h, h3, h4, ed, lk]
      · by_cases h1 : A i = [] <;> simp [A', B', h, h1, ed]
    rw [sum_congr rfl fun i _ => h1 i, hL.2]
    refine if_congr ?_ rfl rfl
    rw [hH, hJ]
    tauto
  · have h1 : ({x | x ≠ u ∧ ∑ i, (hit (z' i) x + hit (y' i) x) = 0} : Finset V) =
        F \ univ.image fun i : {i // i ∈ S'} => (φ i).1 := by
      ext v
      rw [mem_filter, mem_sdiff, hF, hcov]
      simp only [mem_univ, true_and, mem_image, Subtype.exists, Nat.add_eq_zero_iff,
        ite_eq_right_iff, one_ne_zero, imp_false]
      tauto
    rw [h1, card_sdiff_of_subset, card_image_of_injective _ fun a b h => φi (Subtype.ext h)]
    · simp
    · intro v hv
      obtain ⟨i, -, rfl⟩ := mem_image.1 hv
      exact (φ i).2
  · have h1 := card_sdiff_of_subset hS'
    refine (card_le_card fun i hi => ?_).trans (h1.le.trans (by omega))
    exact mem_sdiff.2 (hyn i (mem_filter.1 hi).2)
  · intro h i hi
    rcases hc3 with h1 | h1
    · omega
    · have := hyn i hi
      rw [h1] at this
      exact this.2 this.1

theorem propC (lovasz : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      #{v : W | Even (H.degree v)} ≤ 1 → ∃ k ≤ Fintype.card W / 2, Splits H k)
    {V : Type} [Fintype V] {G J : SimpleGraph V} {u : V} (hu : ∀ v, v ≠ u → G.Adj u v)
    (hJ : ∀ x y, J.Adj x y ↔ x ≠ u ∧ y ≠ u ∧ G.Adj x y) {D : ℕ} (hD : ∀ v, J.degree v ≤ D)
    (W : Finset V) (huW : u ∉ W) (hOW : ∀ v, Odd (J.degree v) → v ∈ W)
    (hW : ∀ x y, J.Adj x y → x ∈ W ∨ y ∈ W) (hn : 4 * #W + D + 12 ≤ Fintype.card V) :
    p G ≤ Fintype.card V / 2 := by
  obtain ⟨R, hR⟩ : ∃ R : Finset V, ∀ v, v ∈ R ↔ v ≠ u ∧ v ∉ W ∧ J.degree v ≠ 0 :=
    ⟨univ.filter fun v => v ≠ u ∧ v ∉ W ∧ J.degree v ≠ 0, by simp⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset V, ∀ v, v ∈ S ↔ v ≠ u ∧ v ∉ W ∧ J.degree v = 0 :=
    ⟨univ.filter fun v => v ≠ u ∧ v ∉ W ∧ J.degree v = 0, by simp⟩
  have hdeg : ∀ x y, J.Adj x y → J.degree x ≠ 0 := fun x y h =>
    ((J.degree_pos_iff_exists_adj x).2 ⟨y, h⟩).ne'
  obtain ⟨ρ, hρ⟩ : ∃ ρ : V → ℕ, ρ.Injective :=
    ⟨fun v => (Fintype.equivFin V v).val, fun a b h => (Fintype.equivFin V).injective (Fin.ext h)⟩
  have hg : ∀ v ∈ R, ∃ w, J.Adj v w ∧ ∀ x, J.Adj v x → ρ w ≤ ρ x := fun v hv => by
    obtain ⟨w, hw⟩ := (J.degree_pos_iff_exists_adj v).1 (Nat.pos_of_ne_zero ((hR v).1 hv).2.2)
    obtain ⟨w, h1, h2⟩ := exists_min_image (J.neighborFinset v) ρ ⟨w, by simpa using hw⟩
    exact ⟨w, by simpa using h1, fun x hx => h2 x (by simpa using hx)⟩
  choose! g g1 g2 using hg
  have gW : ∀ v ∈ R, g v ∈ W := fun v hv =>
    (hW _ _ (g1 v hv)).resolve_left ((hR v).1 hv).2.1
  obtain ⟨t, h, hi, h1, h2, h3⟩ := maxpairs R fun x y => g x = g y
  have hj : ∀ j b, g (h (j, b)) = g (h (j, false)) := fun j b => by
    cases b
    · rfl
    · exact (h2 j).symm
  have hnX : #R ≤ 2 * t + #W := by
    have h4 : #(univ.image h) = 2 * t := by
      rw [card_image_of_injective _ hi]; simp [mul_comm]
    have h5 : #(R \ univ.image h) ≤ #W := card_le_card_of_injOn g
      (fun v hv => gW v (mem_sdiff.1 hv).1) fun x hx y hy hxy => by
        simp only [coe_sdiff, Set.mem_sdiff, mem_coe, mem_image, mem_univ, true_and,
          not_exists] at hx hy
        by_contra h6
        exact h3 x hx.1 y hy.1 hx.2 hy.2 h6 hxy
    have h6 := card_sdiff_add_card (s := R) (t := univ.image h)
    have h7 := card_le_card (subset_union_left (s₁ := R) (s₂ := univ.image h))
    omega
  have hcard : Fintype.card V = 1 + #W + #S + #R := by
    have h4 : ∀ v : V, 1 = (if v = u then 1 else 0) + (if v ∈ W then 1 else 0) +
        (if v ∈ S then 1 else 0) + if v ∈ R then 1 else 0 := fun v => by
      simp only [hS, hR]
      by_cases a : v = u
      · subst a; simp [huW]
      · by_cases b : v ∈ W
        · simp [a, b]
        · by_cases c : J.degree v = 0 <;> simp [a, b, c]
    rw [← card_univ, card_eq_sum_ones, sum_congr rfl fun v _ => h4 v]
    simp only [sum_add_distrib]
    simp
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset V, ∀ v, v ∈ Q ↔ v ∉ S := ⟨Sᶜ, by simp⟩
  have hQS : #Q + #S = Fintype.card V := by
    rw [← card_compl_add_card S]
    congr 2; ext v; simp [hQ]
  obtain ⟨Y, hY⟩ : ∃ Y : Finset V, ∀ v, v ∈ Y ↔ v ≠ u ∧ v ∈ Q ∧ Even (J.degree v) ∧ ∀ s, h s ≠ v :=
    ⟨univ.filter fun v => v ≠ u ∧ v ∈ Q ∧ Even (J.degree v) ∧ ∀ s, h s ≠ v, fun v => by
      rw [mem_filter]; exact and_iff_right (mem_univ v)⟩
  have huY : u ∉ Y := fun h => ((hY u).1 h).1 rfl
  let H : SimpleGraph V :=
    { Adj := fun x y => J.Adj x y ∨ (x = u ∧ y ∈ Y) ∨ (y = u ∧ x ∈ Y)
      symm := ⟨fun x y h => by rcases h with h | h | h; exacts [.inl h.symm, .inr (.inr h), .inr (.inl h)]⟩
      loopless := ⟨fun x h => by
        rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
        exacts [J.irrefl h, huY (h ▸ h'), huY (h ▸ h')]⟩ }
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph V,
      ∀ x y, H.Adj x y ↔ J.Adj x y ∨ (x = u ∧ y ∈ Y) ∨ (y = u ∧ x ∈ Y) := ⟨H, fun _ _ => Iff.rfl⟩
  have hHd : ∀ v, v ≠ u → H.degree v = J.degree v + if v ∈ Y then 1 else 0 := fun v hv => by
    have h4 : H.neighborFinset v = J.neighborFinset v ∪ if v ∈ Y then {u} else ∅ := by
      ext x
      rw [mem_union, mem_neighborFinset, mem_neighborFinset, hH]
      split_ifs with h5 <;> simp [h5, hv]
    rw [← card_neighborFinset_eq_degree, h4, card_union_of_disjoint, card_neighborFinset_eq_degree]
    · split_ifs <;> simp
    · split_ifs
      · rw [disjoint_singleton_right, mem_neighborFinset, hJ]; tauto
      · simp
  have hR' : ∀ s, h s ≠ u ∧ h s ∉ W ∧ J.degree (h s) ≠ 0 := fun s => (hR _).1 (h1 s)
  have hsY : ∀ s, h s ∉ Y := fun s h4 => ((hY _).1 h4).2.2.2 s rfl
  have hsE : ∀ s, Even (J.degree (h s)) := fun s =>
    Nat.not_odd_iff_even.1 fun h4 => (hR' s).2.1 (hOW _ h4)
  have hsQ : ∀ s, h s ∈ Q := fun s => (hQ _).2 fun h4 => (hR' s).2.2 ((hS _).1 h4).2.2
  obtain ⟨L, hL, l1, l2, l3, ε, l4⟩ := insertion lovasz H Q W (u := u)
    ((hQ u).2 fun h4 => ((hS u).1 h4).1 rfl) huW
    (fun v hv => (hQ v).2 fun h4 => ((hS v).1 h4).2.1 hv)
    (fun x y hxy => by
      rcases (hH x y).1 hxy with h4 | ⟨rfl, -⟩ | ⟨-, h4⟩
      · exact (hQ x).2 fun h5 => hdeg x y h4 ((hS x).1 h5).2.2
      · exact (hQ _).2 fun h4 => ((hS _).1 h4).1 rfl
      · exact ((hY x).1 h4).2.1)
    h hi (fun s => (hR' s).1) (fun s => (hR' s).2.1) (fun j => g (h (j, false)))
    (fun j => gW _ (h1 _))
    (fun j b => (hH _ _).2 (.inl (by rw [← hj j b]; exact (g1 _ (h1 _)).symm))) ρ hρ
    (fun j b x hx => by
      rcases (hH _ _).1 hx with h4 | ⟨-, h4⟩ | ⟨h4, -⟩
      · refine ⟨(hW _ _ h4).resolve_right (hR' _).2.1, ?_⟩
        rw [← hj j b]
        exact g2 _ (h1 _) x h4.symm
      · exact absurd h4 (hsY _)
      · exact absurd h4 (hR' _).1)
    (fun v hv hvu hvs => by
      rw [hHd v hvu]
      by_cases h4 : Even (J.degree v)
      · rw [ite_eq_left ((hY v).2 ⟨hvu, hv, h4, hvs⟩)]; exact h4.add_one
      · rw [ite_eq_right fun h5 => h4 ((hY v).1 h5).2.2.1]; exact Nat.not_even_iff_odd.1 h4)
    (fun s => by rw [hHd _ (hR' s).1, ite_eq_right (hsY s)]; exact hsE s)
  refine pc_close hu hJ hD W hW hL Y huY hH (fun v hv => ?_) l3
    (S ∪ univ.image fun j => h (j, ε j)) (fun v hv => ?_) ?_ ?_
  · by_cases h4 : v ∈ Q
    · by_cases h5 : ∀ s, h s ≠ v
      · rw [l2 v h4 hv h5]; split_ifs <;> omega
      · push Not at h5
        obtain ⟨⟨j, b⟩, rfl⟩ := h5
        rw [ite_eq_right (hsY _)]
        have h6 := l4 j
        rcases eq_or_ne b (ε j) with rfl | h7
        · omega
        · obtain rfl : b = !ε j := by revert h7; cases b <;> cases ε j <;> simp
          omega
    · rw [l1 v h4]; split_ifs <;> omega
  · rcases mem_union.1 hv with h4 | h4
    · have h5 := (hS v).1 h4
      have h6 : v ∉ Q := fun h6 => (hQ v).1 h6 h4
      exact ⟨h5.1, h5.2.1, fun h7 => h6 ((hY v).1 h7).2.1, l1 v h6⟩
    · obtain ⟨j, -, rfl⟩ := mem_image.1 h4
      exact ⟨(hR' _).1, (hR' _).2.1, hsY _, (l4 j).1⟩
  · rw [card_union_of_disjoint, card_image_of_injective _ fun a b h4 => by
      have := hi h4; simp at this; exact this.1]
    · rw [card_univ, Fintype.card_fin]; omega
    · rw [Finset.disjoint_left]
      intro v hv h4
      obtain ⟨j, -, rfl⟩ := mem_image.1 h4
      exact (hR' _).2.2 ((hS _).1 hv).2.2
  · rw [Fintype.card_fin]; omega

theorem splits_edges {V : Type*} [Fintype V] (G : SimpleGraph V) : ∃ k, Splits G k := by
  choose a b hab using fun e : G.edgeSet => Sym2.exists.1 ⟨e.1, rfl⟩
  have hG : ∀ e : G.edgeSet, G.Adj (a e) (b e) := fun e => by
    have := e.2; rwa [hab e] at this
  refine ⟨_, splits_of (κ := G.edgeSet) G (fun e => [a e, b e])
    (fun e => ⟨by simpa using (hG e).ne, by simp⟩) fun x y => ?_⟩
  have h1 : ∀ e : G.edgeSet, ed s(x, y) [a e, b e] = if e.1 = s(x, y) then 1 else 0 := fun e => by
    simp [ed, lk, hab e, Sym2.eq_swap]
  rw [sum_congr rfl fun e _ => h1 e]
  split_ifs with h
  · rw [sum_eq_single ⟨s(x, y), h⟩ (fun e _ he => ite_eq_right fun h' => he (Subtype.ext h'))
      (by simp)]
    simp
  · exact sum_eq_zero fun e _ => ite_eq_right fun h' => h (by have := e.2; rwa [h'] at this)

theorem path_number
    (lovasz : ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      #{v : W | Even (H.degree v)} ≤ 1 → ∃ k ≤ Fintype.card W / 2, Splits H k)
    (V : Type) [Fintype V] (G : SimpleGraph V) (u : V)
    (hu : ∀ v, v ≠ u → G.Adj u v)
    (hn : 449 * ((G.induce {v | v ≠ u}).maxDegree + 1) ≤ Fintype.card V) :
    p G = Fintype.card V / 2 := by
  refine le_antisymm ?_ (below (Nat.sInf_mem (s := {k | Splits G k}) (splits_edges G)) u hu)
  obtain ⟨D, hD⟩ : ∃ D, D = (G.induce {v | v ≠ u}).maxDegree := ⟨_, rfl⟩
  rw [← hD] at hn
  obtain ⟨J, hJ⟩ : ∃ J : SimpleGraph V, ∀ x y, J.Adj x y ↔ x ≠ u ∧ y ≠ u ∧ G.Adj x y :=
    ⟨{ Adj := fun x y => x ≠ u ∧ y ≠ u ∧ G.Adj x y
       symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
       loopless := ⟨fun _ h => G.irrefl h.2.2⟩ }, fun _ _ => Iff.rfl⟩
  have hJD : ∀ v, J.degree v ≤ D := fun v => by
    by_cases hv : v = u
    · have : J.degree v = 0 := by
        rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
        intro x hx
        rw [mem_neighborFinset, hJ] at hx
        exact hx.1 hv
      omega
    · rw [hD]
      refine le_trans ?_ ((G.induce {v | v ≠ u}).degree_le_maxDegree ⟨v, hv⟩)
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
        ← card_map (.subtype _)]
      refine card_le_card fun x hx => ?_
      rw [mem_neighborFinset, hJ] at hx
      exact mem_map.2 ⟨⟨x, hx.2.1⟩, by simpa using hx.2.2, rfl⟩
  by_cases hO : 12 * (D + 1) ≤ #{v | Odd (J.degree v)}
  · exact propA lovasz hu hJ hJD hO
  obtain ⟨t, h, hi, h1, h2, h3⟩ := maxpairs
    (univ.filter fun v => v ≠ u ∧ Even (J.degree v)) J.Adj
  simp only [mem_filter, mem_univ, true_and] at h1 h3
  by_cases ht : 50 * (D + 1) ≤ t
  · exact propB lovasz hu hJ hJD (not_le.1 hO) h hi (fun s => (h1 s).1) (fun s => (h1 s).2) h2
      (fun x y hx hy ex ey sx sy hxy => h3 x ⟨hx, ex⟩ y ⟨hy, ey⟩ sx sy hxy.ne hxy) ht
  refine propC lovasz hu hJ hJD (univ.filter (fun v => Odd (J.degree v)) ∪ univ.image h) ?_ ?_ ?_ ?_
  · rw [mem_union, mem_filter, mem_image]
    rintro (⟨-, h4⟩ | ⟨s, -, h4⟩)
    · obtain ⟨x, hx⟩ := (J.degree_pos_iff_exists_adj u).1 h4.pos
      exact ((hJ _ _).1 hx).1 rfl
    · exact (h1 s).1 h4
  · exact fun v hv => mem_union_left _ (mem_filter.2 ⟨mem_univ v, hv⟩)
  · intro x y hxy
    by_contra! h4
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_image, not_or, not_exists,
      Nat.not_odd_iff_even] at h4
    have h5 := (hJ x y).1 hxy
    exact h3 x ⟨h5.1, h4.1.1⟩ y ⟨h5.2.1, h4.2.1⟩ h4.1.2 h4.2.2 hxy.ne hxy
  · have h4 := card_union_le (univ.filter fun v => Odd (J.degree v)) (univ.image h)
    have h5 : #(univ.image h) = 2 * t := by
      rw [card_image_of_injective _ hi]; simp [mul_comm]
    omega

end Erdos583.DominatingVertex
