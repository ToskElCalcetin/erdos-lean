import Mathlib

namespace Erdos591.OddCycles

open Ordinal

def Dig : ℕ → Type
  | 0 => PUnit
  | n + 1 => ℕ × Dig n

def digLt : ∀ n, Dig n → Dig n → Prop
  | 0 => emptyRelation
  | n + 1 => Prod.Lex (· < ·) (digLt n)

instance digLt_wo : ∀ n, IsWellOrder (Dig n) (digLt n)
  | 0 => inferInstanceAs (IsWellOrder PUnit emptyRelation)
  | n + 1 =>
    haveI := digLt_wo n
    inferInstanceAs (IsWellOrder (ℕ × Dig n) (Prod.Lex (· < ·) (digLt n)))

def cons {n : ℕ} (m : ℕ) (y : Dig n) : Dig (n + 1) :=
  ((m, y) : ℕ × Dig n)

def dig : ∀ n, Dig n → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, x, 0 => x.1
  | n + 1, x, i + 1 => dig n x.2 i

def Big : ∀ n, Set (Dig n) → Prop
  | 0, S => S.Nonempty
  | n + 1, S => {m : ℕ | Big n {y | cons m y ∈ S}}.Infinite

theorem type_digLt (n : ℕ) : type (digLt n) = ω ^ (n : Ordinal.{0}) := by
  induction n with
  | zero =>
    have : type (digLt 0) = 1 := by
      change type (@emptyRelation PUnit) = 1
      rfl
    simpa using this
  | succ n ih =>
    have h : type (digLt (n + 1)) = type (digLt n) * type (α := ℕ) (· < ·) :=
      type_prod_lex (digLt n) ((· < ·) : ℕ → ℕ → Prop)
    rw [h, ih, type_nat_lt, Nat.cast_succ, opow_add, opow_one]

noncomputable def ot (n : ℕ) (S : Set (Dig n)) : Ordinal.{0} :=
  type (Subrel (digLt n) (· ∈ S))

theorem ot_mono {n : ℕ} {S T : Set (Dig n)} (h : S ⊆ T) : ot n S ≤ ot n T :=
  (RelEmbedding.ofMonotone (r := Subrel (digLt n) (· ∈ S)) (s := Subrel (digLt n) (· ∈ T))
    (fun x => ⟨x.1, h x.2⟩) (fun _ _ hab => hab)).ordinal_type_le

theorem ot_le (n : ℕ) (S : Set (Dig n)) : ot n S ≤ ω ^ (n : Ordinal.{0}) := by
  rw [← type_digLt]
  exact (RelEmbedding.ofMonotone (r := Subrel (digLt n) (· ∈ S)) (s := digLt n)
    (fun x => x.1) (fun _ _ hab => hab)).ordinal_type_le

theorem ot_eq_zero {n : ℕ} {S : Set (Dig n)} (h : ∀ x, x ∉ S) : ot n S = 0 := by
  have : IsEmpty {x // x ∈ S} := ⟨fun x => h x.1 x.2⟩
  exact type_eq_zero_of_empty _

def below (n : ℕ) (S : Set (Dig (n + 1))) (m : ℕ) : Set (Dig (n + 1)) :=
  {x | x ∈ S ∧ x.1 < m}

def slice (n : ℕ) (S : Set (Dig (n + 1))) (m : ℕ) : Set (Dig n) :=
  {y | cons m y ∈ S}

theorem digLt_succ {n : ℕ} {x y : Dig (n + 1)} :
    digLt (n + 1) x y ↔ x.1 < y.1 ∨ x.1 = y.1 ∧ digLt n x.2 y.2 :=
  Prod.lex_def

theorem below_succ (n : ℕ) (S : Set (Dig (n + 1))) (m : ℕ) :
    ot (n + 1) (below n S (m + 1)) ≤ ot (n + 1) (below n S m) + ot n (slice n S m) := by
  classical
  unfold ot
  rw [← type_sum_lex]
  have key : ∀ x : {x // x ∈ below n S (m + 1)}, ¬ x.1.1 < m → x.1.2 ∈ slice n S m := by
    intro x hx
    have h1 : x.1.1 < m + 1 := x.2.2
    have h2 : x.1.1 = m := by omega
    have h3 : ∀ a, x.1.1 = a → cons a x.1.2 ∈ S := by
      rintro _ rfl
      exact x.2.1
    exact h3 m h2
  refine (RelEmbedding.ofMonotone (fun x => if h : x.1.1 < m then
    Sum.inl ⟨x.1, x.2.1, h⟩ else Sum.inr ⟨x.1.2, key x h⟩) ?_).ordinal_type_le
  intro a b hab
  have hab' := digLt_succ.1 hab
  have ha : a.1.1 < m + 1 := a.2.2
  have hb : b.1.1 < m + 1 := b.2.2
  by_cases h1 : a.1.1 < m
  · by_cases h2 : b.1.1 < m
    · simp only [h1, h2, dite_true]
      exact Sum.Lex.inl hab
    · simp only [h1, h2, dite_true, dite_false]
      exact Sum.Lex.sep _ _
  · have h2 : ¬ b.1.1 < m := by
      rcases hab' with h | h <;> omega
    simp only [h1, h2, dite_false]
    refine Sum.Lex.inr ?_
    rcases hab' with h | h
    · omega
    · exact h.2

theorem ot_le_of_below {n : ℕ} {S : Set (Dig (n + 1))} {o : Ordinal.{0}}
    (h : ∀ m, ot (n + 1) (below n S m) < o) : ot (n + 1) S ≤ o := by
  refine le_of_forall_lt fun a ha => ?_
  obtain ⟨x, rfl⟩ := typein_surj _ ha
  refine lt_of_le_of_lt ?_ (h (x.1.1 + 1))
  have key : ∀ y : {y // Subrel (digLt (n + 1)) (· ∈ S) y x}, y.1.1.1 < x.1.1 + 1 := by
    intro y
    rcases digLt_succ.1 y.2 with h | h <;> omega
  exact (RelEmbedding.ofMonotone (r := Subrel (Subrel (digLt (n + 1)) (· ∈ S))
    (Subrel (digLt (n + 1)) (· ∈ S) · x)) (s := Subrel (digLt (n + 1)) (· ∈ below n S (x.1.1 + 1)))
    (fun y => ⟨y.1.1, y.1.2, key y⟩) (fun _ _ hab => hab)).ordinal_type_le

theorem big_of_ot (n : ℕ) : ∀ S : Set (Dig n), ot n S = ω ^ (n : Ordinal.{0}) → Big n S := by
  suffices H : ∀ S : Set (Dig n), ¬ Big n S → ot n S < ω ^ (n : Ordinal.{0}) by
    intro S hS
    by_contra hb
    exact absurd hS (H S hb).ne
  induction n with
  | zero =>
    intro S hS
    have h0 : ot 0 S = 0 := ot_eq_zero fun x hx => hS ⟨x, hx⟩
    rw [h0]
    simp
  | succ n ih =>
    intro S hS
    have hfin : {m : ℕ | Big n (slice n S m)}.Finite := by
      by_contra hc
      exact hS hc
    obtain ⟨M, hM⟩ := hfin.bddAbove
    have hP := isPrincipal_add_omega0_opow (n : Ordinal.{0})
    have hpos : (0 : Ordinal.{0}) < ω ^ (n : Ordinal.{0}) := opow_pos _ omega0_pos
    have c1 : ∀ m : ℕ, ot (n + 1) (below n S m) ≤ ω ^ (n : Ordinal.{0}) * m := by
      intro m
      induction m with
      | zero =>
        rw [ot_eq_zero fun x (hx : x ∈ below n S 0) => absurd hx.2 (Nat.not_lt_zero _)]
        exact zero_le
      | succ m im =>
        refine (below_succ n S m).trans ?_
        rw [Nat.cast_succ, mul_add, mul_one]
        exact add_le_add im (ot_le _ _)
    have c2 : ∀ j : ℕ, ∃ a < ω ^ (n : Ordinal.{0}),
        ot (n + 1) (below n S (M + 1 + j)) ≤ ω ^ (n : Ordinal.{0}) * (M + 1 : ℕ) + a := by
      intro j
      induction j with
      | zero => exact ⟨0, hpos, by simpa using c1 (M + 1)⟩
      | succ j ij =>
        obtain ⟨a, ha, hle⟩ := ij
        have hs : ot n (slice n S (M + 1 + j)) < ω ^ (n : Ordinal.{0}) := by
          refine ih _ fun hb => ?_
          have := hM hb
          omega
        refine ⟨a + ot n (slice n S (M + 1 + j)), hP ha hs, ?_⟩
        refine (below_succ n S (M + 1 + j)).trans ?_
        rw [← add_assoc]
        exact add_le_add hle le_rfl
    have c3 : ot (n + 1) S ≤ ω ^ (n : Ordinal.{0}) * (M + 2 : ℕ) := by
      refine ot_le_of_below fun m => ?_
      obtain ⟨a, ha, hle⟩ := c2 m
      have hsub : below n S m ⊆ below n S (M + 1 + m) := fun x hx => ⟨hx.1, by
        have := hx.2
        omega⟩
      refine ((ot_mono hsub).trans hle).trans_lt ?_
      have e : ((M + 2 : ℕ) : Ordinal.{0}) = ((M + 1 : ℕ) : Ordinal.{0}) + 1 := by
        push_cast
        rw [add_assoc, one_add_one_eq_two]
      rw [e, mul_add, mul_one]
      exact add_lt_add_right ha _
    refine c3.trans_lt ?_
    have e : ω ^ ((n + 1 : ℕ) : Ordinal.{0}) = ω ^ (n : Ordinal.{0}) * ω := by
      rw [Nat.cast_succ, opow_add, opow_one]
    rw [e]
    exact mul_lt_mul_of_pos_left (natCast_lt_omega0 _) hpos

def Good (n : ℕ) (x : Dig n) (c : ℕ) : Prop :=
  (∀ p < n, c < dig n x p) ∧ ∀ p p', p < p' → p' < n → dig n x p < dig n x p'

theorem good_cons {n m c : ℕ} {x : Dig n} (hm : c < m) (h : Good n x m) :
    Good (n + 1) (cons m x) c := by
  constructor
  · rintro (_ | p) hp
    · exact hm
    · exact hm.trans (h.1 p (by omega))
  · rintro (_ | p) (_ | p') h1 h2
    · omega
    · exact h.1 p' (by omega)
    · omega
    · exact h.2 p p' (by omega) (by omega)

theorem pick (s : ℕ) : ∀ i j : ℕ, i + j = s → ∀ (S : Set (Dig i)) (T : Set (Dig j))
    (R : ℕ → ℕ → Prop) (c : ℕ), (∀ p p' q q', p' ≤ p → q ≤ q' → R p q → R p' q') →
    Big i S → Big j T → ∃ x ∈ S, ∃ y ∈ T, Good i x c ∧ Good j y c ∧
      ∀ p < i, ∀ q < j, (R p q → dig i x p < dig j y q) ∧ (¬ R p q → dig j y q < dig i x p) := by
  induction s with
  | zero =>
    intro i j hij S T R c _ hS hT
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    obtain ⟨x, hx⟩ := hS
    obtain ⟨y, hy⟩ := hT
    exact ⟨x, hx, y, hy, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
  | succ s ih =>
    intro i j hij S T R c hR hS hT
    by_cases hc : i ≠ 0 ∧ (j = 0 ∨ R 0 0)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.1
      obtain ⟨m, hm, hcm⟩ := hS.exists_gt c
      obtain ⟨x, hx, y, hy, h1, h2, h3⟩ := ih i j (by omega) (slice i S m) T
        (fun p q => R (p + 1) q) m
        (fun p p' q q' a b => hR (p + 1) (p' + 1) q q' (by omega) b) hm hT
      refine ⟨cons m x, hx, y, hy, good_cons hcm h1,
        ⟨fun q hq => hcm.trans (h2.1 q hq), h2.2⟩, ?_⟩
      rintro (_ | p) hp q hq
      · have h0 : R 0 q := hR 0 0 0 q le_rfl (Nat.zero_le _) (hc.2.resolve_left (by omega))
        exact ⟨fun _ => h2.1 q hq, fun h => absurd h0 h⟩
      · exact h3 p (by omega) q hq
    · have hj : j ≠ 0 := by
        rintro rfl
        exact hc ⟨by omega, Or.inl rfl⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      obtain ⟨m, hm, hcm⟩ := hT.exists_gt c
      obtain ⟨x, hx, y, hy, h1, h2, h3⟩ := ih i j (by omega) S (slice j T m)
        (fun p q => R p (q + 1)) m
        (fun p p' q q' a b => hR p p' (q + 1) (q' + 1) a (by omega)) hS hm
      refine ⟨x, hx, cons m y, hy, ⟨fun p hp => hcm.trans (h1.1 p hp), h1.2⟩,
        good_cons hcm h2, ?_⟩
      rintro p hp (_ | q) hq
      · have h0 : ¬ R p 0 := fun h =>
          hc ⟨by omega, Or.inr (hR p 0 0 0 (Nat.zero_le _) le_rfl h)⟩
        exact ⟨fun h => absurd h h0, fun _ => h1.1 p hp⟩
      · exact h3 p hp q (by omega)

def tri : ℕ → ℕ
  | 0 => 0
  | r + 1 => tri r + r + 1

theorem two_mul_tri (r : ℕ) : 2 * tri r = r * (r + 1) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [tri]
    linarith

theorem tri_add_le {r s : ℕ} (h : r < s) : tri r + r + 1 ≤ tri s := by
  induction s, h using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih =>
    rw [tri]
    omega

def Before (k p q : ℕ) : Prop :=
  (∃ r i, i ≤ r ∧ r < k ∧ p ≤ tri (r + 1) + i ∧ tri r + i ≤ q) ∨
    ∃ r, r ≤ k ∧ p ≤ tri r + r ∧ tri r ≤ q

theorem before_mono {k p p' q q' : ℕ} (hp : p' ≤ p) (hq : q ≤ q') (h : Before k p q) :
    Before k p' q' := by
  rcases h with ⟨r, i, h1, h2, h3, h4⟩ | ⟨r, h1, h2, h3⟩
  · exact Or.inl ⟨r, i, h1, h2, by omega, by omega⟩
  · exact Or.inr ⟨r, h1, by omega, by omega⟩

theorem not_before {k r i : ℕ} (hi : i ≤ r) :
    ¬ Before k (tri (r + 1) + i + 1) (tri r + i) := by
  have e : tri (r + 1) = tri r + r + 1 := rfl
  rintro (⟨s, j, h1, h2, h3, h4⟩ | ⟨s, h1, h2, h3⟩)
  · have e' : tri (s + 1) = tri s + s + 1 := rfl
    rcases lt_trichotomy s r with h | h | h
    · have := tri_add_le h
      omega
    · subst h
      omega
    · have := tri_add_le h
      omega
  · rcases Nat.lt_or_ge r s with h | h
    · have := tri_add_le h
      omega
    · rcases Nat.lt_or_ge s r with h6 | h6
      · have := tri_add_le h6
        omega
      · obtain rfl : r = s := by omega
        omega

structure Arrow (n k : ℕ) (x y : ℕ → ℕ) : Prop where
  left : ∀ p p', p < p' → p' < n → x p < x p'
  right : ∀ p p', p < p' → p' < n → y p < y p'
  lt : ∀ p < n, ∀ q < n, Before k p q → x p < y q
  gt : ∀ p < n, ∀ q < n, ¬ Before k p q → y q < x p

theorem core {V : Type} {n k m : ℕ} (hn : tri k + k < n) (d : V → ℕ → ℕ) (w : ℕ → V) (h : ℕ → ℤ)
    (h0 : h 0 = 0) (hm : m ≤ 2 * k + 1) (hm0 : 0 < m) (hw : w m = w 0)
    (hpos : ∀ i, 0 < i → i ≤ m → 0 < h i)
    (hstep : ∀ i < m, (h (i + 1) = h i + 1 ∧ Arrow n k (d (w i)) (d (w (i + 1)))) ∨
      (h (i + 1) = h i - 1 ∧ Arrow n k (d (w (i + 1))) (d (w i)))) : False := by
  have bd : ∀ r c, c ≤ r → r ≤ k → tri r + c ≤ tri k + k := by
    intro r c hc hr
    rcases Nat.lt_or_ge r k with h1 | h1
    · have := tri_add_le h1
      omega
    · obtain rfl : r = k := by omega
      omega
  have first : h 1 = 1 ∧ Arrow n k (d (w 0)) (d (w 1)) := by
    have h1 := hpos 1 one_pos hm0
    rcases hstep 0 hm0 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · simp only [zero_add] at h2 h3
      exact ⟨by omega, h3⟩
    · simp only [zero_add] at h2
      omega
  have inv : ∀ i, 0 < i → i ≤ m → ∃ r c g : ℕ, c ≤ r ∧ r ≤ k ∧ h i + 2 * g = i ∧
      d (w 0) (tri k + k) < d (w i) (tri r + c) ∧
      (((r : ℤ) + h i = k + 1 ∧ c = g) ∨ r ≤ g) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      refine ⟨k, 0, 0, Nat.zero_le _, le_rfl, by simp [first.1], ?_, Or.inl ⟨by simp [first.1], rfl⟩⟩
      exact first.2.lt _ hn _ (by omega) (Or.inr ⟨k, le_rfl, le_rfl, le_rfl⟩)
    | succ i hi ih =>
      intro him
      obtain ⟨r, c, g, hc, hr, hg, hz, hAB⟩ := ih (by omega)
      have hp := hpos (i + 1) (by omega) him
      have hb := bd r c hc hr
      rcases hstep i (by omega) with ⟨e, ar⟩ | ⟨e, ar⟩
      · rcases Nat.lt_or_ge c r with hcr | hcr
        · obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          have hb' := bd r c (by omega) (by omega)
          refine ⟨r, c, g, by omega, by omega, by push_cast; omega, hz.trans
            (ar.lt _ (by omega) _ (by omega)
              (Or.inl ⟨r, c, by omega, by omega, le_rfl, le_rfl⟩)), ?_⟩
          push_cast at hAB
          omega
        · obtain rfl : c = r := by omega
          have hb' := bd c 0 (by omega) hr
          refine ⟨c, 0, g, by omega, hr, by push_cast; omega, hz.trans
            (ar.lt _ (by omega) _ (by omega) (Or.inr ⟨c, hr, le_rfl, le_rfl⟩)), ?_⟩
          omega
      · have hrk : r < k := by omega
        have hb' := bd (r + 1) (c + 1) (by omega) (by omega)
        refine ⟨r + 1, c + 1, g + 1, by omega, by omega, by push_cast; omega, hz.trans
          (ar.gt _ (by omega) _ (by omega) (not_before hc)), ?_⟩
        push_cast
        omega
  obtain ⟨r, c, g, hc, hr, -, hz, -⟩ := inv m hm0 le_rfl
  rw [hw] at hz
  have hb := bd r c hc hr
  rcases Nat.lt_or_ge (tri r + c) (tri k + k) with h1 | h1
  · exact absurd hz (first.2.left _ _ h1 hn).not_gt
  · obtain h2 : tri r + c = tri k + k := by omega
    rw [h2] at hz
    exact lt_irrefl _ hz

theorem no_short {V : Type} {n k m : ℕ} (hn : tri k + k < n) (d : V → ℕ → ℕ) (u : ℕ → V)
    (hper : ∀ i, u (i + m) = u i) (hodd : Odd m) (hm : m ≤ 2 * k + 1)
    (hstep : ∀ i, Arrow n k (d (u i)) (d (u (i + 1))) ∨ Arrow n k (d (u (i + 1))) (d (u i))) :
    False := by
  classical
  have hm0 : 0 < m := hodd.pos
  let ε : ℕ → ℤ := fun i => if Arrow n k (d (u i)) (d (u (i + 1))) then 1 else -1
  let H : ℕ → ℤ := fun i => ∑ j ∈ Finset.range i, ε j
  have hH : ∀ i, H (i + 1) = H i + ε i := fun i => Finset.sum_range_succ _ _
  have hεper : ∀ i, ε (i + m) = ε i := by
    intro i
    have e : u (i + m + 1) = u (i + 1) := by
      rw [← hper (i + 1)]
      congr 1
      omega
    simp only [ε, hper i, e]
  have hHper : ∀ i, H (i + m) = H i + H m := by
    intro i
    induction i with
    | zero => simp [H]
    | succ i ih =>
      rw [hH i, show i + 1 + m = (i + m) + 1 by omega, hH, ih, hεper]
      ring
  have hs : ∀ i, (H (i + 1) = H i + 1 ∧ Arrow n k (d (u i)) (d (u (i + 1)))) ∨
      (H (i + 1) = H i - 1 ∧ Arrow n k (d (u (i + 1))) (d (u i))) := by
    intro i
    by_cases h : Arrow n k (d (u i)) (d (u (i + 1)))
    · exact Or.inl ⟨by rw [hH]; simp [ε, h], h⟩
    · exact Or.inr ⟨by rw [hH]; simp [ε, h]; ring, (hstep i).resolve_left h⟩
  have hpar : ∀ i, (H i - i) % 2 = 0 := by
    intro i
    induction i with
    | zero => simp [H]
    | succ i ih =>
      rcases hs i with h | h
      · rw [h.1]
        push_cast
        omega
      · rw [h.1]
        push_cast
        omega
  have hne : H m ≠ 0 := by
    obtain ⟨t, ht⟩ := hodd
    have := hpar m
    omega
  clear_value H
  rcases lt_or_gt_of_ne hne with hneg | hposm
  · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (Finset.range m)
      (fun i => H i * (m + 1) + i) ⟨0, Finset.mem_range.2 hm0⟩
    have ham := Finset.mem_range.1 ha
    have low : ∀ j < m, H a ≤ H j ∧ (j < a → H a < H j) := by
      intro j hj
      have h1 : H a * (m + 1) + a ≤ H j * (m + 1) + j := hmin j (Finset.mem_range.2 hj)
      constructor
      · by_contra hc
        have : H j + 1 ≤ H a := by omega
        nlinarith
      · intro hja
        by_contra hc
        have : H j ≤ H a := by omega
        nlinarith
    refine core hn d (fun j => u (a + m - j)) (fun j => H (a + m - j) - H (a + m)) (by simp)
      hm hm0 (by simp [hper]) ?_ ?_
    · intro j hj hjm
      have h3 := hHper a
      rcases Nat.lt_or_ge a j with h1 | h1
      · have h2 := (low (a + m - j) (by omega)).1
        change 0 < H (a + m - j) - H (a + m)
        omega
      · have h2 := (low (a - j) (by omega)).2 (by omega)
        have h4 := hHper (a - j)
        rw [show a - j + m = a + m - j by omega] at h4
        change 0 < H (a + m - j) - H (a + m)
        omega
    · intro j hj
      have e : a + m - j = (a + m - (j + 1)) + 1 := by omega
      rcases hs (a + m - (j + 1)) with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [← e] at h h'
        refine Or.inr ⟨?_, h'⟩
        omega
      · rw [← e] at h h'
        refine Or.inl ⟨?_, h'⟩
        omega
  · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (Finset.range m)
      (fun i => H i * (m + 1) - i) ⟨0, Finset.mem_range.2 hm0⟩
    have ham := Finset.mem_range.1 ha
    have low : ∀ j < m, H a ≤ H j ∧ (a < j → H a < H j) := by
      intro j hj
      have h1 : H a * (m + 1) - a ≤ H j * (m + 1) - j := hmin j (Finset.mem_range.2 hj)
      constructor
      · by_contra hc
        have : H j + 1 ≤ H a := by omega
        nlinarith
      · intro hja
        by_contra hc
        have : H j ≤ H a := by omega
        nlinarith
    refine core hn d (fun j => u (a + j)) (fun j => H (a + j) - H a) (by simp)
      hm hm0 (by simp [hper]) ?_ ?_
    · intro j hj hjm
      rcases Nat.lt_or_ge (a + j) m with h1 | h1
      · have h2 := (low (a + j) h1).2 (by omega)
        change 0 < H (a + j) - H a
        omega
      · have h2 := (low (a + j - m) (by omega)).1
        have h4 := hHper (a + j - m)
        rw [show a + j - m + m = a + j by omega] at h4
        change 0 < H (a + j) - H a
        omega
    · intro j hj
      rcases hs (a + j) with ⟨h, h'⟩ | ⟨h, h'⟩
      · refine Or.inl ⟨?_, h'⟩
        change H (a + j + 1) - H a = H (a + j) - H a + 1
        omega
      · refine Or.inr ⟨?_, h'⟩
        change H (a + j + 1) - H a = H (a + j) - H a - 1
        omega

theorem odd_cycles_omega_pow (k n : ℕ) (hn : (k + 1) * (k + 2) ≤ 2 * n) :
    ∃ G : SimpleGraph (ω ^ (n : Ordinal.{0})).ToType,
      (∀ s : Set (ω ^ (n : Ordinal.{0})).ToType,
        G.IsIndepSet s → typeLT s ≠ ω ^ (n : Ordinal.{0})) ∧
      ∀ (v : (ω ^ (n : Ordinal.{0})).ToType) (p : G.Walk v v),
        Odd p.length → 2 * k + 1 < p.length := by
  have hN : tri k + k < n := by
    have h1 := two_mul_tri (k + 1)
    have h2 : tri (k + 1) = tri k + k + 1 := rfl
    have h3 : (k + 1) * (k + 1 + 1) = (k + 1) * (k + 2) := rfl
    omega
  obtain ⟨e⟩ : Nonempty ((@LT.lt (ω ^ (n : Ordinal.{0})).ToType _) ≃r digLt n) :=
    type_eq.1 ((type_toType _).trans (type_digLt n).symm)
  let A : (ω ^ (n : Ordinal.{0})).ToType → (ω ^ (n : Ordinal.{0})).ToType → Prop :=
    fun a b => Arrow n k (dig n (e a)) (dig n (e b))
  refine ⟨SimpleGraph.fromRel A, ?_, ?_⟩
  · intro s hs hot
    have hbig : Big n (e '' s) := by
      refine big_of_ot n _ (Eq.trans ?_ hot)
      refine (RelIso.ordinalType_congr (RelIso.mk (e.toEquiv.image s) ?_)).symm
      intro a b
      exact e.map_rel_iff
    obtain ⟨x, ⟨a, ha, rfl⟩, y, ⟨b, hb, rfl⟩, h1, h2, h3⟩ := pick (n + n) n n rfl _ _
      (Before k) 0 (fun _ _ _ _ hp hq h => before_mono hp hq h) hbig hbig
    have hab : A a b := ⟨h1.2, h2.2, fun p hp q hq => (h3 p hp q hq).1,
      fun p hp q hq => (h3 p hp q hq).2⟩
    have hne : a ≠ b := by
      rintro rfl
      have h := h3 0 (by omega) 0 (by omega)
      by_cases hB : Before k 0 0
      · exact lt_irrefl _ (h.1 hB)
      · exact lt_irrefl _ (h.2 hB)
    exact hs ha hb hne ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl hab⟩)
  · intro v p hodd
    by_contra hlen
    have hm0 : 0 < p.length := hodd.pos
    refine no_short (m := p.length) hN (dig n) (fun i => e (p.getVert (i % p.length)))
      (by simp) hodd (by omega) ?_
    intro i
    have hi := Nat.mod_lt i hm0
    have hadj := p.adj_getVert_succ hi
    have hnext : p.getVert ((i + 1) % p.length) = p.getVert (i % p.length + 1) := by
      rcases Nat.lt_or_ge (i % p.length + 1) p.length with h | h
      · rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h]
      · have h1 : i % p.length + 1 = p.length := by omega
        rw [← Nat.mod_add_mod, h1, Nat.mod_self, p.getVert_zero, p.getVert_length]
    simp only [hnext]
    exact ((SimpleGraph.fromRel_adj _ _ _).1 hadj).2

end Erdos591.OddCycles
