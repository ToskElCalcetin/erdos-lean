import Mathlib

namespace Erdos195.DoublyInfinite

def Bef (x y : ℤ) : Prop :=
  ∃ (v : ℕ) (k : ℤ), y = x + 2 ^ v * (2 * k + 1) ∧ x / 2 ^ v % 2 = ((v : ℤ) + 1) % 2

lemma shift (x k : ℤ) (v : ℕ) : (x + 2 ^ v * k) / 2 ^ v = x / 2 ^ v + k :=
  Int.add_mul_ediv_left x k (by positivity)

lemma pow_lt_absurd {v w : ℕ} {k l : ℤ} (h : (2 : ℤ) ^ v * (2 * k + 1) = 2 ^ w * (2 * l + 1))
    (hvw : v < w) : False := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hvw
  have h1 : (2 : ℤ) ^ v * (2 * k + 1) = 2 ^ v * (2 * (2 ^ t * (2 * l + 1))) := by
    rw [h]; ring
  have h2 := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ v ≠ 0) h1
  omega

lemma pow_uniq {v w : ℕ} {k l : ℤ} (h : (2 : ℤ) ^ v * (2 * k + 1) = 2 ^ w * (2 * l + 1)) :
    v = w := by
  rcases lt_trichotomy v w with h1 | h1 | h1
  · exact (pow_lt_absurd h h1).elim
  · exact h1
  · exact (pow_lt_absurd h.symm h1).elim

lemma bef_iff {x y : ℤ} {v : ℕ} {k : ℤ} (h : y = x + 2 ^ v * (2 * k + 1)) :
    Bef x y ↔ x / 2 ^ v % 2 = ((v : ℤ) + 1) % 2 := by
  constructor
  · rintro ⟨w, l, h', hb⟩
    have : v = w := pow_uniq (k := k) (l := l) (by linarith)
    subst this
    exact hb
  · intro hb
    exact ⟨v, k, h, hb⟩

lemma exists_odd (n : ℕ) : ∀ d : ℤ, d ≠ 0 → d.natAbs ≤ n →
    ∃ (v : ℕ) (k : ℤ), d = 2 ^ v * (2 * k + 1) := by
  induction n with
  | zero => intro d hd h; omega
  | succ n ih =>
    intro d hd h
    rcases Int.even_or_odd' d with ⟨e, he | he⟩
    · obtain ⟨v, k, hv⟩ := ih e (by omega) (by omega)
      exact ⟨v + 1, k, by rw [he, hv]; ring⟩
    · exact ⟨0, e, by rw [he]; ring⟩

lemma bef_swap {x d : ℤ} (hd : d ≠ 0) : Bef x (x + d) ↔ ¬ Bef (x + d) x := by
  obtain ⟨v, k, hv⟩ := exists_odd _ d hd le_rfl
  rw [bef_iff (v := v) (k := k) (by rw [hv]),
    bef_iff (x := x + d) (v := v) (k := -k - 1) (by rw [hv]; ring), hv, shift]
  omega

lemma bef_two {x d : ℤ} (hd : d ≠ 0) : Bef x (x + d) ↔ Bef (x + 2 * d) (x + d) := by
  obtain ⟨v, k, hv⟩ := exists_odd _ d hd le_rfl
  have h2 : x + 2 * d = x + 2 ^ v * (2 * (2 * k + 1)) := by rw [hv]; ring
  rw [bef_iff (v := v) (k := k) (by rw [hv]),
    bef_iff (x := x + 2 * d) (v := v) (k := -k - 1) (by rw [hv]; ring), h2, shift]
  omega

lemma bef_three {x d : ℤ} (hd : d ≠ 0) : Bef x (x + d) ↔ Bef (x + 2 * d) (x + 3 * d) := by
  have h1 := bef_two (x := x) hd
  have h2 := bef_two (x := x + d) hd
  have h3 := bef_swap (x := x + d) hd
  have h4 := bef_swap (x := x + 2 * d) hd
  rw [show x + d + d = x + 2 * d by ring] at h2 h3
  rw [show x + d + 2 * d = x + 3 * d by ring] at h2
  rw [show x + 2 * d + d = x + 3 * d by ring] at h4
  tauto

lemma bef_total {x y : ℤ} (h : x ≠ y) : Bef x y ↔ ¬ Bef y x := by
  have := bef_swap (x := x) (d := y - x) (by omega)
  rwa [show x + (y - x) = y by ring] at this

lemma bef_irrefl (x : ℤ) : ¬ Bef x x := by
  rintro ⟨v, k, h, -⟩
  have h1 : (2 : ℤ) ^ v * (2 * k + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 (by positivity)
  · omega

lemma bef_trans {x y z : ℤ} (h1 : Bef x y) (h2 : Bef y z) : Bef x z := by
  obtain ⟨v, k, hy, hb⟩ := h1
  obtain ⟨w, l, hz, hc⟩ := h2
  rcases lt_trichotomy v w with h | h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact ⟨v, k + 2 ^ t * (2 * l + 1), by rw [hz, hy]; ring, hb⟩
  · subst h
    rw [hy, shift] at hc
    omega
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
    refine ⟨w, l + 2 ^ t * (2 * k + 1), by rw [hz, hy]; ring, ?_⟩
    have : y = x + 2 ^ w * (2 * (2 ^ t * (2 * k + 1))) := by rw [hy]; ring
    rw [this, shift] at hc
    omega

lemma bef_mod {K v : ℕ} {y z k : ℤ} (hv : v < K) (hz : z = y + 2 ^ v * (2 * k + 1))
    (h : Bef y z) : Bef (y % 2 ^ K) (z % 2 ^ K) := by
  rw [bef_iff hz] at h
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hv
  have h1 := Int.emod_add_mul_ediv y (2 ^ (v + t + 1))
  have h2 := Int.emod_add_mul_ediv z (2 ^ (v + t + 1))
  have hy : y % 2 ^ (v + t + 1) = y + 2 ^ v * (2 * (2 ^ t * (-(y / 2 ^ (v + t + 1))))) := by
    linear_combination h1
  have hw : z % 2 ^ (v + t + 1) = y % 2 ^ (v + t + 1) +
      2 ^ v * (2 * (k + 2 ^ t * (y / 2 ^ (v + t + 1) - z / 2 ^ (v + t + 1))) + 1) := by
    linear_combination h2 - h1 + hz
  rw [bef_iff hw, hy, shift]
  omega

open Classical in
noncomputable def crank (K : ℕ) (y : ℤ) : ℕ :=
  ((Finset.Ico (0 : ℤ) (2 ^ K)).filter (fun u => Bef (y % 2 ^ K) u)).card

lemma crank_le (K : ℕ) (y : ℤ) : crank K y ≤ 2 ^ K := by
  classical
  unfold crank
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
  rw [Int.card_Ico, sub_zero]
  exact le_of_eq (by norm_cast)

lemma crank_lt {K : ℕ} {y z : ℤ} (h : Bef (y % 2 ^ K) (z % 2 ^ K)) :
    crank K z < crank K y := by
  classical
  unfold crank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨z % 2 ^ K, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩, h⟩
    · simp only [Finset.mem_filter, not_and]
      exact fun _ => bef_irrefl _
  · intro u hu
    simp only [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, bef_trans h hu.2⟩

open Classical in
noncomputable def pot (K : ℕ) (P : Set ℤ) (y : ℤ) : ℕ :=
  2 * crank K y + if ∃ r ∈ P, Bef y r ∧ (2 : ℤ) ^ K ∣ r - y then 1 else 0

lemma pot_le (K : ℕ) (P : Set ℤ) (y : ℤ) : pot K P y ≤ 2 * 2 ^ K + 1 := by
  unfold pot
  have := crank_le K y
  split_ifs <;> omega

lemma high_bits {r : ℤ} {K v : ℕ} (h : |r| < 2 ^ K) (hv : K ≤ v) :
    r / 2 ^ v = if 0 ≤ r then 0 else -1 := by
  have h1 : (2 : ℤ) ^ K ≤ 2 ^ v := pow_le_pow_right₀ (by norm_num) hv
  have h2 := abs_lt.1 h
  have h3 : (0 : ℤ) < 2 ^ v := by positivity
  split_ifs with h0
  · exact Int.ediv_eq_zero_of_lt h0 (by linarith)
  · rw [Int.ediv_eq_iff_of_pos h3]
    constructor <;> linarith

lemma pot_step {K : ℕ} {P : Set ℤ} {m : ℤ} (hP : ∀ r ∈ P, |r| ≤ m) (hK : 2 * m < 2 ^ K)
    {y r : ℤ} (hr : r ∈ P) (h : Bef y r) : pot K P (3 * r - 2 * y) < pot K P y := by
  have h0 := h
  obtain ⟨v, k, hv, hb⟩ := h
  by_cases hvK : v < K
  · have hz : 3 * r - 2 * y = y + 2 ^ v * (2 * (3 * k + 1) + 1) := by rw [hv]; ring
    have h1 := crank_lt (bef_mod hvK hz ((bef_iff hz).2 hb))
    unfold pot
    split_ifs <;> omega
  · push Not at hvK
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hvK
    have hd : r - y = 2 ^ K * (2 ^ t * (2 * k + 1)) := by rw [hv]; ring
    have hc : crank K (3 * r - 2 * y) = crank K y := by
      unfold crank
      rw [show 3 * r - 2 * y = y + 2 ^ K * (3 * (2 ^ t * (2 * k + 1))) by linear_combination 3 * hd,
        Int.add_mul_emod_self_left]
    have he : ∃ r ∈ P, Bef y r ∧ (2 : ℤ) ^ K ∣ r - y := ⟨r, hr, h0, _, hd⟩
    have hn : ¬ ∃ s ∈ P, Bef (3 * r - 2 * y) s ∧ (2 : ℤ) ^ K ∣ s - (3 * r - 2 * y) := by
      rintro ⟨s, hs, hsb, c, hsd⟩
      have h1 := abs_le.1 (hP r hr)
      have h2 := abs_le.1 (hP s hs)
      have h3 : s - r = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd (m := 2 ^ K)
        · exact ⟨c + 2 * (2 ^ t * (2 * k + 1)), by linear_combination hsd + 2 * hd⟩
        · rw [abs_lt]; constructor <;> linarith
      have h4 : s = r := by omega
      subst h4
      have h5 : s = 3 * s - 2 * y + 2 ^ (K + t + 1) * (2 * (-k - 1) + 1) := by
        linear_combination (-2) * hd
      have h6 : 3 * s - 2 * y = s + 2 ^ (K + t + 1) * (2 * k + 1) := by
        linear_combination 2 * hd
      rw [bef_iff h5, h6, shift] at hsb
      have h7 : |s| < 2 ^ K := by rw [abs_lt]; constructor <;> linarith
      have h8 : s / 2 ^ (K + t) = y / 2 ^ (K + t) + (2 * k + 1) := by
        conv_lhs => rw [hv]
        exact shift _ _ _
      rw [high_bits h7 (by omega)] at hsb h8
      push_cast at hsb hb
      split_ifs at hsb h8 <;> omega
    unfold pot
    rw [hc, ite_eq_left he, ite_eq_right hn]
    omega

def layer (P : Set ℤ) (m : ℤ) : ℕ → Set ℤ
  | 0 => Set.Ioc (13 * m) (17 * m)
  | g + 1 => {z | ∃ y ∈ layer P m g, ∃ r ∈ P, Bef y r ∧ z = 3 * r - 2 * y}

lemma layer_pot {K : ℕ} {P : Set ℤ} {m : ℤ} (hP : ∀ r ∈ P, |r| ≤ m) (hK : 2 * m < 2 ^ K)
    (g : ℕ) : ∀ y ∈ layer P m g, pot K P y + g ≤ 2 * 2 ^ K + 1 := by
  induction g with
  | zero => intro y _; exact pot_le K P y
  | succ g ih =>
    rintro z ⟨y, hy, r, hr, hb, rfl⟩
    have h1 := ih y hy
    have h2 := pot_step hP hK hr hb
    omega

lemma layer_finite {P : Set ℤ} (hf : P.Finite) (m : ℤ) (g : ℕ) : (layer P m g).Finite := by
  induction g with
  | zero => exact Set.finite_Ioc _ _
  | succ g ih =>
    refine (Set.Finite.image2 (fun y r => 3 * r - 2 * y) ih hf).subset ?_
    rintro z ⟨y, hy, r, hr, _, rfl⟩
    exact ⟨y, hy, r, hr, rfl⟩

def clos (P : Set ℤ) (m : ℤ) : Set ℤ := Set.Icc (-(15 * m)) (17 * m) ∪ ⋃ g, layer P m g

lemma clos_finite {P : Set ℤ} (hf : P.Finite) {m : ℤ} (hP : ∀ r ∈ P, |r| ≤ m) :
    (clos P m).Finite := by
  refine (Set.finite_Icc _ _).union ?_
  have hK : 2 * m < 2 ^ (2 * m).toNat := by
    have h1 : (2 * m).toNat < 2 ^ (2 * m).toNat := Nat.lt_two_pow_self
    have h2 : (((2 * m).toNat : ℕ) : ℤ) < ((2 ^ (2 * m).toNat : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at h2
    exact (Int.self_le_toNat _).trans_lt h2
  refine ((Set.finite_Iic (2 * 2 ^ (2 * m).toNat + 1)).biUnion
    (fun g _ => layer_finite hf m g)).subset ?_
  intro y hy
  obtain ⟨g, hg⟩ := Set.mem_iUnion.1 hy
  have := layer_pot hP hK g y hg
  exact Set.mem_biUnion (Set.mem_Iic.2 (by omega)) hg

lemma layer_size {P : Set ℤ} {m : ℤ} (hP : ∀ r ∈ P, |r| ≤ m) (g : ℕ) :
    ∀ y ∈ layer P m g, 10 * (2 ^ g * m) + 3 * m ≤ (-1) ^ g * y ∧
      (-1) ^ g * y ≤ 20 * (2 ^ g * m) - 3 * m := by
  induction g with
  | zero => rintro y ⟨h1, h2⟩; constructor <;> simp <;> linarith
  | succ g ih =>
    rintro z ⟨y, hy, r, hr, _, rfl⟩
    have h1 := ih y hy
    have h2 := abs_le.1 (hP r hr)
    have h3 : (2 : ℤ) ^ (g + 1) * m = 2 * (2 ^ g * m) := by ring
    have h4 : (-1 : ℤ) ^ (g + 1) = -(-1) ^ g := by ring
    rw [h3, h4]
    rcases neg_one_pow_eq_or ℤ g with h5 | h5 <;> rw [h5] at h1 ⊢ <;>
      constructor <;> linarith

lemma claim {P : Set ℤ} {m : ℤ} (hm : 1 ≤ m) (hP : ∀ r ∈ P, |r| ≤ m) {r y : ℤ} (hr : r ∈ P)
    (hy : y ∈ clos P m) (hb : Bef y r) (hn : 2 * r - y ∉ clos P m) :
    3 * r - 2 * y ∈ clos P m ∧ 2 * y - r ∉ clos P m := by
  have hrm := abs_le.1 (hP r hr)
  have hg : ∃ g, y ∈ layer P m g := by
    rcases hy with hy | hy
    · refine ⟨0, ?_⟩
      have h1 : ¬ (-(15 * m) ≤ 2 * r - y ∧ 2 * r - y ≤ 17 * m) := fun h => hn (Or.inl h)
      obtain ⟨h2, h3⟩ := hy
      constructor
      · by_contra h4
        exact h1 ⟨by linarith, by linarith⟩
      · exact h3
    · exact Set.mem_iUnion.1 hy
  obtain ⟨g, hg⟩ := hg
  refine ⟨Or.inr (Set.mem_iUnion.2 ⟨g + 1, y, hg, r, hr, hb, rfl⟩), ?_⟩
  have h1 := layer_size hP g y hg
  have hpos : m ≤ 2 ^ g * m := by
    have : (1 : ℤ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
    nlinarith
  rintro (h2 | h2)
  · obtain ⟨h3, h4⟩ := h2
    rcases neg_one_pow_eq_or ℤ g with h5 | h5 <;> rw [h5] at h1 <;> linarith [h1.1, h1.2]
  · obtain ⟨h, hh⟩ := Set.mem_iUnion.1 h2
    have h3 := layer_size hP h _ hh
    rcases lt_trichotomy h (g + 1) with h4 | h4 | h4
    · have h5 : (2 : ℤ) ^ h * m ≤ 2 ^ g * m :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith)
      rcases neg_one_pow_eq_or ℤ g with h6 | h6 <;> rcases neg_one_pow_eq_or ℤ h with h7 | h7 <;>
        rw [h6] at h1 <;> rw [h7] at h3 <;> linarith [h1.1, h1.2, h3.1, h3.2]
    · subst h4
      have h4 : (-1 : ℤ) ^ (g + 1) = -(-1) ^ g := by ring
      rw [h4] at h3
      have h5 : (0 : ℤ) < 2 ^ (g + 1) * m := by positivity
      rcases neg_one_pow_eq_or ℤ g with h6 | h6 <;>
        rw [h6] at h1 h3 <;> linarith [h1.1, h1.2, h3.1, h3.2]
    · have h5 : (4 : ℤ) * (2 ^ g * m) ≤ 2 ^ h * m := by
        have h8 : (2 : ℤ) ^ (g + 2) ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) (by omega)
        have h9 := mul_le_mul_of_nonneg_right h8 (by linarith : (0 : ℤ) ≤ m)
        linarith [show (2 : ℤ) ^ (g + 2) * m = 4 * (2 ^ g * m) by ring]
      rcases neg_one_pow_eq_or ℤ g with h6 | h6 <;> rcases neg_one_pow_eq_or ℤ h with h7 | h7 <;>
        rw [h6] at h1 <;> rw [h7] at h3 <;> linarith [h1.1, h1.2, h3.1, h3.2]

def Avoids (R : ℤ → ℤ → Prop) : Prop :=
  ∀ a d : ℤ, d ≠ 0 → ¬ (R a (a + d) ∧ R (a + d) (a + 2 * d) ∧ R (a + 2 * d) (a + 3 * d))

def Attach (P : Set ℤ) (R : ℤ → ℤ → Prop) (x y : ℤ) : Prop :=
  (x ∈ P ∧ y ∉ P) ∨ (x ∈ P ∧ y ∈ P ∧ R x y) ∨ (x ∉ P ∧ y ∉ P ∧ Bef x y)

lemma extension {P : Set ℤ} (hf : P.Finite) {R : ℤ → ℤ → Prop} (h : Avoids (Attach P R)) (M : ℤ) :
    ∃ Q : Set ℤ, Q.Finite ∧ P ⊆ Q ∧ Set.Icc (-M) M ⊆ Q ∧ (∃ x ∈ Q, x ∉ P) ∧
      Avoids (Attach Q (fun x y => Attach P R y x)) := by
  obtain ⟨b, hb⟩ := (hf.image (fun x => |x|)).bddAbove
  obtain ⟨m, hm, hP, hM⟩ : ∃ m : ℤ, 1 ≤ m ∧ (∀ r ∈ P, |r| ≤ m) ∧ M ≤ m := by
    refine ⟨max 1 (max b M), le_max_left _ _, fun r hr => ?_, ?_⟩
    · exact (hb ⟨r, hr, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hsub : ∀ x : ℤ, -(15 * m) ≤ x → x ≤ 17 * m → x ∈ clos P m := fun x h1 h2 => Or.inl ⟨h1, h2⟩
  refine ⟨clos P m, clos_finite hf hP, ?_, ?_, ⟨17 * m, hsub _ (by linarith) le_rfl, ?_⟩, ?_⟩
  · intro r hr
    have := abs_le.1 (hP r hr)
    exact hsub r (by linarith) (by linarith)
  · rintro x ⟨h1, h2⟩
    exact hsub x (by linarith) (by linarith)
  · intro hr
    have := abs_le.1 (hP _ hr)
    linarith
  · intro a d hd ⟨h1, h2, h3⟩
    have f1 := bef_two (x := a) hd
    have f2 := bef_two (x := a + d) hd
    have f3 := bef_three (x := a) hd
    have f4 := bef_swap (x := a) hd
    have f5 := bef_swap (x := a + d) hd
    rw [show a + d + d = a + 2 * d by ring] at f2 f5
    rw [show a + d + 2 * d = a + 3 * d by ring] at f2
    have f6 := bef_swap (x := a + 2 * d) hd
    rw [show a + 2 * d + d = a + 3 * d by ring] at f6
    have c1 := fun hr hy hb hn => claim hm hP (r := a + d) (y := a) hr hy hb hn
    rw [show 2 * (a + d) - a = a + 2 * d by ring, show 3 * (a + d) - 2 * a = a + 3 * d by ring] at c1
    have c2 := fun hr hy hb hn => claim hm hP (r := a + 2 * d) (y := a + d) hr hy hb hn
    rw [show 2 * (a + 2 * d) - (a + d) = a + 3 * d by ring,
      show 2 * (a + d) - (a + 2 * d) = a by ring] at c2
    have c3 : a + 2 * d ∈ P → a + d ∈ P → a + 3 * d ∈ clos P m := by
      intro h4 h5
      have h6 := abs_le.1 (hP _ h4)
      have h7 := abs_le.1 (hP _ h5)
      exact hsub _ (by linarith) (by linarith)
    have c4 := h (a + 3 * d) (-d) (by omega)
    rw [show a + 3 * d + -d = a + 2 * d by ring, show a + 3 * d + 2 * -d = a + d by ring,
      show a + 3 * d + 3 * -d = a by ring] at c4
    rcases h3 with ⟨i1, i2⟩ | ⟨i1, i2, u3⟩ | ⟨i1, i2, b3⟩
    · rcases h2 with ⟨_, j⟩ | ⟨j1, _, u2⟩ | ⟨_, j, _⟩
      · exact j i1
      · rcases h1 with ⟨_, j⟩ | ⟨j0, _, u1⟩ | ⟨_, j, _⟩
        · exact j j1
        · by_cases p2 : a + 2 * d ∈ P
          · by_cases p1 : a + d ∈ P
            · exact i2 (c3 p2 p1)
            · rcases u1 with ⟨p, _⟩ | ⟨p, _⟩ | ⟨_, _, b1⟩
              · exact p1 p
              · exact p1 p
              · have b2 : Bef (a + d) (a + 2 * d) := f5.2 fun h => f4.1 (f1.2 h) b1
                exact (c2 p2 j1 b2 i2).2 j0
          · rcases u2 with ⟨p, _⟩ | ⟨p, _⟩ | ⟨_, p1, b2⟩
            · exact p2 p
            · exact p2 p
            · rcases u1 with ⟨p, _⟩ | ⟨p, _⟩ | ⟨_, _, b1⟩
              · exact p1 p
              · exact p1 p
              · exact f4.1 (f1.2 b2) b1
        · exact j j1
      · exact j i1
    · rcases h2 with ⟨_, j⟩ | ⟨j1, _, u2⟩ | ⟨_, j, _⟩
      · exact j i1
      · rcases h1 with ⟨_, j⟩ | ⟨j0, _, u1⟩ | ⟨_, j, _⟩
        · exact j j1
        · exact c4 ⟨u3, u2, u1⟩
        · exact j j1
      · exact j i1
    · rcases h2 with ⟨j1, _⟩ | ⟨_, j, _⟩ | ⟨j1, _, b2⟩
      · rcases h1 with ⟨_, j⟩ | ⟨j0, _, u1⟩ | ⟨_, j, _⟩
        · exact j j1
        · have b0 : Bef a (a + d) := f3.2 b3
          by_cases p1 : a + d ∈ P
          · exact i2 (c1 p1 j0 b0 i1).1
          · rcases u1 with ⟨p, _⟩ | ⟨p, _⟩ | ⟨_, _, b1⟩
            · exact p1 p
            · exact p1 p
            · exact f4.1 b0 b1
        · exact j j1
      · exact i1 j
      · exact f6.1 b3 (f2.1 b2)

def StrictTot (R : ℤ → ℤ → Prop) : Prop :=
  (∀ x, ¬ R x x) ∧ (∀ x y z, R x y → R y z → R x z) ∧ ∀ x y, x ≠ y → R x y ∨ R y x

lemma strictTot_bef : StrictTot Bef :=
  ⟨bef_irrefl, fun _ _ _ => bef_trans, fun x y h => by have := bef_total h; tauto⟩

lemma StrictTot.swap {R : ℤ → ℤ → Prop} (h : StrictTot R) : StrictTot (fun x y => R y x) :=
  ⟨h.1, fun x y z h1 h2 => h.2.1 z y x h2 h1, fun x y hxy => (h.2.2 x y hxy).symm⟩

lemma StrictTot.attach {R : ℤ → ℤ → Prop} (h : StrictTot R) (P : Set ℤ) :
    StrictTot (Attach P R) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨g1, g2, g3⟩ := strictTot_bef
  refine ⟨fun x => ?_, fun x y z => ?_, fun x y hxy => ?_⟩
  · have := h1 x
    have := g1 x
    unfold Attach
    tauto
  · have := h2 x y z
    have := g2 x y z
    unfold Attach
    tauto
  · have := h3 x y hxy
    have := g3 x y hxy
    unfold Attach
    tauto

lemma exists_stages : ∃ (P : ℕ → Set ℤ) (R : ℕ → ℤ → ℤ → Prop),
    (∀ n, (P n).Finite) ∧ (∀ n, Avoids (Attach (P n) (R n))) ∧ (∀ n, P n ⊆ P (n + 1)) ∧
    (∀ n : ℕ, Set.Icc (-(n : ℤ)) n ⊆ P (n + 1)) ∧ (∀ n, ∃ x ∈ P (n + 1), x ∉ P n) ∧
    R 0 = Bef ∧ ∀ n, R (n + 1) = fun x y => Attach (P n) (R n) y x := by
  have step : ∀ (n : ℕ) (s : {s : Set ℤ × (ℤ → ℤ → Prop) // s.1.Finite ∧ Avoids (Attach s.1 s.2)}),
      ∃ t : {s : Set ℤ × (ℤ → ℤ → Prop) // s.1.Finite ∧ Avoids (Attach s.1 s.2)},
        s.1.1 ⊆ t.1.1 ∧ Set.Icc (-(n : ℤ)) n ⊆ t.1.1 ∧ (∃ x ∈ t.1.1, x ∉ s.1.1) ∧
        t.1.2 = fun x y => Attach s.1.1 s.1.2 y x := by
    rintro n ⟨⟨P, R⟩, hf, h⟩
    obtain ⟨Q, h1, h2, h3, h4, h5⟩ := extension hf h n
    exact ⟨⟨(Q, _), h1, h5⟩, h2, h3, h4, rfl⟩
  choose F hF using step
  have h0 : Avoids (Attach ∅ Bef) := by
    intro a d hd h
    have h1 := bef_two (x := a) hd
    have h2 := bef_swap (x := a + d) hd
    rw [show a + d + d = a + 2 * d by ring] at h2
    simp only [Attach, Set.mem_empty_iff_false] at h
    tauto
  let S : ℕ → {s : Set ℤ × (ℤ → ℤ → Prop) // s.1.Finite ∧ Avoids (Attach s.1 s.2)} :=
    fun n => Nat.rec ⟨(∅, Bef), Set.finite_empty, h0⟩ (fun n s => F n s) n
  exact ⟨fun n => (S n).1.1, fun n => (S n).1.2, fun n => (S n).2.1, fun n => (S n).2.2,
    fun n => (hF n (S n)).1, fun n => (hF n (S n)).2.1, fun n => (hF n (S n)).2.2.1, rfl,
    fun n => (hF n (S n)).2.2.2⟩

lemma exists_equiv {α : Type} [Nonempty α] (r : α → α → Prop) (irr : ∀ x, ¬ r x x)
    (tr : ∀ x y z, r x y → r y z → r x z) (tot : ∀ x y, x ≠ y → r x y ∨ r y x)
    (fin : ∀ x y, {z | r x z ∧ r z y}.Finite) (hmax : ∀ x, ∃ y, r x y) (hmin : ∀ x, ∃ y, r y x) :
    ∃ f : ℤ ≃ α, ∀ i j, i < j → r (f i) (f j) := by
  classical
  have : IsStrictTotalOrder α r :=
    { trichotomous := fun a b h1 h2 => by
        by_contra h
        exact (tot a b h).elim h1 h2
      irrefl := irr
      trans := tr }
  let : LinearOrder α := linearOrderOfSTO r
  let : LocallyFiniteOrder α := LocallyFiniteOrder.ofFiniteIcc (fun a b => by
    refine ((fin a b).union (Set.toFinite {a, b})).subset ?_
    rintro z ⟨h1, h2⟩
    rcases h1.eq_or_lt with h | h
    · right; simp [h]
    · rcases h2.eq_or_lt with h' | h'
      · right; simp [h']
      · left; exact ⟨h, h'⟩)
  let := LinearLocallyFiniteOrder.succOrder α
  let := LinearLocallyFiniteOrder.predOrder α
  have : NoMaxOrder α := ⟨hmax⟩
  have : NoMinOrder α := ⟨hmin⟩
  let e : α ≃o ℤ := orderIsoIntOfLinearSuccPredArch
  exact ⟨e.symm.toEquiv, fun i j h => e.symm.lt_iff_lt.2 h⟩

def Turn (n : ℕ) (R : ℤ → ℤ → Prop) (x y : ℤ) : Prop :=
  (Even n ∧ R x y) ∨ (¬ Even n ∧ R y x)

lemma StrictTot.turn {R : ℤ → ℤ → Prop} (h : StrictTot R) (n : ℕ) : StrictTot (Turn n R) := by
  have h' := h.swap
  by_cases hn : Even n
  · simpa only [StrictTot, Turn, hn, true_and, not_true, false_and, or_false] using h
  · simpa only [StrictTot, Turn, hn, true_and, not_false_iff, false_and, false_or] using h'

theorem no_four_term : ∃ f : ℤ ≃ ℤ, ∀ i j k l : ℤ, i < j → j < k → k < l →
    ∀ a d : ℤ, d ≠ 0 → ¬ (f i = a ∧ f j = a + d ∧ f k = a + 2 * d ∧ f l = a + 3 * d) := by
  obtain ⟨P, R, hfin, hav, hsub, hIcc, hnew, hR0, hR⟩ := exists_stages
  have hst : ∀ n, StrictTot (R n) := by
    intro n
    induction n with
    | zero => rw [hR0]; exact strictTot_bef
    | succ n ih => rw [hR]; exact (ih.attach _).swap
  have hU : ∀ n, StrictTot (Turn n (Attach (P n) (R n))) := fun n => ((hst n).attach _).turn n
  have hmono : Monotone P := monotone_nat_of_le_succ hsub
  have hmem : ∀ x : ℤ, ∃ n, x ∈ P n := fun x =>
    ⟨x.natAbs + 1, hIcc _ ⟨by omega, by omega⟩⟩
  have hsucc : ∀ n x y, x ∈ P (n + 1) → y ∈ P (n + 1) →
      (Turn (n + 1) (Attach (P (n + 1)) (R (n + 1))) x y ↔ Turn n (Attach (P n) (R n)) x y) := by
    intro n x y hx hy
    have h1 : ∀ u v, u ∈ P (n + 1) → v ∈ P (n + 1) →
        (Attach (P (n + 1)) (R (n + 1)) u v ↔ Attach (P n) (R n) v u) := by
      intro u v hu hv
      rw [hR]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨h, _⟩)
        · exact (h hv).elim
        · exact h
        · exact (h hu).elim
      · exact fun h => Or.inr (Or.inl ⟨hu, hv, h⟩)
    unfold Turn
    rw [h1 x y hx hy, h1 y x hy hx, Nat.even_add_one]
    tauto
  have hstab : ∀ n x y, x ∈ P n → y ∈ P n → ∀ t,
      (Turn (n + t) (Attach (P (n + t)) (R (n + t))) x y ↔ Turn n (Attach (P n) (R n)) x y) := by
    intro n x y hx hy t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← ih]
      exact hsucc (n + t) x y (hmono (by omega) hx) (hmono (by omega) hy)
  let r : ℤ → ℤ → Prop := fun x y => ∃ n, x ∈ P n ∧ y ∈ P n ∧ Turn n (Attach (P n) (R n)) x y
  have hr : ∀ n x y, x ∈ P n → y ∈ P n → (r x y ↔ Turn n (Attach (P n) (R n)) x y) := by
    intro n x y hx hy
    constructor
    · rintro ⟨m, hx', hy', h⟩
      rw [← hstab n x y hx hy m, Nat.add_comm, hstab m x y hx' hy' n]
      exact h
    · exact fun h => ⟨n, hx, hy, h⟩
  have hmem3 : ∀ x y z : ℤ, ∃ n, x ∈ P n ∧ y ∈ P n ∧ z ∈ P n := by
    intro x y z
    obtain ⟨n1, h1⟩ := hmem x
    obtain ⟨n2, h2⟩ := hmem y
    obtain ⟨n3, h3⟩ := hmem z
    exact ⟨n1 + n2 + n3, hmono (by omega) h1, hmono (by omega) h2, hmono (by omega) h3⟩
  have hout : ∀ n x z, x ∈ P n → z ∉ P n → z ∈ P (n + 1) →
      (Even n → r x z) ∧ (¬ Even n → r z x) := by
    intro n x z hx hz hz'
    have h1 : Attach (P n) (R n) x z := Or.inl ⟨hx, hz⟩
    constructor
    · intro hn
      exact (hr (n + 1) x z (hsub n hx) hz').2
        ((hsucc n x z (hsub n hx) hz').2 (Or.inl ⟨hn, h1⟩))
    · intro hn
      exact (hr (n + 1) z x hz' (hsub n hx)).2
        ((hsucc n z x hz' (hsub n hx)).2 (Or.inr ⟨hn, h1⟩))
  have irr : ∀ x, ¬ r x x := by
    intro x h
    obtain ⟨n, hx⟩ := hmem x
    exact (hU n).1 x ((hr n x x hx hx).1 h)
  have tr : ∀ x y z, r x y → r y z → r x z := by
    intro x y z h1 h2
    obtain ⟨n, hx, hy, hz⟩ := hmem3 x y z
    exact (hr n x z hx hz).2 ((hU n).2.1 x y z ((hr n x y hx hy).1 h1) ((hr n y z hy hz).1 h2))
  obtain ⟨f, hf⟩ := exists_equiv r irr tr
    (by
      intro x y hxy
      obtain ⟨n, hx, hy, _⟩ := hmem3 x y y
      rw [hr n x y hx hy, hr n y x hy hx]
      exact (hU n).2.2 x y hxy)
    (by
      intro x y
      obtain ⟨n, hx, hy, _⟩ := hmem3 x y y
      refine (hfin n).subset ?_
      rintro z ⟨h1, h2⟩
      have key : ∀ t, z ∈ P (n + t) → z ∈ P n := by
        intro t
        induction t with
        | zero => exact id
        | succ t ih =>
          intro hz
          by_cases hz' : z ∈ P (n + t)
          · exact ih hz'
          · have h3 := hout (n + t) x z (hmono (by omega) hx) hz' hz
            have h4 := hout (n + t) y z (hmono (by omega) hy) hz' hz
            by_cases hn : Even (n + t)
            · exact (irr y (tr _ _ _ (h4.1 hn) h2)).elim
            · exact (irr x (tr _ _ _ h1 (h3.2 hn))).elim
      obtain ⟨m, hm⟩ := hmem z
      exact key m (hmono (by omega) hm))
    (by
      intro x
      obtain ⟨n, hx⟩ := hmem x
      obtain ⟨y, hy, hy'⟩ := hnew (2 * n)
      exact ⟨y, (hout (2 * n) x y (hmono (by omega) hx) hy' hy).1 (even_two_mul n)⟩)
    (by
      intro x
      obtain ⟨n, hx⟩ := hmem x
      obtain ⟨y, hy, hy'⟩ := hnew (2 * n + 1)
      exact ⟨y, (hout (2 * n + 1) x y (hmono (by omega) hx) hy' hy).2
        (by rw [Nat.even_add_one, not_not]; exact even_two_mul n)⟩)
  refine ⟨f, ?_⟩
  rintro i j k l hij hjk hkl a d hd ⟨h1, h2, h3, h4⟩
  have r1 := hf i j hij
  have r2 := hf j k hjk
  have r3 := hf k l hkl
  rw [h1, h2] at r1
  rw [h2, h3] at r2
  rw [h3, h4] at r3
  obtain ⟨n, m1, m2, m3⟩ := hmem3 a (a + d) (a + 2 * d)
  obtain ⟨n', m4⟩ := hmem (a + 3 * d)
  have m1 := hmono (by omega : n ≤ n + n') m1
  have m2 := hmono (by omega : n ≤ n + n') m2
  have m3 := hmono (by omega : n ≤ n + n') m3
  have m4 := hmono (by omega : n' ≤ n + n') m4
  rw [hr _ _ _ m1 m2] at r1
  rw [hr _ _ _ m2 m3] at r2
  rw [hr _ _ _ m3 m4] at r3
  by_cases hn : Even (n + n')
  · simp only [Turn, hn, true_and, not_true, false_and, or_false] at r1 r2 r3
    exact hav _ a d hd ⟨r1, r2, r3⟩
  · simp only [Turn, hn, true_and, not_false_iff, false_and, false_or] at r1 r2 r3
    have h5 := hav (n + n') (a + 3 * d) (-d) (by omega)
    rw [show a + 3 * d + -d = a + 2 * d by ring, show a + 3 * d + 2 * -d = a + d by ring,
      show a + 3 * d + 3 * -d = a by ring] at h5
    exact h5 ⟨r3, r2, r1⟩

end Erdos195.DoublyInfinite
