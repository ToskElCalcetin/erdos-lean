import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos612.DiameterUpperBoundTwoModFour

def riseSix (p c b : ℤ) : ℤ :=
  min (max 0 ((p - 3) * (c + 2) + (2 * p + 6) * (b - p))) (3 * (p - 1) * (c + 2))

def jumpSix (p k : ℤ) : ℤ :=
  if k < 0 then 0 else if k ≤ 1 then 12 * p - 12 else if k = 2 then 36 * p else 48 * p

def giftOne (p b : ℤ) : ℤ :=
  if b = 1 then 0 else if b = 2 then 18 * p + 30 else if b ≤ 2 * p then 12 * p - 12
  else if b = 2 * p + 1 then 30 * p else if b = 2 * p + 2 then 54 * p else 78 * p

def giftTwo (p b : ℤ) : ℤ :=
  if b = 1 then -(18 * p + 30) else if b = 2 then 0 else if b < 2 * p then 12 * p - 12
  else if b = 2 * p then 24 * p - 24 else if b = 2 * p + 1 then 42 * p + 6
  else if b = 2 * p + 2 then 66 * p else 90 * p

def giftMid (p c b : ℤ) : ℤ :=
  if b ≤ 2 then 12 - 12 * p else 2 * riseSix p c b + jumpSix p (b - 2 * p - (c + 1) / 2 + 1)

def giftLow (p c b : ℤ) : ℤ :=
  if c = 1 then giftOne p b else if c = 2 then giftTwo p b else giftMid p c b

def giftSix (p b c : ℤ) : ℤ :=
  if c ≤ 2 * p then giftLow p c b
  else if c = 2 * p + 1 then 3 * ((p + 7) * b - (10 * p + 6))
  else if c ≤ 4 * p then 6 * ((p + 7) * b - (10 * p + 6)) - giftLow p (4 * p + 2 - c) b
  else 6 * ((p + 7) * b - (10 * p + 6)) - giftOne p b + 6 * (3 * p + 5) * (c - 4 * p - 1)

def outSix (p b c : ℤ) : ℤ :=
  if b ≤ 4 * p then giftSix p b c else if c ≤ 4 * p then -giftSix p c b else 0

theorem tw {p x y : ℤ} (hp : 5 ≤ p) (h : x ≤ y) : (p - 5) * x ≤ (p - 5) * y :=
  mul_le_mul_of_nonneg_left h (by linarith)

theorem giftOne_cases {p b : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) :
    (b = 1 ∧ p * b = p ∧ giftOne p b = 0) ∨
    (b = 2 ∧ p * b = 2 * p ∧ giftOne p b = 18 * p + 30) ∨
    (3 ≤ b ∧ b ≤ 2 * p ∧ (p - 5) * 3 ≤ (p - 5) * b ∧ (p - 5) * b ≤ (p - 5) * (2 * p) ∧
      giftOne p b = 12 * p - 12) ∨
    (b = 2 * p + 1 ∧ p * b = p * (2 * p + 1) ∧ giftOne p b = 30 * p) ∨
    (b = 2 * p + 2 ∧ p * b = p * (2 * p + 2) ∧ giftOne p b = 54 * p) ∨
    (2 * p + 3 ≤ b ∧ (p - 5) * (2 * p + 3) ≤ (p - 5) * b ∧ giftOne p b = 78 * p) := by
  unfold giftOne
  rcases (by omega : b = 1 ∨ b = 2 ∨ (3 ≤ b ∧ b ≤ 2 * p) ∨ b = 2 * p + 1 ∨ b = 2 * p + 2 ∨
    2 * p + 3 ≤ b) with h | h | h | h | h | h
  · left; subst h; simp
  · right; left; subst h; simp [mul_comm]
  · right; right; left
    refine ⟨h.1, h.2, tw hp h.1, tw hp h.2, ?_⟩
    rw [if_neg (by omega), if_neg (by omega), if_pos h.2]
  · right; right; right; left
    refine ⟨h, by rw [h], ?_⟩
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
  · right; right; right; right; left
    refine ⟨h, by rw [h], ?_⟩
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
  · right; right; right; right; right
    refine ⟨h, tw hp h, ?_⟩
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]

theorem giftTwo_cases {p b : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) :
    (b = 1 ∧ p * b = p ∧ giftTwo p b = -(18 * p + 30)) ∨
    (b = 2 ∧ p * b = 2 * p ∧ giftTwo p b = 0) ∨
    (3 ≤ b ∧ b + 1 ≤ 2 * p ∧ (p - 5) * 3 ≤ (p - 5) * b ∧ (p - 5) * (b + 1) ≤ (p - 5) * (2 * p) ∧
      giftTwo p b = 12 * p - 12) ∨
    (b = 2 * p ∧ p * b = p * (2 * p) ∧ giftTwo p b = 24 * p - 24) ∨
    (b = 2 * p + 1 ∧ p * b = p * (2 * p + 1) ∧ giftTwo p b = 42 * p + 6) ∨
    (b = 2 * p + 2 ∧ p * b = p * (2 * p + 2) ∧ giftTwo p b = 66 * p) ∨
    (2 * p + 3 ≤ b ∧ (p - 5) * (2 * p + 3) ≤ (p - 5) * b ∧ giftTwo p b = 90 * p) := by
  unfold giftTwo
  rcases (by omega : b = 1 ∨ b = 2 ∨ (3 ≤ b ∧ b + 1 ≤ 2 * p) ∨ b = 2 * p ∨ b = 2 * p + 1 ∨
    b = 2 * p + 2 ∨ 2 * p + 3 ≤ b) with h | h | h | h | h | h | h
  · left; subst h; simp
  · right; left; subst h; simp [mul_comm]
  · right; right; left
    refine ⟨h.1, h.2, tw hp h.1, tw hp h.2, ?_⟩
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · right; right; right; left
    refine ⟨h, by rw [h], ?_⟩
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
  · right; right; right; right; left
    refine ⟨h, by rw [h], ?_⟩
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
  · right; right; right; right; right; left
    refine ⟨h, by rw [h], ?_⟩
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos h]
  · right; right; right; right; right; right
    refine ⟨h, tw hp h, ?_⟩
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]

theorem riseSix_cases {p c : ℤ} (hp : 5 ≤ p) (hc : 1 ≤ c) (b : ℤ) :
    (riseSix p c b = 0 ∧ (p - 3) * (c + 2) + (2 * p + 6) * (b - p) ≤ 0) ∨
    (riseSix p c b = (p - 3) * (c + 2) + (2 * p + 6) * (b - p) ∧
      0 ≤ (p - 3) * (c + 2) + (2 * p + 6) * (b - p) ∧
      (p - 3) * (c + 2) + (2 * p + 6) * (b - p) ≤ 3 * (p - 1) * (c + 2)) ∨
    (riseSix p c b = 3 * (p - 1) * (c + 2) ∧
      3 * (p - 1) * (c + 2) ≤ (p - 3) * (c + 2) + (2 * p + 6) * (b - p)) := by
  have hpos : 0 ≤ 3 * (p - 1) * (c + 2) := by
    apply mul_nonneg <;> linarith
  unfold riseSix
  rcases le_total ((p - 3) * (c + 2) + (2 * p + 6) * (b - p)) 0 with h | h
  · left
    exact ⟨by rw [max_eq_left h, min_eq_left hpos], h⟩
  · rcases le_total ((p - 3) * (c + 2) + (2 * p + 6) * (b - p)) (3 * (p - 1) * (c + 2)) with h' | h'
    · right; left
      exact ⟨by rw [max_eq_right h, min_eq_left h'], h, h'⟩
    · right; right
      exact ⟨by rw [max_eq_right h, min_eq_right h'], h'⟩

theorem jumpSix_cases {p b m : ℤ} (hp : 5 ≤ p) :
    (b + 2 ≤ 2 * p + m ∧ (p - 5) * (b + 2) ≤ (p - 5) * (2 * p + m) ∧
      jumpSix p (b - 2 * p - m + 1) = 0) ∨
    (2 * p + m ≤ b + 1 ∧ b ≤ 2 * p + m ∧ (p - 5) * (2 * p + m) ≤ (p - 5) * (b + 1) ∧
      (p - 5) * b ≤ (p - 5) * (2 * p + m) ∧ jumpSix p (b - 2 * p - m + 1) = 12 * p - 12) ∨
    (b = 2 * p + m + 1 ∧ p * b = p * (2 * p + m + 1) ∧ jumpSix p (b - 2 * p - m + 1) = 36 * p) ∨
    (2 * p + m + 2 ≤ b ∧ (p - 5) * (2 * p + m + 2) ≤ (p - 5) * b ∧
      jumpSix p (b - 2 * p - m + 1) = 48 * p) := by
  unfold jumpSix
  rcases (by omega : b + 2 ≤ 2 * p + m ∨ (2 * p + m ≤ b + 1 ∧ b ≤ 2 * p + m) ∨
    b = 2 * p + m + 1 ∨ 2 * p + m + 2 ≤ b) with h | h | h | h
  · left
    exact ⟨h, tw hp h, by rw [if_pos (by omega)]⟩
  · right; left
    exact ⟨h.1, h.2, tw hp h.1, tw hp h.2, by rw [if_neg (by omega), if_pos (by omega)]⟩
  · right; right; left
    exact ⟨h, by rw [h], by rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]⟩
  · right; right; right
    exact ⟨h, tw hp h, by rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]⟩

theorem giftMid_small {p c b : ℤ} (hb : b ≤ 2) : giftMid p c b = 12 - 12 * p := by
  unfold giftMid
  rw [if_pos hb]

theorem giftMid_big {p c b m : ℤ} (hb : 3 ≤ b) (h1 : c ≤ 2 * m) (h2 : 2 * m ≤ c + 1) :
    giftMid p c b = 2 * riseSix p c b + jumpSix p (b - 2 * p - m + 1) := by
  unfold giftMid
  rw [if_neg (by omega), show (c + 1) / 2 = m by omega]

theorem riseSix_nonneg {p c b : ℤ} (hp : 5 ≤ p) (hc : 1 ≤ c) : 0 ≤ riseSix p c b := by
  have h : 0 ≤ 3 * (p - 1) * (c + 2) := by
    apply mul_nonneg <;> linarith
  rcases riseSix_cases hp hc b with ⟨v, -⟩ | ⟨v, a, -⟩ | ⟨v, -⟩ <;> rw [v] <;> assumption

theorem jumpSix_nonneg {p k : ℤ} (hp : 5 ≤ p) : 0 ≤ jumpSix p k := by
  unfold jumpSix
  split_ifs <;> linarith

theorem jumpSix_mono {p k l : ℤ} (hp : 5 ≤ p) (h : k ≤ l) : jumpSix p k ≤ jumpSix p l := by
  unfold jumpSix
  split_ifs <;> first | omega | linarith

theorem giftMid_nonneg {p c b : ℤ} (hp : 5 ≤ p) (hc : 1 ≤ c) (hb : 3 ≤ b) : 0 ≤ giftMid p c b := by
  rw [giftMid_big (m := (c + 1) / 2) hb (by omega) (by omega)]
  have h1 := riseSix_nonneg (b := b) hp hc
  have h2 := jumpSix_nonneg (k := b - 2 * p - (c + 1) / 2 + 1) hp
  linarith

theorem giftOne_nonneg {p b : ℤ} (hp : 5 ≤ p) : 0 ≤ giftOne p b := by
  unfold giftOne
  split_ifs <;> linarith

theorem giftTwo_nonneg {p b : ℤ} (hp : 5 ≤ p) (hb : 2 ≤ b) : 0 ≤ giftTwo p b := by
  unfold giftTwo
  split_ifs <;> first | omega | linarith

theorem giftLow_nonneg {p c b : ℤ} (hp : 5 ≤ p) (hc : 1 ≤ c) (hb : 3 ≤ b) :
    0 ≤ giftLow p c b := by
  unfold giftLow
  split_ifs
  · exact giftOne_nonneg hp
  · exact giftTwo_nonneg hp (by linarith)
  · exact giftMid_nonneg hp hc hb

theorem giftLow_one {p b : ℤ} : giftLow p 1 b = giftOne p b := by
  simp [giftLow]

theorem giftLow_two {p b : ℤ} : giftLow p 2 b = giftTwo p b := by
  simp [giftLow]

theorem giftLow_mid {p c b : ℤ} (hc : 3 ≤ c) : giftLow p c b = giftMid p c b := by
  unfold giftLow
  rw [if_neg (by omega), if_neg (by omega)]

theorem giftSix_low {p b c : ℤ} (hc : c ≤ 2 * p) : giftSix p b c = giftLow p c b := by
  unfold giftSix
  rw [if_pos hc]

theorem giftSix_half {p b : ℤ} :
    giftSix p b (2 * p + 1) = 3 * ((p + 7) * b - (10 * p + 6)) := by
  unfold giftSix
  rw [if_neg (by omega), if_pos rfl]

theorem giftSix_high {p b c : ℤ} (h1 : 2 * p + 2 ≤ c) (h2 : c ≤ 4 * p) :
    giftSix p b c = 6 * ((p + 7) * b - (10 * p + 6)) - giftLow p (4 * p + 2 - c) b := by
  unfold giftSix
  rw [if_neg (by omega), if_neg (by omega), if_pos h2]

theorem giftSix_top {p b c : ℤ} (hp : 5 ≤ p) (h1 : 4 * p + 1 ≤ c) :
    giftSix p b c = 6 * ((p + 7) * b - (10 * p + 6)) - giftOne p b
      + 6 * (3 * p + 5) * (c - 4 * p - 1) := by
  unfold giftSix
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem giftSix_flip {p b c : ℤ} (hp : 5 ≤ p) (h1 : 1 ≤ c) (h2 : c ≤ 4 * p + 1) :
    giftSix p b c + giftSix p b (4 * p + 2 - c) = 6 * ((p + 7) * b - (10 * p + 6)) := by
  rcases (by omega : c = 1 ∨ (2 ≤ c ∧ c ≤ 2 * p) ∨ c = 2 * p + 1 ∨ (2 * p + 2 ≤ c ∧ c ≤ 4 * p) ∨
    c = 4 * p + 1) with h | h | h | h | h
  · rw [h, giftSix_low (by omega), giftSix_top hp (by omega), giftLow_one]
    ring
  · rw [giftSix_low h.2, giftSix_high (by omega) (by omega),
      show 4 * p + 2 - (4 * p + 2 - c) = c by ring]
    ring
  · rw [h, show 4 * p + 2 - (2 * p + 1) = 2 * p + 1 by ring, giftSix_half]
    ring
  · rw [giftSix_high h.1 h.2, giftSix_low (by omega)]
    ring
  · rw [h, giftSix_top hp (by omega), show 4 * p + 2 - (4 * p + 1) = 1 by ring,
      giftSix_low (by omega), giftLow_one]
    ring

theorem riseSix_step {p c b : ℤ} (hp : 5 ≤ p) (hc : 1 ≤ c) :
    riseSix p (c + 1) b ≤ riseSix p c b + 3 * (p - 1) := by
  have t := tw hp hc
  rcases riseSix_cases hp hc b with ⟨v, a1⟩ | ⟨v, a1, a2⟩ | ⟨v, a1⟩ <;>
  rcases riseSix_cases hp (by omega : 1 ≤ c + 1) b with ⟨w, b1⟩ | ⟨w, b1, b2⟩ | ⟨w, b1⟩ <;>
  rw [v, w] <;> linarith

theorem riseSix_le {p c b : ℤ} (hp : 5 ≤ p) (hc : 1 ≤ c) :
    riseSix p c b ≤ 3 * (p - 1) * (c + 2) := by
  rcases riseSix_cases hp hc b with ⟨v, a1⟩ | ⟨v, a1, a2⟩ | ⟨v, a1⟩ <;> rw [v]
  · apply mul_nonneg <;> linarith
  · exact a2

theorem giftLow_step {p c b : ℤ} (hp : 5 ≤ p) (hc : 1 ≤ c) (hc2 : c + 1 ≤ 2 * p) (hb : 1 ≤ b) :
    giftLow p (c + 1) b ≤ giftLow p c b + 6 * (3 * p + 5) := by
  rcases (by omega : c = 1 ∨ c = 2 ∨ 3 ≤ c) with rfl | rfl | h3
  · rw [show (1 : ℤ) + 1 = 2 by norm_num, giftLow_one, giftLow_two]
    rcases giftOne_cases hp hb with ⟨x1, -, v⟩ | ⟨x1, -, v⟩ | ⟨x1, x2, -, -, v⟩ | ⟨x1, -, v⟩ | ⟨x1, -, v⟩ | ⟨x1, -, v⟩ <;>
    rcases giftTwo_cases hp hb with ⟨y1, -, w⟩ | ⟨y1, -, w⟩ | ⟨y1, y2, -, -, w⟩ | ⟨y1, -, w⟩ | ⟨y1, -, w⟩ | ⟨y1, -, w⟩ | ⟨y1, -, w⟩ <;>
    rw [v, w] <;> omega
  · rw [show (2 : ℤ) + 1 = 3 by norm_num, giftLow_two, giftLow_mid le_rfl]
    rcases (by omega : b ≤ 2 ∨ 3 ≤ b) with h | h
    · rw [giftMid_small h]
      rcases (by omega : b = 1 ∨ b = 2) with rfl | rfl <;> simp only [giftTwo] <;> norm_num <;> omega
    · rw [giftMid_big (m := 2) h (by norm_num) (by norm_num)]
      have hr := riseSix_le (b := b) hp (by norm_num : (1 : ℤ) ≤ 3)
      rcases jumpSix_cases (b := b) (m := 2) hp with ⟨x1, x2, w⟩ | ⟨x1, x2, x3, x4, w⟩ | ⟨x1, x2, w⟩ | ⟨x1, x2, w⟩ <;>
      rcases giftTwo_cases hp hb with ⟨y1, -, v⟩ | ⟨y1, -, v⟩ | ⟨y1, y2, -, -, v⟩ | ⟨y1, -, v⟩ | ⟨y1, -, v⟩ | ⟨y1, -, v⟩ | ⟨y1, -, v⟩ <;>
      rw [v, w] <;> omega
  · rw [giftLow_mid h3, giftLow_mid (by omega)]
    rcases (by omega : b ≤ 2 ∨ 3 ≤ b) with h | h
    · rw [giftMid_small h, giftMid_small h]
      omega
    · rw [giftMid_big (m := (c + 1 + 1) / 2) h (by omega) (by omega),
        giftMid_big (m := (c + 1) / 2) h (by omega) (by omega)]
      have h1 := riseSix_step (b := b) hp hc
      have h2 := jumpSix_mono hp
        (by omega : b - 2 * p - (c + 1 + 1) / 2 + 1 ≤ b - 2 * p - (c + 1) / 2 + 1)
      linarith

theorem giftLow_turn {p b : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) (hb2 : b ≤ 4 * p) :
    3 * ((p + 7) * b - (10 * p + 6)) ≤ giftLow p (2 * p) b + 6 * (3 * p + 5) := by
  have hsq : 0 ≤ (p - 5) * (p - 5) := mul_self_nonneg _
  have t1 := tw hp hb2
  rw [giftLow_mid (by omega)]
  rcases (by omega : b ≤ 2 ∨ 3 ≤ b) with h | h
  · have t2 := tw hp h
    rw [giftMid_small h]
    linarith
  · have t2 := tw hp h
    rw [giftMid_big (m := p) h (by omega) (by omega)]
    rcases riseSix_cases hp (by omega : 1 ≤ 2 * p) b with ⟨v, a1⟩ | ⟨v, a1, a2⟩ | ⟨v, a1⟩ <;>
    rcases jumpSix_cases (b := b) (m := p) hp with ⟨x1, x2, w⟩ | ⟨x1, x2, x3, x4, w⟩ | ⟨x1, x2, w⟩ | ⟨x1, x2, w⟩ <;>
    rw [v, w] <;> linarith

theorem giftSix_step {p b c : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) (hb2 : b ≤ 4 * p) (hc : 1 ≤ c) :
    giftSix p b (c + 1) ≤ giftSix p b c + 6 * (3 * p + 5) := by
  rcases (by omega : c + 1 ≤ 2 * p ∨ c = 2 * p ∨ c = 2 * p + 1 ∨ (2 * p + 2 ≤ c ∧ c + 1 ≤ 4 * p) ∨
    c = 4 * p ∨ 4 * p + 1 ≤ c) with h | rfl | rfl | h | rfl | h
  · rw [giftSix_low h, giftSix_low (by omega)]
    exact giftLow_step hp hc h hb
  · rw [giftSix_half, giftSix_low le_rfl]
    exact giftLow_turn hp hb hb2
  · rw [giftSix_high (by omega) (by omega), giftSix_half,
      show 4 * p + 2 - (2 * p + 1 + 1) = 2 * p by ring]
    linarith [giftLow_turn hp hb hb2]
  · rw [giftSix_high (by omega) (by omega), giftSix_high (by omega) (by omega)]
    have := giftLow_step (c := 4 * p + 2 - (c + 1)) hp (by omega) (by omega) hb
    rw [show 4 * p + 2 - (c + 1) + 1 = 4 * p + 2 - c by ring] at this
    linarith
  · rw [giftSix_top hp le_rfl, giftSix_high (by omega) (by omega)]
    have := giftLow_step (c := 1) hp (by omega) (by omega) hb
    rw [giftLow_one] at this
    rw [show 4 * p + 2 - 4 * p = 1 + 1 by ring]
    linarith
  · rw [giftSix_top hp h, giftSix_top hp (by omega)]
    linarith

theorem giftSix_climb {p b c : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) (hb2 : b ≤ 4 * p) (hc : 1 ≤ c)
    {d : ℤ} (h : c ≤ d) : giftSix p b d ≤ giftSix p b c + 6 * (3 * p + 5) * (d - c) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = c + n := ⟨(d - c).toNat, by omega⟩
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    have := giftSix_step hp hb hb2 (by omega : 1 ≤ c + n)
    push_cast
    rw [← add_assoc]
    linarith

theorem outSix_total {p b a c : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (h : 4 * p + 2 ≤ a + c) :
    outSix p b a + outSix p b c ≤
      6 * ((p + 7) * b - (3 * p + 5) * (4 * p + 2 - a - c) - (10 * p + 6)) := by
  rcases (by omega : b ≤ 4 * p ∨ 4 * p + 1 ≤ b) with hb2 | hb2
  · unfold outSix
    rw [if_pos hb2, if_pos hb2]
    rcases (by omega : a ≤ 4 * p + 1 ∨ 4 * p + 2 ≤ a) with h1 | h1
    · have e1 := giftSix_flip (b := b) hp ha h1
      have e2 := giftSix_climb hp hb hb2 (by omega : 1 ≤ 4 * p + 2 - a) (by omega : 4 * p + 2 - a ≤ c)
      linarith
    · have e1 := giftSix_top (b := b) hp (by omega : 4 * p + 1 ≤ a)
      have e2 := giftSix_climb hp hb hb2 le_rfl hc
      rw [giftSix_low (c := 1) (by omega), giftLow_one] at e2
      linarith
  · have key : ∀ x, 1 ≤ x → outSix p b x ≤ 66 * p := by
      intro x hx
      unfold outSix
      rw [if_neg (by omega)]
      split_ifs with hx2
      · rw [giftSix_top hp hb2]
        have hm : 0 ≤ 6 * (3 * p + 5) * (b - 4 * p - 1) := by
          apply mul_nonneg <;> linarith
        have hsq : 0 ≤ (p - 5) * (p - 5) := mul_self_nonneg _
        rcases giftOne_cases hp hx with ⟨x1, y1, v⟩ | ⟨x1, y1, v⟩ | ⟨x1, x2, y1, y2, v⟩ | ⟨x1, y1, v⟩ | ⟨x1, y1, v⟩ | ⟨x1, y1, v⟩ <;>
        rw [v] <;> linarith
      · linarith
    have h1 := key a ha
    have h2 := key c hc
    have t1 := tw hp hb2
    have hsq : 0 ≤ (p - 5) * (p - 5) := mul_self_nonneg _
    have hm : 0 ≤ (3 * p + 5) * (a + c - 4 * p - 2) := by
      apply mul_nonneg <;> linarith
    linarith

theorem giftLow_le_self {p b x : ℤ} (hp : 5 ≤ p) (hb : p + 1 ≤ b) (hb2 : b ≤ 4 * p) (hx : 2 ≤ x)
    (hx2 : x ≤ 2 * p) : giftLow p x b ≤ 6 * ((p + 7) * b - (10 * p + 6)) := by
  have hsq : 0 ≤ (p - 5) * (p - 5) := mul_self_nonneg _
  have t1 := tw hp hb
  have t2 := tw hp hb2
  rcases (by omega : x = 2 ∨ 3 ≤ x) with rfl | hx3
  · rw [giftLow_two]
    rcases giftTwo_cases hp (by omega : 1 ≤ b) with ⟨y1, y2, v⟩ | ⟨y1, y2, v⟩ | ⟨y1, y2, y3, y4, v⟩ | ⟨y1, y2, v⟩ | ⟨y1, y2, v⟩ | ⟨y1, y2, v⟩ | ⟨y1, y2, v⟩ <;>
    rw [v] <;> linarith
  · rw [giftLow_mid hx3]
    obtain ⟨m, hm1, hm2⟩ : ∃ m : ℤ, x ≤ 2 * m ∧ 2 * m ≤ x + 1 :=
      ⟨(x + 1) / 2, by omega, by omega⟩
    have t3 := tw hp hx3
    have t4 := tw hp hx2
    have t5 := tw hp hm1
    have t6 := tw hp hm2
    rw [giftMid_big (m := m) (by omega) hm1 hm2]
    rcases riseSix_cases hp (by omega : 1 ≤ x) b with ⟨v, a1⟩ | ⟨v, a1, a2⟩ | ⟨v, a1⟩ <;>
    rcases jumpSix_cases (b := b) (m := m) hp with ⟨x1, x2, w⟩ | ⟨x1, x2, x3, x4, w⟩ | ⟨x1, x2, w⟩ | ⟨x1, x2, w⟩ <;>
    rw [v, w] <;> linarith

theorem swap_low {p b c : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) (hbc : b ≤ c) (hc : c ≤ 2 * p) :
    0 ≤ giftLow p c b + giftLow p b c := by
  rcases (by omega : b = 1 ∨ b = 2 ∨ 3 ≤ b) with rfl | rfl | h3
  · rcases (by omega : c = 1 ∨ c = 2 ∨ 3 ≤ c) with rfl | rfl | h
    · simp [giftLow, giftOne]
    · simp [giftLow, giftOne, giftTwo]
    · rw [giftLow_mid h, giftMid_small (by norm_num), giftLow_one]
      unfold giftOne
      rw [if_neg (by omega), if_neg (by omega), if_pos hc]
      linarith
  · rcases (by omega : c = 2 ∨ 3 ≤ c) with rfl | h
    · simp [giftLow, giftTwo]
    · rw [giftLow_mid h, giftMid_small (by norm_num), giftLow_two]
      unfold giftTwo
      rw [if_neg (by omega), if_neg (by omega)]
      split_ifs <;> first | omega | linarith
  · have h1 := giftLow_nonneg (c := c) hp (by omega) h3
    have h2 := giftLow_nonneg (c := b) (b := c) hp (by omega) (by omega)
    linarith

theorem swap_half {p b : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) (hb2 : b ≤ 2 * p) :
    0 ≤ 3 * ((p + 7) * b - (10 * p + 6)) + giftLow p b (2 * p + 1) := by
  have hsq : 0 ≤ (p - 5) * (p - 5) := mul_self_nonneg _
  have t2 := tw hp hb2
  rcases (by omega : b = 1 ∨ b = 2 ∨ 3 ≤ b) with rfl | rfl | h3
  · rw [giftLow_one]
    unfold giftOne
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    linarith
  · rw [giftLow_two]
    unfold giftTwo
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    linarith
  · have t1 := tw hp h3
    rw [giftLow_mid h3, giftMid_big (m := (b + 1) / 2) (by omega) (by omega) (by omega)]
    have h2 := jumpSix_nonneg (k := 2 * p + 1 - 2 * p - (b + 1) / 2 + 1) hp
    rcases riseSix_cases hp (by omega : 1 ≤ b) (2 * p + 1) with ⟨v, a1⟩ | ⟨v, a1, a2⟩ | ⟨v, a1⟩ <;>
    rw [v] <;> linarith

theorem swap_high {p b c : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) (hb2 : b ≤ 2 * p + 1)
    (hc : 2 * p + 2 ≤ c) (hc2 : c ≤ 4 * p) :
    0 ≤ 6 * ((p + 7) * b - (10 * p + 6)) - giftLow p (4 * p + 2 - c) b + giftSix p c b := by
  have hsq : 0 ≤ (p - 5) * (p - 5) := mul_self_nonneg _
  have u1 := tw hp hc
  have u2 := tw hp hc2
  rcases (by omega : b ≤ 2 ∨ (3 ≤ b ∧ b ≤ p) ∨ p + 1 ≤ b) with h | h | h
  · have hx : giftLow p (4 * p + 2 - c) b ≤ 0 := by
      rcases (by omega : c = 4 * p ∨ c ≤ 4 * p - 1) with rfl | h4
      · rw [show 4 * p + 2 - 4 * p = 2 by ring, giftLow_two]
        unfold giftTwo
        split_ifs <;> first | omega | linarith
      · rw [giftLow_mid (by omega), giftMid_small h]
        linarith
    rw [giftSix_low (by omega)]
    rcases (by omega : b = 1 ∨ b = 2) with rfl | rfl
    · rw [giftLow_one] at *
      unfold giftOne
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      split_ifs <;> linarith
    · rw [giftLow_two] at *
      unfold giftTwo
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      split_ifs <;> linarith
  · have t1 := tw hp h.1
    have t2 := tw hp h.2
    have hcap : riseSix p b c = 3 * (p - 1) * (b + 2) := by
      rcases riseSix_cases hp (by omega : 1 ≤ b) c with ⟨v, a1⟩ | ⟨v, a1, a2⟩ | ⟨v, a1⟩
      · exfalso; linarith
      · rw [v]
        have : 0 ≤ (p - 5) * (c - 2 * p - 2) := by linarith
        have : 0 ≤ (p - 5) * (p - b) := by linarith
        linarith
      · exact v
    rw [giftSix_low (by omega), giftLow_mid h.1,
      giftMid_big (b := c) (m := (b + 1) / 2) (by omega) (by omega) (by omega), hcap]
    rcases (by omega : c = 4 * p ∨ c ≤ 4 * p - 1) with rfl | h4
    · rw [show 4 * p + 2 - 4 * p = 2 by ring, giftLow_two]
      unfold giftTwo jumpSix
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]
      linarith
    · rw [giftLow_mid (by omega),
        giftMid_big (m := (4 * p + 2 - c + 1) / 2) h.1 (by omega) (by omega)]
      have hj : jumpSix p (b - 2 * p - (4 * p + 2 - c + 1) / 2 + 1) = 0 := by
        unfold jumpSix
        rw [if_pos (by omega)]
      rw [hj]
      have hj2 := jumpSix_nonneg (k := c - 2 * p - (b + 1) / 2 + 1) hp
      rcases (by omega : b = 3 ∨ 4 ≤ b) with rfl | hb4
      · have hj3 := jumpSix_mono hp (by omega : 1 ≤ c - 2 * p - (3 + 1) / 2 + 1)
        have hj4 : jumpSix p 1 = 12 * p - 12 := by simp [jumpSix]
        rcases riseSix_cases hp (by omega : 1 ≤ 4 * p + 2 - c) 3 with ⟨v, a1⟩ | ⟨v, a1, a2⟩ | ⟨v, a1⟩ <;>
        rw [v] <;> linarith
      · have t3 := tw hp hb4
        rcases riseSix_cases hp (by omega : 1 ≤ 4 * p + 2 - c) b with ⟨v, a1⟩ | ⟨v, a1, a2⟩ | ⟨v, a1⟩ <;>
        rw [v] <;> linarith
  · have h1 := giftLow_le_self (x := 4 * p + 2 - c) hp h (by omega) (by omega) (by omega)
    have h2 : 0 ≤ giftSix p c b := by
      rcases (by omega : b ≤ 2 * p ∨ b = 2 * p + 1) with h2 | rfl
      · rw [giftSix_low h2]
        exact giftLow_nonneg hp (by omega) (by omega)
      · rw [giftSix_half]
        linarith
    linarith

theorem giftSix_swap {p b c : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) (hbc : b ≤ c) (hc : c ≤ 4 * p) :
    0 ≤ giftSix p b c + giftSix p c b := by
  rcases (by omega : c ≤ 2 * p ∨ c = 2 * p + 1 ∨ 2 * p + 2 ≤ c) with h | rfl | h
  · rw [giftSix_low h, giftSix_low (by omega)]
    exact swap_low hp hb hbc h
  · rw [giftSix_half]
    rcases (by omega : b ≤ 2 * p ∨ b = 2 * p + 1) with h2 | rfl
    · rw [giftSix_low h2]
      exact swap_half hp hb h2
    · rw [giftSix_half]
      have hsq : 0 ≤ (p - 5) * (p - 5) := mul_self_nonneg _
      linarith
  · rcases (by omega : b ≤ 2 * p + 1 ∨ 2 * p + 2 ≤ b) with h2 | h2
    · rw [giftSix_high h hc]
      exact swap_high hp hb h2 h hc
    · rw [giftSix_high h hc, giftSix_high h2 (by omega)]
      have h3 := giftLow_le_self (b := b) (x := 4 * p + 2 - c) hp (by omega) (by omega) (by omega) (by omega)
      have h4 := giftLow_le_self (b := c) (x := 4 * p + 2 - b) hp (by omega) (by omega) (by omega) (by omega)
      linarith

theorem outSix_swap {p b c : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    0 ≤ outSix p b c + outSix p c b := by
  unfold outSix
  split_ifs with h1 h2 h2
  · rcases le_total b c with h | h
    · exact giftSix_swap hp hb h h2
    · linarith [giftSix_swap hp hc h h1]
  · simp
  · simp
  · simp

theorem jumpSix_neg {p k : ℤ} (hk : k < 0) : jumpSix p k = 0 := by
  unfold jumpSix
  rw [if_pos hk]

theorem single_mid {p b e q c : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) (hbe : b ≤ e) (hq : 1 ≤ q)
    (hqc : 2 * q ≤ c) (hc3 : 3 ≤ c) (hc : c ≤ 2 * p) (h : b + e = 4 * p + 2 - q) :
    0 ≤ giftMid p c b + giftMid p c e + 6 * ((p + 7) * c - (3 * p + 5) * q - (10 * p + 6)) := by
  obtain ⟨m, hm2, hm⟩ : ∃ m : ℤ, 2 ≤ m ∧ ((c = 2 * m ∧ q ≤ m) ∨ (c = 2 * m - 1 ∧ q + 1 ≤ m)) :=
    ⟨(c + 1) / 2, by omega, by omega⟩
  obtain rfl : q = 4 * p + 2 - b - e := by omega
  have hsq : 0 ≤ (p - 5) * (p - 5) := mul_self_nonneg _
  have t1 := tw hp hbe
  have t2 := tw hp hq
  have t3 := tw hp hm2
  have t4 := tw hp hc
  have t5 := tw hp hb
  have he : 3 ≤ e := by omega
  rcases hm with ⟨rfl, hqm⟩ | ⟨rfl, hqm⟩
  all_goals
    have t7 := tw hp hqm
    rw [giftMid_big (m := m) he (by omega) (by omega)]
    rcases (by omega : b ≤ 2 ∨ 3 ≤ b) with hb2 | hb3
  · rw [giftMid_small hb2]
    have t8 := tw hp hb2
    rcases riseSix_cases hp (by omega : 1 ≤ 2 * m) e with ⟨v, a1⟩ | ⟨v, a1, a2⟩ | ⟨v, a1⟩ <;>
    rcases jumpSix_cases (b := e) (m := m) hp with ⟨x1, x2, w⟩ | ⟨x1, x2, x3, x4, w⟩ | ⟨x1, x2, w⟩ | ⟨x1, x2, w⟩ <;>
    rw [v, w] <;> clear v w <;> linarith
  · rw [giftMid_big (m := m) hb3 (by omega) (by omega), jumpSix_neg (by omega)]
    have t8 := tw hp hb3
    rcases riseSix_cases hp (by omega : 1 ≤ 2 * m) e with ⟨v, a1⟩ | ⟨v, a1, a2⟩ | ⟨v, a1⟩ <;>
    rcases jumpSix_cases (b := e) (m := m) hp with ⟨x1, x2, w⟩ | ⟨x1, x2, x3, x4, w⟩ | ⟨x1, x2, w⟩ | ⟨x1, x2, w⟩ <;>
    rcases riseSix_cases hp (by omega : 1 ≤ 2 * m) b with ⟨v', b1⟩ | ⟨v', b1, b2⟩ | ⟨v', b1⟩ <;>
    rw [v, w, v'] <;> clear v w v' <;> linarith
  · rw [giftMid_small hb2]
    have t8 := tw hp hb2
    rcases riseSix_cases hp (by omega : 1 ≤ 2 * m - 1) e with ⟨v, a1⟩ | ⟨v, a1, a2⟩ | ⟨v, a1⟩ <;>
    rcases jumpSix_cases (b := e) (m := m) hp with ⟨x1, x2, w⟩ | ⟨x1, x2, x3, x4, w⟩ | ⟨x1, x2, w⟩ | ⟨x1, x2, w⟩ <;>
    rw [v, w] <;> clear v w <;> linarith
  · rw [giftMid_big (m := m) hb3 (by omega) (by omega), jumpSix_neg (by omega)]
    have t8 := tw hp hb3
    rcases riseSix_cases hp (by omega : 1 ≤ 2 * m - 1) e with ⟨v, a1⟩ | ⟨v, a1, a2⟩ | ⟨v, a1⟩ <;>
    rcases jumpSix_cases (b := e) (m := m) hp with ⟨x1, x2, w⟩ | ⟨x1, x2, x3, x4, w⟩ | ⟨x1, x2, w⟩ | ⟨x1, x2, w⟩ <;>
    rcases riseSix_cases hp (by omega : 1 ≤ 2 * m - 1) b with ⟨v', b1⟩ | ⟨v', b1, b2⟩ | ⟨v', b1⟩ <;>
    rw [v, w, v'] <;> clear v w v' <;> linarith

theorem single_high {p b e q x : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) (hbe : b ≤ e) (hq : 1 ≤ q)
    (hqx : 2 * q ≤ 4 * p + 2 - x) (hx3 : 3 ≤ x) (hx : x ≤ 2 * p) (h : b + e = 4 * p + 2 - q) :
    giftMid p x b + giftMid p x e ≤ 6 * ((p + 7) * b - (10 * p + 6)) + 6 * ((p + 7) * e - (10 * p + 6))
      + 6 * ((p + 7) * (4 * p + 2 - x) - (3 * p + 5) * q - (10 * p + 6)) := by
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℤ, x ≤ 2 * m ∧ 2 * m ≤ x + 1 :=
    ⟨(x + 1) / 2, by omega, by omega⟩
  obtain rfl : q = 4 * p + 2 - b - e := by omega
  have hsq : 0 ≤ (p - 5) * (p - 5) := mul_self_nonneg _
  have t1 := tw hp hbe
  have t2 := tw hp hq
  have t3 := tw hp hqx
  have t4 := tw hp hx
  have t5 := tw hp hx3
  have t6 := tw hp hm1
  have t7 := tw hp hm2
  have he : 3 ≤ e := by omega
  rw [giftMid_big (m := m) he hm1 hm2]
  rcases (by omega : b ≤ 2 ∨ 3 ≤ b) with hb2 | hb3
  · rw [giftMid_small hb2]
    have t8 := tw hp hb2
    have t9 := tw hp hb
    rcases riseSix_cases hp (by omega : 1 ≤ x) e with ⟨v, a1⟩ | ⟨v, a1, a2⟩ | ⟨v, a1⟩ <;>
    rcases jumpSix_cases (b := e) (m := m) hp with ⟨x1, x2, w⟩ | ⟨x1, x2, x3, x4, w⟩ | ⟨x1, x2, w⟩ | ⟨x1, x2, w⟩ <;>
    rw [v, w] <;> clear v w <;> linarith
  · rw [giftMid_big (m := m) hb3 hm1 hm2, jumpSix_neg (by omega)]
    have t8 := tw hp hb3
    rcases riseSix_cases hp (by omega : 1 ≤ x) e with ⟨v, a1⟩ | ⟨v, a1, a2⟩ | ⟨v, a1⟩ <;>
    rcases jumpSix_cases (b := e) (m := m) hp with ⟨x1, x2, w⟩ | ⟨x1, x2, x3, x4, w⟩ | ⟨x1, x2, w⟩ | ⟨x1, x2, w⟩ <;>
    rcases riseSix_cases hp (by omega : 1 ≤ x) b with ⟨v', b1⟩ | ⟨v', b1, b2⟩ | ⟨v', b1⟩ <;>
    rw [v, w, v'] <;> clear v w v' <;> linarith

theorem single_two {p b e : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) (hbe : b ≤ e) (h : b + e = 4 * p + 1) :
    0 ≤ giftTwo p b + giftTwo p e + 6 * ((p + 7) * 2 - (3 * p + 5) * 1 - (10 * p + 6)) := by
  rcases giftTwo_cases hp hb with ⟨y1, -, v⟩ | ⟨y1, -, v⟩ | ⟨y1, y2, -, -, v⟩ | ⟨y1, -, v⟩ | ⟨y1, -, v⟩ | ⟨y1, -, v⟩ | ⟨y1, -, v⟩ <;>
  rcases giftTwo_cases hp (by omega : 1 ≤ e) with ⟨z1, -, w⟩ | ⟨z1, -, w⟩ | ⟨z1, z2, -, -, w⟩ | ⟨z1, -, w⟩ | ⟨z1, -, w⟩ | ⟨z1, -, w⟩ | ⟨z1, -, w⟩ <;>
  rw [v, w] <;> omega

theorem single_high_two {p b e q : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) (hbe : b ≤ e) (hq : 1 ≤ q)
    (hqx : q ≤ 2 * p) (h : b + e = 4 * p + 2 - q) :
    giftTwo p b + giftTwo p e ≤ 6 * ((p + 7) * b - (10 * p + 6)) + 6 * ((p + 7) * e - (10 * p + 6))
      + 6 * ((p + 7) * (4 * p) - (3 * p + 5) * q - (10 * p + 6)) := by
  obtain rfl : q = 4 * p + 2 - b - e := by omega
  have hsq : 0 ≤ (p - 5) * (p - 5) := mul_self_nonneg _
  have t1 := tw hp hbe
  have t2 := tw hp hq
  have t3 := tw hp hqx
  rcases giftTwo_cases hp hb with ⟨y1, y2, v⟩ | ⟨y1, y2, v⟩ | ⟨y1, y2, y3, y4, v⟩ | ⟨y1, y2, v⟩ | ⟨y1, y2, v⟩ | ⟨y1, y2, v⟩ | ⟨y1, y2, v⟩
  on_goal 7 => exfalso; omega
  on_goal 6 => exfalso; omega
  on_goal 5 => exfalso; omega
  all_goals
    rw [v]; clear v
    rcases giftTwo_cases hp (by omega : 1 ≤ e) with ⟨z1, z2, w⟩ | ⟨z1, z2, w⟩ | ⟨z1, z2, z3, z4, w⟩ | ⟨z1, z2, w⟩ | ⟨z1, z2, w⟩ | ⟨z1, z2, w⟩ | ⟨z1, z2, w⟩ <;>
    rw [w] <;> clear w <;> linarith

theorem single_top {p b e q c : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) (hbe : b ≤ e) (hq : 1 ≤ q)
    (hc : (c = 4 * p + 1 ∧ q ≤ 2 * p) ∨ (4 * p + 2 ≤ c ∧ 2 * q ≤ c)) (h : b + e = 4 * p + 2 - q) :
    giftOne p b + giftOne p e ≤ 6 * ((p + 7) * b - (10 * p + 6)) + 6 * ((p + 7) * e - (10 * p + 6))
      + 12 * (3 * p + 5) * (c - 4 * p - 1)
      + 6 * ((p + 7) * c - (3 * p + 5) * q - (10 * p + 6)) := by
  obtain rfl : q = 4 * p + 2 - b - e := by omega
  have hsq : 0 ≤ (p - 5) * (p - 5) := mul_self_nonneg _
  have t1 := tw hp hbe
  have t2 := tw hp hq
  rcases hc with ⟨rfl, hqx⟩ | ⟨hc1, hqx⟩
  all_goals
    have t3 := tw hp hqx
    rcases giftOne_cases hp hb with ⟨y1, y2, v⟩ | ⟨y1, y2, v⟩ | ⟨y1, y2, y3, y4, v⟩ | ⟨y1, y2, v⟩ | ⟨y1, y2, v⟩ | ⟨y1, y2, v⟩
    on_goal 6 => exfalso; omega
    on_goal 5 => exfalso; omega
    on_goal 4 => exfalso; omega
    all_goals
      rw [v]; clear v
      rcases giftOne_cases hp (by omega : 1 ≤ e) with ⟨z1, z2, w⟩ | ⟨z1, z2, w⟩ | ⟨z1, z2, z3, z4, w⟩ | ⟨z1, z2, w⟩ | ⟨z1, z2, w⟩ | ⟨z1, z2, w⟩ <;>
      rw [w] <;> clear w <;> first | linarith | linarith [tw hp hc1]

theorem triple_top {p b e q c : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) (hbe : b ≤ e)
    (hqc : c + 1 ≤ 2 * q) (hc : 4 * p + 2 ≤ 2 * (c - q)) (h : b + e = 4 * p + 2 - q) :
    giftOne p b + giftOne p e ≤ 6 * ((p + 7) * b - (10 * p + 6)) + 6 * ((p + 7) * e - (10 * p + 6))
      + 12 * (3 * p + 5) * (c - 4 * p - 1)
      + 6 * ((p + 7) * c - (3 * p + 5) * q - (10 * p + 6)) := by
  obtain rfl : q = 4 * p + 2 - b - e := by omega
  have hsq : 0 ≤ (p - 5) * (p - 5) := mul_self_nonneg _
  have t1 := tw hp hbe
  have t2 := tw hp hqc
  have t3 := tw hp hc
  rcases giftOne_cases hp hb with ⟨y1, y2, v⟩ | ⟨y1, y2, v⟩ | ⟨y1, y2, y3, y4, v⟩ | ⟨y1, y2, v⟩ | ⟨y1, y2, v⟩ | ⟨y1, y2, v⟩
  on_goal 6 => exfalso; omega
  on_goal 5 => exfalso; omega
  on_goal 4 => exfalso; omega
  all_goals
    rw [v]; clear v
    rcases giftOne_cases hp (by omega : 1 ≤ e) with ⟨z1, z2, w⟩ | ⟨z1, z2, w⟩ | ⟨z1, z2, z3, z4, w⟩ | ⟨z1, z2, w⟩ | ⟨z1, z2, w⟩ | ⟨z1, z2, w⟩ <;>
    rw [w] <;> clear w <;> linarith

theorem single_ordered {p b e q c : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) (hbe : b ≤ e) (hq : 1 ≤ q)
    (hqc : 2 * q ≤ c) (h : b + e = 4 * p + 2 - q) :
    0 ≤ giftSix p b c + giftSix p e c + 6 * ((p + 7) * c - (3 * p + 5) * q - (10 * p + 6)) := by
  rcases (by omega : c = 2 ∨ (3 ≤ c ∧ c ≤ 2 * p) ∨ c = 2 * p + 1 ∨
    (2 * p + 2 ≤ c ∧ c ≤ 4 * p - 1) ∨ c = 4 * p ∨ 4 * p + 1 ≤ c) with rfl | h1 | rfl | h1 | rfl | h1
  · obtain rfl : q = 1 := by omega
    rw [giftSix_low (by omega), giftSix_low (by omega), giftLow_two, giftLow_two]
    exact single_two hp hb hbe (by omega)
  · rw [giftSix_low h1.2, giftSix_low h1.2, giftLow_mid h1.1, giftLow_mid h1.1]
    exact single_mid hp hb hbe hq hqc h1.1 h1.2 h
  · rw [giftSix_half, giftSix_half]
    obtain rfl : q = 4 * p + 2 - b - e := by omega
    have hsq : 0 ≤ (p - 5) * (p - 5) := mul_self_nonneg _
    have t := tw hp (by omega : 4 * p + 2 - b - e ≤ p)
    linarith
  · rw [giftSix_high h1.1 (by omega), giftSix_high h1.1 (by omega), giftLow_mid (by omega),
      giftLow_mid (by omega)]
    have := single_high (x := 4 * p + 2 - c) hp hb hbe hq (by omega) (by omega) (by omega) h
    rw [show 4 * p + 2 - (4 * p + 2 - c) = c by ring] at this
    linarith
  · rw [giftSix_high (by omega) le_rfl, giftSix_high (by omega) le_rfl,
      show 4 * p + 2 - 4 * p = 2 by ring, giftLow_two, giftLow_two]
    have := single_high_two hp hb hbe hq (by omega) h
    linarith
  · rw [giftSix_top hp h1, giftSix_top hp h1]
    have := single_top hp hb hbe hq (by omega : (c = 4 * p + 1 ∧ q ≤ 2 * p) ∨ (4 * p + 2 ≤ c ∧ 2 * q ≤ c)) h
    linarith

theorem single_run {p b e q c : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) (he : 1 ≤ e) (hq : 1 ≤ q)
    (hqc : 2 * q ≤ c) (h : b + e = 4 * p + 2 - q) :
    0 ≤ giftSix p b c + giftSix p e c + 6 * ((p + 7) * c - (3 * p + 5) * q - (10 * p + 6)) := by
  rcases le_total b e with h1 | h1
  · exact single_ordered hp hb h1 hq hqc h
  · linarith [single_ordered hp he h1 hq hqc (by omega)]

theorem triple_run {p b e q c : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) (he : 1 ≤ e)
    (hqc : c + 1 ≤ 2 * q) (hc : 4 * p + 2 ≤ 2 * (c - q)) (h : b + e = 4 * p + 2 - q) :
    0 ≤ giftSix p b c + giftSix p e c + 6 * ((p + 7) * c - (3 * p + 5) * q - (10 * p + 6)) := by
  rw [giftSix_top hp (by omega), giftSix_top hp (by omega)]
  rcases le_total b e with h1 | h1
  · linarith [triple_top hp hb h1 hqc hc h]
  · linarith [triple_top hp he h1 hqc hc (by omega)]

theorem end_low {p a y : ℤ} (hp : 5 ≤ p) (ha : 1 ≤ a) (ha2 : a ≤ 4 * p - 2) (hy : 3 ≤ y)
    (hy2 : y ≤ 2 * p + 1) : 6 * p - 30 ≤ giftSix p a y + 36 * p + 12 - 24 * a := by
  have hsq : 0 ≤ (p - 5) * (p - 5) := mul_self_nonneg _
  have t1 := tw hp ha
  have t2 := tw hp ha2
  rcases (by omega : y ≤ 2 * p ∨ y = 2 * p + 1) with h | rfl
  · have t3 := tw hp h
    have t4 := tw hp hy
    rw [giftSix_low h, giftLow_mid hy]
    rcases (by omega : a ≤ 2 ∨ 3 ≤ a) with h2 | h2
    · rw [giftMid_small h2]
      linarith
    · obtain ⟨m, hm1, hm2⟩ : ∃ m : ℤ, y ≤ 2 * m ∧ 2 * m ≤ y + 1 :=
        ⟨(y + 1) / 2, by omega, by omega⟩
      have t5 := tw hp hm1
      have t6 := tw hp hm2
      rw [giftMid_big (m := m) h2 hm1 hm2]
      rcases le_total a p with h3 | h3
      · have h4 := riseSix_nonneg (b := a) hp (by omega : 1 ≤ y)
        have h5 := jumpSix_nonneg (k := a - 2 * p - m + 1) hp
        linarith
      · have t7 := tw hp h3
        rcases riseSix_cases hp (by omega : 1 ≤ y) a with ⟨v, a1⟩ | ⟨v, a1, a2⟩ | ⟨v, a1⟩ <;>
        rcases jumpSix_cases (b := a) (m := m) hp with ⟨x1, x2, w⟩ | ⟨x1, x2, x3, x4, w⟩ | ⟨x1, x2, w⟩ | ⟨x1, x2, w⟩ <;>
        rw [v, w] <;> clear v w <;> linarith
  · rw [giftSix_half]
    linarith

theorem end_one {p y : ℤ} (hy : 2 * p + 2 ≤ y) (hy2 : y ≤ 4 * p - 1) :
    giftSix p 1 y + 36 * p + 12 - 24 * 1 = -6 * p - 18 := by
  rw [giftSix_high hy (by omega), giftLow_mid (by omega), giftMid_small (by norm_num)]
  ring

theorem end_two {p y : ℤ} (hy : 2 * p + 2 ≤ y) (hy2 : y ≤ 4 * p - 1) :
    giftSix p 2 y + 36 * p + 12 - 24 * 2 = 0 := by
  rw [giftSix_high hy (by omega), giftLow_mid (by omega), giftMid_small (by norm_num)]
  ring

theorem end_three {p y : ℤ} (hp : 5 ≤ p) (hy : 2 * p + 2 ≤ y) (hy2 : y ≤ 4 * p - 1) :
    30 - 6 * p ≤ giftSix p 3 y + 36 * p + 12 - 24 * 3 := by
  have hsq : 0 ≤ (p - 5) * (p - 5) := mul_self_nonneg _
  have t1 := tw hp hy
  have t2 := tw hp hy2
  rw [giftSix_high hy (by omega), giftLow_mid (by omega),
    giftMid_big (m := (4 * p + 2 - y + 1) / 2) le_rfl (by omega) (by omega)]
  have hj : jumpSix p (3 - 2 * p - (4 * p + 2 - y + 1) / 2 + 1) = 0 := by
    unfold jumpSix
    rw [if_pos (by omega)]
  rw [hj]
  rcases riseSix_cases hp (by omega : 1 ≤ 4 * p + 2 - y) 3 with ⟨v, a1⟩ | ⟨v, a1, a2⟩ | ⟨v, a1⟩ <;>
  rw [v] <;> linarith

theorem end_four {p a y : ℤ} (hp : 5 ≤ p) (ha : 4 ≤ a) (ha2 : a ≤ 4 * p - 2)
    (hy : 2 * p + 2 ≤ y) (hy2 : y ≤ 4 * p - 1) :
    0 ≤ giftSix p a y + 36 * p + 12 - 24 * a := by
  have hsq : 0 ≤ (p - 5) * (p - 5) := mul_self_nonneg _
  have t1 := tw hp hy
  have t2 := tw hp hy2
  have t3 := tw hp ha
  have t4 := tw hp ha2
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℤ, 4 * p + 2 - y ≤ 2 * m ∧ 2 * m ≤ 4 * p + 2 - y + 1 :=
    ⟨(4 * p + 2 - y + 1) / 2, by omega, by omega⟩
  have t5 := tw hp hm1
  have t6 := tw hp hm2
  rw [giftSix_high hy (by omega), giftLow_mid (by omega), giftMid_big (m := m) (by omega) hm1 hm2]
  rcases riseSix_cases hp (by omega : 1 ≤ 4 * p + 2 - y) a with ⟨v, a1⟩ | ⟨v, a1, a2⟩ | ⟨v, a1⟩ <;>
  rcases jumpSix_cases (b := a) (m := m) hp with ⟨x1, x2, w⟩ | ⟨x1, x2, x3, x4, w⟩ | ⟨x1, x2, w⟩ | ⟨x1, x2, w⟩ <;>
  rw [v, w] <;> clear v w <;> linarith

theorem end_cases {p a y : ℤ} (hp : 5 ≤ p) (ha : 1 ≤ a) (ha2 : a ≤ 4 * p - 2) (hy : 3 ≤ y)
    (hy2 : y ≤ 4 * p - 1) : ∃ u, giftSix p a y = u - 36 * p - 12 + 24 * a ∧
      ((y ≤ 2 * p + 1 ∧ 6 * p - 30 ≤ u) ∨ (2 * p + 2 ≤ y ∧ a = 1 ∧ -6 * p - 18 ≤ u) ∨
        (2 * p + 2 ≤ y ∧ a = 3 ∧ 30 - 6 * p ≤ u) ∨
        (2 * p + 2 ≤ y ∧ (a = 2 ∨ 4 ≤ a) ∧ 0 ≤ u)) := by
  refine ⟨giftSix p a y + 36 * p + 12 - 24 * a, by ring, ?_⟩
  rcases (by omega : y ≤ 2 * p + 1 ∨ 2 * p + 2 ≤ y) with h | h
  · exact Or.inl ⟨h, end_low hp ha ha2 hy h⟩
  · rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3 ∨ 4 ≤ a) with rfl | rfl | rfl | h2
    · exact Or.inr (Or.inl ⟨h, rfl, (end_one h hy2).ge⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h, Or.inl rfl, (end_two h hy2).ge⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h, rfl, end_three hp h hy2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, Or.inr h2, end_four hp h2 ha2 h hy2⟩))

theorem pair_plain {p a b y z q r : ℤ} (hp : 5 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) (hq : 1 ≤ q)
    (hr : 1 ≤ r) (h1 : a + z = 4 * p + 2 - q) (h2 : y + b = 4 * p + 2 - r) (hy : 2 * q + r ≤ y)
    (hz : q + 2 * r ≤ z) (hy4 : y ≤ 4 * p - 1) (hz4 : z ≤ 4 * p - 1) :
    0 ≤ giftSix p a y + giftSix p b z + 6 * ((p + 7) * y - (3 * p + 5) * q - (10 * p + 6))
      + 6 * ((p + 7) * z - (3 * p + 5) * r - (10 * p + 6)) := by
  have hsq : 0 ≤ (p - 5) * (p - 5) := mul_self_nonneg _
  have t1 := tw hp ha
  have t2 := tw hp hb
  have t3 := tw hp hq
  have t4 := tw hp hr
  have t5 := tw hp hy
  have t6 := tw hp hz
  obtain ⟨u, hu, hu2⟩ := end_cases (a := a) (y := y) hp ha (by omega) (by omega) hy4
  obtain ⟨v, hv, hv2⟩ := end_cases (a := b) (y := z) hp hb (by omega) (by omega) hz4
  have t7 := tw hp (by omega : (0 : ℤ) ≤ z - q - 2 * r)
  have t8 := tw hp (by omega : (0 : ℤ) ≤ y - 2 * q - r)
  have k1 : 0 ≤ u + 6 * (p + 3) * (z - q - 2 * r) := by
    rcases hu2 with ⟨x1, x2⟩ | ⟨x1, x3, x2⟩ | ⟨x1, x3, x2⟩ | ⟨x1, x3, x2⟩
    · linarith
    · have h9 : 1 ≤ z - q - 2 * r := by omega
      linarith [tw hp h9]
    · have h9 : 1 ≤ z - q - 2 * r := by omega
      linarith [tw hp h9]
    · linarith
  have k2 : 0 ≤ v + 6 * (p + 3) * (y - 2 * q - r) := by
    rcases hv2 with ⟨x1, x2⟩ | ⟨x1, x3, x2⟩ | ⟨x1, x3, x2⟩ | ⟨x1, x3, x2⟩
    · linarith
    · have h9 : 1 ≤ y - 2 * q - r := by omega
      linarith [tw hp h9]
    · have h9 : 1 ≤ y - 2 * q - r := by omega
      linarith [tw hp h9]
    · linarith
  rw [hu, hv]
  clear hu hv hu2 hv2
  obtain rfl : q = 4 * p + 2 - a - z := by omega
  obtain rfl : r = 4 * p + 2 - y - b := by omega
  linarith

theorem pair_long {p a b y z q r : ℤ} (hp : 5 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) (hq : 1 ≤ q)
    (hr : 1 ≤ r) (h1 : a + z = 4 * p + 2 - q) (h2 : y + b = 4 * p + 2 - r) (hy : 2 * q + r ≤ y)
    (hz : q + 2 * r ≤ z) (hy4 : 4 * p ≤ y) :
    0 ≤ giftSix p a y + giftSix p b z + 6 * ((p + 7) * y - (3 * p + 5) * q - (10 * p + 6))
      + 6 * ((p + 7) * z - (3 * p + 5) * r - (10 * p + 6)) := by
  have hsq : 0 ≤ (p - 5) * (p - 5) := mul_self_nonneg _
  obtain rfl : y = 4 * p := by omega
  obtain rfl : b = 1 := by omega
  obtain rfl : r = 1 := by omega
  obtain rfl : q = 4 * p + 2 - a - z := by omega
  have t1 := tw hp ha
  have t3 := tw hp hq
  have t5 := tw hp hy
  have t6 := tw hp hz
  rw [giftSix_high (by omega) le_rfl, show 4 * p + 2 - 4 * p = 2 by ring, giftLow_two]
  rcases (by omega : z = 4 * p ∨ z ≤ 4 * p - 1) with rfl | hz4
  · obtain rfl : a = 1 := by omega
    rw [giftSix_high (by omega) le_rfl, show 4 * p + 2 - 4 * p = 2 by ring, giftLow_two]
    have e : giftTwo p 1 = -(18 * p + 30) := by simp [giftTwo]
    rw [e]
    linarith
  · obtain ⟨v, hv, hv2⟩ := end_cases (a := 1) (y := z) hp le_rfl (by omega) (by omega) hz4
    rw [hv]
    clear hv
    have hv3 : (z ≤ 2 * p + 1 ∧ 6 * p - 30 ≤ v) ∨ (2 * p + 2 ≤ z ∧ -6 * p - 18 ≤ v) := by omega
    clear hv2
    rcases giftTwo_cases hp ha with ⟨y1, y2, w⟩ | ⟨y1, y2, w⟩ | ⟨y1, y2, y3, y4, w⟩ | ⟨y1, y2, w⟩ | ⟨y1, y2, w⟩ | ⟨y1, y2, w⟩ | ⟨y1, y2, w⟩ <;>
    rcases hv3 with ⟨z1, z2⟩ | ⟨z1, z2⟩ <;>
    rw [w] <;> clear w <;> linarith [tw hp z1]

theorem pair_run {p a b y z q r : ℤ} (hp : 5 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) (hq : 1 ≤ q)
    (hr : 1 ≤ r) (h1 : a + z = 4 * p + 2 - q) (h2 : y + b = 4 * p + 2 - r) (hy : 2 * q + r ≤ y)
    (hz : q + 2 * r ≤ z) :
    0 ≤ giftSix p a y + giftSix p b z + 6 * ((p + 7) * y - (3 * p + 5) * q - (10 * p + 6))
      + 6 * ((p + 7) * z - (3 * p + 5) * r - (10 * p + 6)) := by
  rcases (by omega : 4 * p ≤ y ∨ 4 * p ≤ z ∨ (y ≤ 4 * p - 1 ∧ z ≤ 4 * p - 1)) with h | h | h
  · exact pair_long hp ha hb hq hr h1 h2 hy hz h
  · linarith [pair_long hp hb ha hr hq (by omega : b + y = 4 * p + 2 - r) (by omega) (by omega)
      (by omega) h]
  · exact pair_plain hp ha hb hq hr h1 h2 hy hz h.1 h.2

theorem trio_run {p a b x y z q r s : ℤ} (hp : 5 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) (hq : 1 ≤ q)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (h1 : a + y = 4 * p + 2 - q) (h2 : x + z = 4 * p + 2 - r)
    (h3 : y + b = 4 * p + 2 - s) (hx : 2 * q + r ≤ x) (hy : q + 2 * r + s ≤ y)
    (hz : r + 2 * s ≤ z) :
    0 ≤ giftSix p a x + giftSix p b z + 6 * ((p + 7) * x - (3 * p + 5) * q - (10 * p + 6))
      + 6 * ((p + 7) * y - (3 * p + 5) * r - (10 * p + 6))
      + 6 * ((p + 7) * z - (3 * p + 5) * s - (10 * p + 6)) := by
  have hsq : 0 ≤ (p - 5) * (p - 5) := mul_self_nonneg _
  obtain ⟨u, hu, hu2⟩ := end_cases (a := a) (y := x) hp ha (by omega) (by omega) (by omega)
  obtain ⟨v, hv, hv2⟩ := end_cases (a := b) (y := z) hp hb (by omega) (by omega) (by omega)
  rw [hu, hv]
  clear hu hv
  have o1 : 2 ≤ (x - 2 * q - r) + (z - r - 2 * s) + r := by omega
  obtain rfl : q = 4 * p + 2 - a - y := by omega
  obtain rfl : r = 4 * p + 2 - x - z := by omega
  obtain rfl : s = 4 * p + 2 - y - b := by omega
  have t0 := tw hp o1
  have t1 := tw hp ha
  have t2 := tw hp hb
  have t3 := tw hp hq
  have t4 := tw hp hr
  have t5 := tw hp hs
  have t6 := tw hp hx
  have t7 := tw hp hy
  have t8 := tw hp hz
  rcases hu2 with ⟨x1, x2⟩ | ⟨x1, x3, x2⟩ | ⟨x1, x3, x2⟩ | ⟨x1, x3, x2⟩ <;>
  rcases hv2 with ⟨z1, z2⟩ | ⟨z1, z3, z2⟩ | ⟨z1, z3, z2⟩ | ⟨z1, z3, z2⟩ <;>
  first
    | (exfalso; omega)
    | linarith

theorem long_start {p a x y z q r s t : ℤ} (hp : 5 ≤ p) (ha : 1 ≤ a) (hq : 1 ≤ q)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t) (h1 : a + y = 4 * p + 2 - q)
    (h2 : x + z = 4 * p + 2 - r) (hx : 2 * q + r ≤ x) (hy : q + 2 * r + s ≤ y)
    (hz : r + 2 * s + t ≤ z) :
    8 * (r - s) + 16 * (y - z) - (6 * p + 10) * (r - s) ≤
      giftSix p a x + 6 * ((p + 7) * x - (3 * p + 5) * q - (10 * p + 6))
      + 6 * ((p + 7) * y - (3 * p + 5) * r - (10 * p + 6)) := by
  have hsq : 0 ≤ (p - 5) * (p - 5) := mul_self_nonneg _
  obtain ⟨u, hu, hu2⟩ := end_cases (a := a) (y := x) hp ha (by omega) (by omega) (by omega)
  rw [hu]
  clear hu
  have o1 : 3 ≤ a + (y - q - 2 * r - s) := by omega
  obtain rfl : q = 4 * p + 2 - a - y := by omega
  obtain rfl : r = 4 * p + 2 - x - z := by omega
  have t0 := tw hp o1
  have t1 := tw hp ha
  have t3 := tw hp hq
  have t4 := tw hp hr
  have t5 := tw hp hs
  have t6 := tw hp hx
  have t7 := tw hp hy
  have t8 := tw hp hz
  have t9 := tw hp ht
  rcases hu2 with ⟨x1, x2⟩ | ⟨x1, x3, x2⟩ | ⟨x1, x3, x2⟩ | ⟨x1, x3, x2⟩
  · linarith
  · subst x3; linarith
  · subst x3; linarith
  · linarith

theorem long_step {p x y z q r s c : ℤ} (hp : 5 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (h2 : x + z = 4 * p + 2 - r) (hy : q + 2 * r + s ≤ y)
    (h : 8 * (q - r) + 16 * (x - y) - (6 * p + 10) * (q - r) ≤ c) :
    8 * (r - s) + 16 * (y - z) - (6 * p + 10) * (r - s) ≤
      c + 6 * ((p + 7) * y - (3 * p + 5) * r - (10 * p + 6)) := by
  have t1 := tw hp hr
  have t2 := tw hp hy
  obtain rfl : z = 4 * p + 2 - r - x := by omega
  linarith

theorem long_finish {p b x y z q r s t c : ℤ} (hp : 5 ≤ p) (hb : 1 ≤ b) (hq : 1 ≤ q)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t) (h1 : b + y = 4 * p + 2 - q)
    (h2 : x + z = 4 * p + 2 - r) (hx : 2 * q + r ≤ x) (hy : q + 2 * r + s ≤ y)
    (hz : r + 2 * s + t ≤ z)
    (h : 8 * (s - r) + 16 * (z - y) - (6 * p + 10) * (s - r) ≤ c) :
    0 ≤ c + 6 * ((p + 7) * y - (3 * p + 5) * r - (10 * p + 6))
      + 6 * ((p + 7) * x - (3 * p + 5) * q - (10 * p + 6)) + giftSix p b x := by
  have := long_start hp hb hq hr hs ht h1 h2 hx hy hz
  linarith

def tollSix (p x q : ℤ) : ℤ := 6 * ((p + 7) * x - (3 * p + 5) * q - (10 * p + 6))

theorem outSix_small {p b c : ℤ} (hb : b ≤ 4 * p) : outSix p b c = giftSix p b c := by
  unfold outSix
  rw [if_pos hb]

theorem charge_sweep {p : ℤ} (hp : 5 ≤ p) (X Q S : ℕ → ℤ) (hX : ∀ i, 1 ≤ X i)
    (hQ : ∀ i, X i + X (i + 2) = 4 * p + 2 - Q (i + 1))
    (h0 : 4 * p + 1 ≤ X 0) (h1 : 4 * p + 1 ≤ X 1) (hS0 : S 0 = 0)
    (hS : ∀ i, S (i + 1) = S i + tollSix p (X (i + 1)) (Q (i + 1)))
    (hA : ∀ i, X (i + 1) + 1 ≤ 2 * Q (i + 1) → 4 * p + 2 ≤ 2 * (X (i + 1) - Q (i + 1)))
    (hB : ∀ i, 1 ≤ Q (i + 1) → 1 ≤ Q (i + 2) →
      2 * Q (i + 1) + Q (i + 2) ≤ X (i + 1) ∧ Q (i + 1) + 2 * Q (i + 2) ≤ X (i + 2))
    (hC : ∀ i, 1 ≤ Q (i + 1) → 1 ≤ Q (i + 2) → 1 ≤ Q (i + 3) →
      Q (i + 1) + 2 * Q (i + 2) + Q (i + 3) ≤ X (i + 2)) :
    ∀ m : ℕ, (Q (m + 1) ≤ 0 → 0 ≤ S m + outSix p (X (m + 1)) (X m)) ∧
      (1 ≤ Q m → 1 ≤ Q (m + 1) → 1 ≤ Q (m + 2) → 1 ≤ Q (m + 3) → 1 ≤ m →
        8 * (Q (m + 1) - Q (m + 2)) + 16 * (X (m + 1) - X (m + 2))
          - (6 * p + 10) * (Q (m + 1) - Q (m + 2)) ≤ S (m + 1)) := by
  have hQ1 : Q 1 ≤ 0 := by
    have := hQ 0
    have := hX 2
    simp only [Nat.zero_add] at *
    omega
  have pass : ∀ j, Q (j + 1) ≤ 0 → 0 ≤ S j + outSix p (X (j + 1)) (X j) →
      outSix p (X (j + 1)) (X (j + 2)) ≤ S (j + 1) := by
    intro j hj h
    have e := outSix_total hp (hX (j + 1)) (hX j) (hX (j + 2)) (by have := hQ j; omega)
    rw [hS j, tollSix, show Q (j + 1) = 4 * p + 2 - X j - X (j + 2) by have := hQ j; omega]
    linarith
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    constructor
    · intro hm
      rcases m with _ | k
      · rw [hS0]
        unfold outSix
        rw [if_neg (by simp only [Nat.zero_add]; omega), if_neg (by omega)]
        simp
      change Q (k + 2) ≤ 0 at hm
      change 0 ≤ S (k + 1) + outSix p (X (k + 2)) (X (k + 1))
      rcases (by omega : Q (k + 1) ≤ 0 ∨ 1 ≤ Q (k + 1)) with hk | hk
      · have e1 := pass k hk ((ih k (by omega)).1 hk)
        have e2 := outSix_swap hp (hX (k + 1)) (hX (k + 2))
        linarith
      rcases k with _ | j
      · simp only [Nat.zero_add] at hk
        omega
      change Q (j + 3) ≤ 0 at hm
      change 1 ≤ Q (j + 2) at hk
      change 0 ≤ S (j + 2) + outSix p (X (j + 3)) (X (j + 2))
      have a1 : X (j + 1) + X (j + 3) = 4 * p + 2 - Q (j + 2) := hQ (j + 1)
      have s1 : S (j + 2) = S (j + 1) + tollSix p (X (j + 2)) (Q (j + 2)) := hS (j + 1)
      have n1 := hX (j + 1)
      have n2 := hX (j + 2)
      have n3 := hX (j + 3)
      rw [outSix_small (by omega), s1, tollSix]
      rcases (by omega : Q (j + 1) ≤ 0 ∨ 1 ≤ Q (j + 1)) with hj | hj
      · have e1 := pass j hj ((ih j (by omega)).1 hj)
        rw [outSix_small (by omega)] at e1
        rcases (by omega : 2 * Q (j + 2) ≤ X (j + 2) ∨ X (j + 2) + 1 ≤ 2 * Q (j + 2)) with ht | ht
        · have e2 := single_run hp n1 n3 hk ht a1
          linarith
        · have e2 := triple_run hp n1 n3 ht (hA (j + 1) ht) a1
          linarith
      rcases j with _ | i
      · simp only [Nat.zero_add] at hj
        omega
      change 1 ≤ Q (i + 3) at hk
      change 1 ≤ Q (i + 2) at hj
      change X (i + 2) + X (i + 4) = 4 * p + 2 - Q (i + 3) at a1
      change 1 ≤ X (i + 2) at n1
      change 1 ≤ X (i + 3) at n2
      change 1 ≤ X (i + 4) at n3
      change 0 ≤ S (i + 2) + 6 * ((p + 7) * X (i + 3) - (3 * p + 5) * Q (i + 3) - (10 * p + 6))
        + giftSix p (X (i + 4)) (X (i + 3))
      have a2 : X (i + 1) + X (i + 3) = 4 * p + 2 - Q (i + 2) := hQ (i + 1)
      have s2 : S (i + 2) = S (i + 1) + tollSix p (X (i + 2)) (Q (i + 2)) := hS (i + 1)
      have n4 := hX (i + 1)
      have b1 : 2 * Q (i + 2) + Q (i + 3) ≤ X (i + 2) ∧ Q (i + 2) + 2 * Q (i + 3) ≤ X (i + 3) :=
        hB (i + 1) hj hk
      rw [s2, tollSix]
      rcases (by omega : Q (i + 1) ≤ 0 ∨ 1 ≤ Q (i + 1)) with hi | hi
      · have e1 := pass i hi ((ih i (by omega)).1 hi)
        rw [outSix_small (by omega)] at e1
        have e2 := pair_run hp n4 n3 hj hk a2 a1 b1.1 b1.2
        linarith
      rcases i with _ | h
      · simp only [Nat.zero_add] at hi
        omega
      change 1 ≤ Q (h + 4) at hk
      change 1 ≤ Q (h + 3) at hj
      change 1 ≤ Q (h + 2) at hi
      change X (h + 3) + X (h + 5) = 4 * p + 2 - Q (h + 4) at a1
      change X (h + 2) + X (h + 4) = 4 * p + 2 - Q (h + 3) at a2
      change 1 ≤ X (h + 5) at n3
      change 1 ≤ X (h + 4) at n2
      change 1 ≤ X (h + 3) at n1
      change 1 ≤ X (h + 2) at n4
      change 2 * Q (h + 3) + Q (h + 4) ≤ X (h + 3) ∧ Q (h + 3) + 2 * Q (h + 4) ≤ X (h + 4) at b1
      change 0 ≤ S (h + 2) + 6 * ((p + 7) * X (h + 3) - (3 * p + 5) * Q (h + 3) - (10 * p + 6))
        + 6 * ((p + 7) * X (h + 4) - (3 * p + 5) * Q (h + 4) - (10 * p + 6))
        + giftSix p (X (h + 5)) (X (h + 4))
      have a3 : X (h + 1) + X (h + 3) = 4 * p + 2 - Q (h + 2) := hQ (h + 1)
      have s3 : S (h + 2) = S (h + 1) + tollSix p (X (h + 2)) (Q (h + 2)) := hS (h + 1)
      have n5 := hX (h + 1)
      have b2 : 2 * Q (h + 2) + Q (h + 3) ≤ X (h + 2) ∧ Q (h + 2) + 2 * Q (h + 3) ≤ X (h + 3) :=
        hB (h + 1) hi hj
      have c1 : Q (h + 2) + 2 * Q (h + 3) + Q (h + 4) ≤ X (h + 3) := hC (h + 1) hi hj hk
      rcases (by omega : Q (h + 1) ≤ 0 ∨ 1 ≤ Q (h + 1)) with hh | hh
      · have e1 := pass h hh ((ih h (by omega)).1 hh)
        rw [outSix_small (by omega)] at e1
        rw [s3, tollSix]
        have e2 := trio_run hp n5 n3 hi hj hk a3 a2 a1 b2.1 c1 b1.2
        linarith
      rcases h with _ | g
      · simp only [Nat.zero_add] at hh
        omega
      have c2 : Q (g + 2) + 2 * Q (g + 3) + Q (g + 4) ≤ X (g + 3) := hC (g + 1) hh hi hj
      have e1 : 8 * (Q (g + 3) - Q (g + 4)) + 16 * (X (g + 3) - X (g + 4))
          - (6 * p + 10) * (Q (g + 3) - Q (g + 4)) ≤ S (g + 3) :=
        (ih (g + 2) (by omega)).2 hh hi hj hk (by omega)
      change X (g + 4) + X (g + 6) = 4 * p + 2 - Q (g + 5) at a1
      change X (g + 3) + X (g + 5) = 4 * p + 2 - Q (g + 4) at a2
      change 2 * Q (g + 4) + Q (g + 5) ≤ X (g + 4) ∧ Q (g + 4) + 2 * Q (g + 5) ≤ X (g + 5) at b1
      change Q (g + 3) + 2 * Q (g + 4) + Q (g + 5) ≤ X (g + 4) at c1
      exact long_finish hp n3 hk hj hi hh ((add_comm _ _).trans a1) ((add_comm _ _).trans a2)
        (by linarith [b1.2]) (by linarith) (by linarith) e1
    · intro q0 q1 q2 q3 hm1
      rcases m with _ | j
      · omega
      rcases j with _ | i
      · simp only [Nat.zero_add] at q0
        omega
      change 1 ≤ Q (i + 2) at q0
      change 1 ≤ Q (i + 3) at q1
      change 1 ≤ Q (i + 4) at q2
      change 1 ≤ Q (i + 5) at q3
      change 8 * (Q (i + 3) - Q (i + 4)) + 16 * (X (i + 3) - X (i + 4))
          - (6 * p + 10) * (Q (i + 3) - Q (i + 4)) ≤ S (i + 3)
      have a1 : X (i + 2) + X (i + 4) = 4 * p + 2 - Q (i + 3) := hQ (i + 2)
      have a3 : X (i + 1) + X (i + 3) = 4 * p + 2 - Q (i + 2) := hQ (i + 1)
      have c1 : Q (i + 2) + 2 * Q (i + 3) + Q (i + 4) ≤ X (i + 3) := hC (i + 1) q0 q1 q2
      have c2 : Q (i + 3) + 2 * Q (i + 4) + Q (i + 5) ≤ X (i + 4) := hC (i + 2) q1 q2 q3
      have b1 : 2 * Q (i + 2) + Q (i + 3) ≤ X (i + 2) ∧ Q (i + 2) + 2 * Q (i + 3) ≤ X (i + 3) :=
        hB (i + 1) q0 q1
      have s1 : S (i + 3) = S (i + 2) + tollSix p (X (i + 3)) (Q (i + 3)) := hS (i + 2)
      have s2 : S (i + 2) = S (i + 1) + tollSix p (X (i + 2)) (Q (i + 2)) := hS (i + 1)
      have n1 := hX (i + 1)
      have n2 := hX (i + 3)
      rw [s1, tollSix]
      rcases (by omega : Q (i + 1) ≤ 0 ∨ 1 ≤ Q (i + 1)) with hi | hi
      · have e1 := pass i hi ((ih i (by omega)).1 hi)
        rw [outSix_small (by omega)] at e1
        rw [s2, tollSix]
        have e2 := long_start hp n1 q0 q1 q2 q3 a3 a1 b1.1 c1 c2
        linarith
      · rcases i with _ | h
        · simp only [Nat.zero_add] at hi
          omega
        exact long_step hp q0 q1 q2 a1 c1 ((ih (h + 2) (by omega)).2 hi q0 q1 q2 (by omega))

section

open Finset

section Cover

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem no_four (hfree : G.CliqueFree 4) {a b c d : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (had : G.Adj a d) (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d) : False := by
  have h1 : G.IsNClique 1 {d} := SimpleGraph.isNClique_one.2 ⟨d, rfl⟩
  have h2 := h1.insert (a := c) (by simpa using hcd)
  have h3 := h2.insert (a := b) (by simp [hbc, hbd])
  have h4 := h3.insert (a := a) (by simp [hab, hac, had])
  exact hfree _ h4

def missed (W : Finset V) (b : V) : Finset V := W.filter fun z => ¬G.Adj b z

theorem missed_mono {W W' : Finset V} (h : W ⊆ W') (b : V) :
    (missed G W b).card ≤ (missed G W' b).card :=
  card_le_card (filter_subset_filter _ h)

theorem cover_core (hfree : G.CliqueFree 4) {W B : Finset V} (hBW : B ⊆ W) {e : ℕ}
    (hB : ∀ b ∈ B, (missed G W b).card ≤ e) (hlt : e < B.card) :
    W.card ≤ 3 * e ∨ ∃ b₁ ∈ B, ∃ b₂ ∈ B, G.Adj b₁ b₂ ∧ ∀ z ∈ B, G.Adj b₁ z → G.Adj b₂ z → False := by
  obtain ⟨b₁, h1⟩ : B.Nonempty := card_pos.1 (by omega)
  have m1 : (missed G B b₁).card < B.card :=
    lt_of_le_of_lt ((missed_mono G hBW b₁).trans (hB b₁ h1)) hlt
  obtain ⟨b₂, h2, h12⟩ : ∃ b₂ ∈ B, G.Adj b₁ b₂ := by
    by_contra hno
    push Not at hno
    have : missed G B b₁ = B := filter_true_of_mem hno
    rw [this] at m1
    exact lt_irrefl _ m1
  by_cases h3 : ∃ b₃ ∈ B, G.Adj b₁ b₃ ∧ G.Adj b₂ b₃
  · left
    obtain ⟨b₃, h3, h13, h23⟩ := h3
    have hsub : W ⊆ missed G W b₁ ∪ (missed G W b₂ ∪ missed G W b₃) := by
      intro z hz
      simp only [mem_union, missed, mem_filter, hz, true_and]
      by_contra hno
      push Not at hno
      exact no_four G hfree h12 h13 hno.1 h23 hno.2.1 hno.2.2
    have c1 := card_le_card hsub
    have c2 := card_union_le (missed G W b₁) (missed G W b₂ ∪ missed G W b₃)
    have c3 := card_union_le (missed G W b₂) (missed G W b₃)
    have d1 := hB b₁ h1
    have d2 := hB b₂ h2
    have d3 := hB b₃ h3
    omega
  · right
    exact ⟨b₁, h1, b₂, h2, h12, fun z hz h13 h23 => h3 ⟨z, hz, h13, h23⟩⟩

def shared (A : Finset V) (b₁ b₂ : V) : Finset V := A.filter fun z => G.Adj b₁ z ∧ G.Adj b₂ z

theorem shared_card_le (hfree : G.CliqueFree 4) {A : Finset V} {e : ℕ}
    (hA : ∀ a ∈ A, (missed G A a).card ≤ e) {b₁ b₂ : V} (h : G.Adj b₁ b₂) :
    (shared G A b₁ b₂).card ≤ e := by
  rcases (shared G A b₁ b₂).eq_empty_or_nonempty with h0 | ⟨z, hz⟩
  · simp [h0]
  · obtain ⟨hzA, hz1, hz2⟩ := mem_filter.1 hz
    refine (card_le_card ?_).trans (hA z hzA)
    intro w hw
    obtain ⟨hwA, hw1, hw2⟩ := mem_filter.1 hw
    exact mem_filter.2 ⟨hwA, fun hzw => no_four G hfree h hz1 hw1 hz2 hw2 hzw⟩

theorem split_card (W : Finset V) (b₁ b₂ : V) :
    W.card ≤ (missed G W b₁).card + (missed G W b₂).card + (shared G W b₁ b₂).card := by
  have hsub : W ⊆ missed G W b₁ ∪ missed G W b₂ ∪ shared G W b₁ b₂ := by
    intro z hz
    simp only [mem_union, missed, shared, mem_filter, hz, true_and]
    tauto
  have c1 := card_le_card hsub
  have c2 := card_union_le (missed G W b₁ ∪ missed G W b₂) (shared G W b₁ b₂)
  have c3 := card_union_le (missed G W b₁) (missed G W b₂)
  omega

theorem cover_triple (hfree : G.CliqueFree 4) {W B : Finset V} (hBW : B ⊆ W) {e : ℕ}
    (hB : ∀ b ∈ B, (missed G W b).card ≤ e) (hlt : 2 * e < B.card) : W.card ≤ 3 * e := by
  rcases cover_core G hfree hBW hB (by omega) with h | ⟨b₁, h1, b₂, h2, h12, hno⟩
  · exact h
  · exfalso
    have c := split_card G B b₁ b₂
    have h0 : shared G B b₁ b₂ = ∅ := by
      apply filter_eq_empty_iff.2
      intro z hz hh
      exact hno z hz hh.1 hh.2
    rw [h0, card_empty] at c
    have d1 := (missed_mono G hBW b₁).trans (hB b₁ h1)
    have d2 := (missed_mono G hBW b₂).trans (hB b₂ h2)
    omega

theorem cover_pair (hfree : G.CliqueFree 4) {A B : Finset V} (hd : Disjoint A B) {e f : ℕ}
    (hB : ∀ b ∈ B, (missed G (A ∪ B) b).card ≤ e) (hA : ∀ a ∈ A, (missed G A a).card ≤ f)
    (hlt : e < B.card) (hef : e ≤ f) : A.card + B.card ≤ f + 2 * e := by
  have hc := card_union_of_disjoint hd
  rcases cover_core G hfree subset_union_right hB hlt with h | ⟨b₁, h1, b₂, h2, h12, hno⟩
  · omega
  · have c := split_card G (A ∪ B) b₁ b₂
    have hs : shared G (A ∪ B) b₁ b₂ ⊆ shared G A b₁ b₂ := by
      intro z hz
      obtain ⟨hz, hz1, hz2⟩ := mem_filter.1 hz
      rcases mem_union.1 hz with hz | hz
      · exact mem_filter.2 ⟨hz, hz1, hz2⟩
      · exact (hno z hz hz1 hz2).elim
    have c1 := (card_le_card hs).trans (shared_card_le G hfree hA h12)
    have d1 := hB b₁ h1
    have d2 := hB b₂ h2
    omega

theorem cover_trio (hfree : G.CliqueFree 4) {A B C : Finset V} (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) {e f g : ℕ}
    (hB : ∀ b ∈ B, (missed G (A ∪ B ∪ C) b).card ≤ e) (hA : ∀ a ∈ A, (missed G A a).card ≤ f)
    (hC : ∀ a ∈ C, (missed G C a).card ≤ g)
    (hlt : e < B.card) (hef : e ≤ f + g) : A.card + B.card + C.card ≤ f + 2 * e + g := by
  have hc : (A ∪ B ∪ C).card = A.card + B.card + C.card := by
    rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hAC, hBC⟩), card_union_of_disjoint hAB]
  rcases cover_core G hfree (subset_union_right.trans subset_union_left) hB hlt with
    h | ⟨b₁, h1, b₂, h2, h12, hno⟩
  · omega
  · have c := split_card G (A ∪ B ∪ C) b₁ b₂
    have hs : shared G (A ∪ B ∪ C) b₁ b₂ ⊆ shared G A b₁ b₂ ∪ shared G C b₁ b₂ := by
      intro z hz
      obtain ⟨hz, hz1, hz2⟩ := mem_filter.1 hz
      rcases mem_union.1 hz with hz | hz
      · rcases mem_union.1 hz with hz | hz
        · exact mem_union_left _ (mem_filter.2 ⟨hz, hz1, hz2⟩)
        · exact (hno z hz hz1 hz2).elim
      · exact mem_union_right _ (mem_filter.2 ⟨hz, hz1, hz2⟩)
    have c1 := card_le_card hs
    have c2 := card_union_le (shared G A b₁ b₂) (shared G C b₁ b₂)
    have c3 := shared_card_le G hfree hA h12
    have c4 := shared_card_le G hfree hC h12
    have d1 := hB b₁ h1
    have d2 := hB b₂ h2
    omega

end Cover

section Layers

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def shell (v : V) (i : ℕ) : Finset V := univ.filter fun w => G.dist v w = i

theorem mem_shell {v w : V} {i : ℕ} : w ∈ shell G v i ↔ G.dist v w = i := by
  simp [shell]

theorem shell_disjoint (v : V) {i j : ℕ} (h : i ≠ j) : Disjoint (shell G v i) (shell G v j) := by
  rw [disjoint_left]
  intro w h1 h2
  rw [mem_shell] at h1 h2
  exact h (h1.symm.trans h2)

theorem shell_window (hconn : G.Connected) {d : ℕ} (hdeg : ∀ v, d ≤ G.degree v) (v : V) (i : ℕ)
    {w : V} (hw : w ∈ shell G v (i + 1)) :
    (missed G (shell G v i ∪ shell G v (i + 1) ∪ shell G v (i + 2)) w).card + d
      ≤ (shell G v i).card + (shell G v (i + 1)).card + (shell G v (i + 2)).card := by
  have hc : (shell G v i ∪ shell G v (i + 1) ∪ shell G v (i + 2)).card
      = (shell G v i).card + (shell G v (i + 1)).card + (shell G v (i + 2)).card := by
    rw [card_union_of_disjoint, card_union_of_disjoint (shell_disjoint G v (by omega))]
    exact disjoint_union_left.2 ⟨shell_disjoint G v (by omega), shell_disjoint G v (by omega)⟩
  rw [← hc, ← card_filter_add_card_filter_not (s := shell G v i ∪ shell G v (i + 1) ∪ shell G v (i + 2))
    (fun z => G.Adj w z), add_comm]
  refine Nat.add_le_add ((hdeg w).trans ?_) le_rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply card_le_card
  intro z hz
  rw [SimpleGraph.mem_neighborFinset] at hz
  refine mem_filter.2 ⟨?_, hz⟩
  rw [mem_shell] at hw
  have t1 := hconn.dist_triangle (u := v) (v := w) (w := z)
  have t2 := hconn.dist_triangle (u := v) (v := z) (w := w)
  rw [SimpleGraph.dist_eq_one_iff_adj.2 hz] at t1
  rw [SimpleGraph.dist_eq_one_iff_adj.2 hz.symm] at t2
  simp only [mem_union, mem_shell]
  omega

theorem shell_nonempty (hconn : G.Connected) {v u : V} {i : ℕ} (hi : i ≤ G.dist v u) :
    (shell G v i).Nonempty := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v u
  refine ⟨p.getVert i, (mem_shell G).2 ?_⟩
  have h1 := SimpleGraph.dist_le (p.take i)
  have h2 := SimpleGraph.dist_le (p.drop i)
  have h3 := hconn.dist_triangle (u := v) (v := p.getVert i) (w := u)
  rw [SimpleGraph.Walk.take_length] at h1
  rw [SimpleGraph.Walk.drop_length] at h2
  omega

theorem shell_three (hconn : G.Connected) (hfree : G.CliqueFree 4) {d : ℕ}
    (hdeg : ∀ v, d ≤ G.degree v) (v : V) (i : ℕ) {q : ℤ}
    (hq : ((shell G v i).card : ℤ) + (shell G v (i + 2)).card = d - q)
    (h1 : (shell G v (i + 1)).Nonempty) (h : ((shell G v (i + 1)).card : ℤ) + 1 ≤ 2 * q) :
    (d : ℤ) ≤ 2 * ((shell G v (i + 1)).card - q) := by
  obtain ⟨w, hw⟩ := h1
  have h0 := shell_window G hconn hdeg v i hw
  have hc : (shell G v i ∪ shell G v (i + 1) ∪ shell G v (i + 2)).card
      = (shell G v i).card + (shell G v (i + 1)).card + (shell G v (i + 2)).card := by
    rw [card_union_of_disjoint, card_union_of_disjoint (shell_disjoint G v (by omega))]
    exact disjoint_union_left.2 ⟨shell_disjoint G v (by omega), shell_disjoint G v (by omega)⟩
  have := cover_triple G hfree (W := shell G v i ∪ shell G v (i + 1) ∪ shell G v (i + 2))
    (B := shell G v (i + 1)) (e := (shell G v i).card + (shell G v (i + 1)).card
      + (shell G v (i + 2)).card - d) (subset_union_right.trans subset_union_left)
    (fun b hb => by have := shell_window G hconn hdeg v i hb; omega) (by omega)
  omega

theorem shell_two (hconn : G.Connected) (hfree : G.CliqueFree 4) {d : ℕ}
    (hdeg : ∀ v, d ≤ G.degree v) (v : V) (i : ℕ) {q r : ℤ}
    (hq : ((shell G v i).card : ℤ) + (shell G v (i + 2)).card = d - q)
    (hr : ((shell G v (i + 1)).card : ℤ) + (shell G v (i + 3)).card = d - r)
    (h1 : (shell G v (i + 1)).Nonempty) (h2 : (shell G v (i + 2)).Nonempty) (hq1 : 1 ≤ q)
    (hr1 : 1 ≤ r) :
    2 * q + r ≤ (shell G v (i + 1)).card ∧ q + 2 * r ≤ (shell G v (i + 2)).card := by
  obtain ⟨w, hw⟩ := h1
  obtain ⟨u, hu⟩ := h2
  have w0 := shell_window G hconn hdeg v i hw
  have u0 : (missed G (shell G v (i + 1) ∪ shell G v (i + 2) ∪ shell G v (i + 3)) u).card + d
      ≤ (shell G v (i + 1)).card + (shell G v (i + 2)).card + (shell G v (i + 3)).card :=
    shell_window G hconn hdeg v (i + 1) hu
  have m1 : ∀ b ∈ shell G v (i + 1), (missed G (shell G v (i + 2) ∪ shell G v (i + 1)) b).card
      ≤ (shell G v i).card + (shell G v (i + 1)).card + (shell G v (i + 2)).card - d := by
    intro b hb
    have h3 := shell_window G hconn hdeg v i hb
    have h4 := missed_mono G (W := shell G v (i + 2) ∪ shell G v (i + 1))
      (W' := shell G v i ∪ shell G v (i + 1) ∪ shell G v (i + 2))
      (union_subset subset_union_right (subset_union_right.trans subset_union_left)) b
    omega
  have m2 : ∀ b ∈ shell G v (i + 2), (missed G (shell G v (i + 1) ∪ shell G v (i + 2)) b).card
      ≤ (shell G v (i + 1)).card + (shell G v (i + 2)).card + (shell G v (i + 3)).card - d := by
    intro b hb
    have h3 : (missed G (shell G v (i + 1) ∪ shell G v (i + 2) ∪ shell G v (i + 3)) b).card + d
      ≤ (shell G v (i + 1)).card + (shell G v (i + 2)).card + (shell G v (i + 3)).card :=
      shell_window G hconn hdeg v (i + 1) hb
    have h4 := missed_mono G (W := shell G v (i + 1) ∪ shell G v (i + 2))
      (W' := shell G v (i + 1) ∪ shell G v (i + 2) ∪ shell G v (i + 3)) subset_union_left b
    omega
  have dj : Disjoint (shell G v (i + 1)) (shell G v (i + 2)) := shell_disjoint G v (by omega)
  rcases le_total ((shell G v i).card + (shell G v (i + 1)).card + (shell G v (i + 2)).card - d)
    ((shell G v (i + 1)).card + (shell G v (i + 2)).card + (shell G v (i + 3)).card - d) with h | h
  · have := cover_pair G hfree dj.symm m1
      (fun a ha => (missed_mono G subset_union_right a).trans (m2 a ha)) (by omega) h
    omega
  · have := cover_pair G hfree dj m2
      (fun a ha => (missed_mono G subset_union_right a).trans (m1 a ha)) (by omega) h
    omega

theorem shell_run (hconn : G.Connected) (hfree : G.CliqueFree 4) {d : ℕ}
    (hdeg : ∀ v, d ≤ G.degree v) (v : V) (i : ℕ) {q r s : ℤ}
    (hq : ((shell G v i).card : ℤ) + (shell G v (i + 2)).card = d - q)
    (hr : ((shell G v (i + 1)).card : ℤ) + (shell G v (i + 3)).card = d - r)
    (hs : ((shell G v (i + 2)).card : ℤ) + (shell G v (i + 4)).card = d - s)
    (h1 : (shell G v (i + 1)).Nonempty) (h2 : (shell G v (i + 2)).Nonempty)
    (h3 : (shell G v (i + 3)).Nonempty) (hq1 : 1 ≤ q) (hr1 : 1 ≤ r) (hs1 : 1 ≤ s) :
    q + 2 * r + s ≤ (shell G v (i + 2)).card := by
  have p1 := shell_two G hconn hfree hdeg v i hq hr h1 h2 hq1 hr1
  have p2 : 2 * r + s ≤ (shell G v (i + 2)).card ∧ r + 2 * s ≤ (shell G v (i + 3)).card :=
    shell_two G hconn hfree hdeg v (i + 1) hr hs h2 h3 hr1 hs1
  obtain ⟨w, hw⟩ := h1
  obtain ⟨u, hu⟩ := h2
  obtain ⟨t, ht⟩ := h3
  have w0 := shell_window G hconn hdeg v i hw
  have u0 : (missed G (shell G v (i + 1) ∪ shell G v (i + 2) ∪ shell G v (i + 3)) u).card + d
      ≤ (shell G v (i + 1)).card + (shell G v (i + 2)).card + (shell G v (i + 3)).card :=
    shell_window G hconn hdeg v (i + 1) hu
  have t0 : (missed G (shell G v (i + 2) ∪ shell G v (i + 3) ∪ shell G v (i + 4)) t).card + d
      ≤ (shell G v (i + 2)).card + (shell G v (i + 3)).card + (shell G v (i + 4)).card :=
    shell_window G hconn hdeg v (i + 2) ht
  rcases le_total ((shell G v (i + 1)).card + (shell G v (i + 2)).card + (shell G v (i + 3)).card - d)
    (((shell G v i).card + (shell G v (i + 1)).card + (shell G v (i + 2)).card - d)
      + ((shell G v (i + 2)).card + (shell G v (i + 3)).card + (shell G v (i + 4)).card - d)) with h | h
  · have := cover_trio G hfree (A := shell G v (i + 1)) (B := shell G v (i + 2))
      (C := shell G v (i + 3)) (shell_disjoint G v (by omega)) (shell_disjoint G v (by omega))
      (shell_disjoint G v (by omega))
      (e := (shell G v (i + 1)).card + (shell G v (i + 2)).card + (shell G v (i + 3)).card - d)
      (f := (shell G v i).card + (shell G v (i + 1)).card + (shell G v (i + 2)).card - d)
      (g := (shell G v (i + 2)).card + (shell G v (i + 3)).card + (shell G v (i + 4)).card - d)
      (fun b hb => by
        have h3 : (missed G (shell G v (i + 1) ∪ shell G v (i + 2) ∪ shell G v (i + 3)) b).card + d
          ≤ (shell G v (i + 1)).card + (shell G v (i + 2)).card + (shell G v (i + 3)).card :=
          shell_window G hconn hdeg v (i + 1) hb
        omega)
      (fun b hb => by
        have h3 := shell_window G hconn hdeg v i hb
        have h4 := missed_mono G (W := shell G v (i + 1))
          (W' := shell G v i ∪ shell G v (i + 1) ∪ shell G v (i + 2))
          (subset_union_right.trans subset_union_left) b
        omega)
      (fun b hb => by
        have h3 : (missed G (shell G v (i + 2) ∪ shell G v (i + 3) ∪ shell G v (i + 4)) b).card + d
          ≤ (shell G v (i + 2)).card + (shell G v (i + 3)).card + (shell G v (i + 4)).card :=
          shell_window G hconn hdeg v (i + 2) hb
        have h4 := missed_mono G (W := shell G v (i + 3))
          (W' := shell G v (i + 2) ∪ shell G v (i + 3) ∪ shell G v (i + 4))
          (subset_union_right.trans subset_union_left) b
        omega)
      (by omega) h
    omega
  · omega

end Layers

end

section

open Finset

noncomputable def padded {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V)
    (p : ℤ) (D i : ℕ) : ℤ :=
  if 2 ≤ i ∧ i ≤ D + 2 then ((shell G v (i - 2)).card : ℤ) else 8 * p + 4

def lack (p : ℤ) (X : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => 4 * p + 2 - X i - X (i + 2)

theorem lack_succ (p : ℤ) (X : ℕ → ℤ) (i : ℕ) : lack p X (i + 1) = 4 * p + 2 - X i - X (i + 2) :=
  rfl

theorem sum_middle (X : ℕ → ℤ) (D : ℕ) (c n : ℤ) (h0 : X 0 = c) (h1 : X 1 = c)
    (h2 : X (D + 3) = c) (h3 : X (D + 4) = c) (hn : ∑ i ∈ range (D + 1), X (i + 2) = n) :
    ∑ i ∈ range (D + 3), X i = n + 2 * c ∧ ∑ i ∈ range (D + 3), X (i + 1) = n + 2 * c ∧
      ∑ i ∈ range (D + 3), X (i + 2) = n + 2 * c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_range_succ', sum_range_succ', hn, h0, h1]
    ring
  · rw [sum_range_succ', sum_range_succ, hn, h1, h2]
    ring
  · rw [sum_range_succ, sum_range_succ, hn, h2, h3]
    ring

theorem diameter_count {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℕ) (hp : 5 ≤ p) (hconn : G.Connected) (hfree : G.CliqueFree 4)
    (hdeg : ∀ v, 4 * p + 2 ≤ G.degree v) :
    ((G.diam : ℤ) + 3) * (12 * p ^ 2 + 36 * p + 16) ≤
      (7 * p + 17) * (Fintype.card V + 16 * p + 8) := by
  classical
  haveI := hconn.nonempty
  obtain ⟨v, u, huv⟩ := G.exists_dist_eq_diam
  have hp' : (5 : ℤ) ≤ p := by exact_mod_cast hp
  have hne : ∀ i, i ≤ G.diam → (shell G v i).Nonempty := fun i hi =>
    shell_nonempty G hconn (u := u) (by omega)
  have hbig : ∀ w, G.dist v w ≤ G.diam := fun w =>
    SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.1 hconn)
  set X : ℕ → ℤ := padded G v p G.diam with hXdef
  set Q : ℕ → ℤ := lack p X with hQdef
  have inX : ∀ i, i ≤ G.diam → X (i + 2) = (shell G v i).card := by
    intro i hi
    rw [hXdef, padded, if_pos (by omega)]
    rfl
  have outX : ∀ i, i < 2 ∨ G.diam + 2 < i → X i = 8 * p + 4 := by
    intro i hi
    rw [hXdef, padded, if_neg (by omega)]
  have posX : ∀ i, 1 ≤ X i := by
    intro i
    rw [hXdef, padded]
    split_ifs with h
    · have := (hne (i - 2) (by omega)).card_pos
      omega
    · omega
  have low : ∀ i, 1 ≤ Q (i + 1) → ∃ k, i = k + 2 ∧ k + 2 ≤ G.diam := by
    intro i hi
    rw [hQdef, lack_succ] at hi
    have a1 := posX i
    have a2 := posX (i + 2)
    have b1 : 2 ≤ i := by
      by_contra hcon
      rw [outX i (by omega)] at hi
      omega
    have b2 : i ≤ G.diam := by
      by_contra hcon
      rw [outX (i + 2) (by omega)] at hi
      omega
    exact ⟨i - 2, by omega, by omega⟩
  have eqQ : ∀ k, k + 2 ≤ G.diam →
      ((shell G v k).card : ℤ) + (shell G v (k + 2)).card = ((4 * p + 2 : ℕ) : ℤ) - Q (k + 3) := by
    intro k hk
    have e : Q (k + 3) = 4 * p + 2 - X (k + 2) - X (k + 2 + 2) := rfl
    rw [e, inX k (by omega), inX (k + 2) (by omega)]
    push_cast
    ring
  have key := charge_sweep hp' X Q
    (fun n => ∑ i ∈ range n, tollSix p (X (i + 1)) (Q (i + 1))) posX
    (fun i => by rw [hQdef, lack_succ]; ring) (by rw [outX 0 (by omega)]; omega)
    (by rw [outX 1 (by omega)]; omega) (by simp) (fun i => sum_range_succ _ _)
    (by
      intro i hi
      have := posX (i + 1)
      obtain ⟨k, rfl, hk⟩ := low i (by omega)
      have e := inX (k + 1) (by omega)
      change X (k + 3) = _ at e
      change X (k + 3) + 1 ≤ 2 * Q (k + 3) at hi
      change (4 : ℤ) * p + 2 ≤ 2 * (X (k + 3) - Q (k + 3))
      rw [e] at hi ⊢
      have := shell_three G hconn hfree hdeg v k (eqQ k hk) (hne _ (by omega)) hi
      push_cast at this
      exact this)
    (by
      intro i h1 h2
      obtain ⟨k, rfl, hk⟩ := low i h1
      obtain ⟨k', hk1, hk'⟩ := low (k + 2 + 1) h2
      obtain rfl : k' = k + 1 := by omega
      have e1 := inX (k + 1) (by omega)
      have e2 := inX (k + 2) (by omega)
      change X (k + 3) = _ at e1
      change X (k + 4) = _ at e2
      change 1 ≤ Q (k + 3) at h1
      change 1 ≤ Q (k + 4) at h2
      change 2 * Q (k + 3) + Q (k + 4) ≤ X (k + 3) ∧ Q (k + 3) + 2 * Q (k + 4) ≤ X (k + 4)
      rw [e1, e2]
      exact shell_two G hconn hfree hdeg v k (eqQ k hk) (eqQ (k + 1) hk') (hne _ (by omega))
        (hne _ (by omega)) h1 h2)
    (by
      intro i h1 h2 h3
      obtain ⟨k, rfl, hk⟩ := low i h1
      obtain ⟨k', hk1, hk'⟩ := low (k + 2 + 1) h2
      obtain rfl : k' = k + 1 := by omega
      obtain ⟨k'', hk2, hk''⟩ := low (k + 2 + 2) h3
      obtain rfl : k'' = k + 2 := by omega
      have e2 := inX (k + 2) (by omega)
      change X (k + 4) = _ at e2
      change 1 ≤ Q (k + 3) at h1
      change 1 ≤ Q (k + 4) at h2
      change 1 ≤ Q (k + 5) at h3
      change Q (k + 3) + 2 * Q (k + 4) + Q (k + 5) ≤ X (k + 4)
      rw [e2]
      exact shell_run G hconn hfree hdeg v k (eqQ k hk) (eqQ (k + 1) hk') (eqQ (k + 2) hk'')
        (hne _ (by omega)) (hne _ (by omega)) (hne _ (by omega)) h1 h2 h3)
    (G.diam + 3)
  have last := key.1 (by
    rw [hQdef, lack_succ, outX (G.diam + 3) (by omega), outX (G.diam + 3 + 2) (by omega)]
    omega)
  have hout : outSix p (X (G.diam + 3 + 1)) (X (G.diam + 3)) = 0 := by
    rw [outX (G.diam + 3) (by omega), outX (G.diam + 3 + 1) (by omega)]
    unfold outSix
    rw [if_neg (by omega), if_neg (by omega)]
  rw [hout, add_zero] at last
  have hsum : ∑ i ∈ range (G.diam + 1), X (i + 2) = Fintype.card V := by
    have h1 : Fintype.card V = ∑ i ∈ range (G.diam + 1), (shell G v i).card := by
      rw [← card_univ]
      exact card_eq_sum_card_fiberwise fun w _ => by
        have := hbig w
        simp only [coe_range, Set.mem_Iio]
        omega
    rw [h1, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    exact inX i (by omega)
  obtain ⟨s0, s1, s2⟩ := sum_middle X G.diam (8 * p + 4) (Fintype.card V) (outX 0 (by omega))
    (outX 1 (by omega)) (outX _ (by omega)) (outX _ (by omega)) hsum
  have total : ∑ i ∈ range (G.diam + 3), tollSix p (X (i + 1)) (Q (i + 1)) =
      6 * ((p + 7) * (∑ i ∈ range (G.diam + 3), X (i + 1))
        + (3 * p + 5) * (∑ i ∈ range (G.diam + 3), X i)
        + (3 * p + 5) * (∑ i ∈ range (G.diam + 3), X (i + 2))
        - (G.diam + 3) * ((3 * p + 5) * (4 * p + 2) + (10 * p + 6))) := by
    have e : ∀ i ∈ range (G.diam + 3), tollSix p (X (i + 1)) (Q (i + 1)) =
        6 * (p + 7) * X (i + 1) + 6 * (3 * p + 5) * X i + 6 * (3 * p + 5) * X (i + 2)
          - 6 * ((3 * p + 5) * (4 * p + 2) + (10 * p + 6)) := by
      intro i _
      rw [hQdef, lack_succ, tollSix]
      ring
    rw [sum_congr rfl e, sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [total, s0, s1, s2] at last
  linarith

theorem diameter_upper_bound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℕ) (hp : 5 ≤ p) (hconn : G.Connected) (hfree : G.CliqueFree 4)
    (hdeg : ∀ v, 4 * p + 2 ≤ G.degree v) :
    (G.diam : ℚ) <
      (7 * p + 17) / (12 * p ^ 2 + 36 * p + 16) * Fintype.card V + 7 := by
  have h := diameter_count G p hp hconn hfree hdeg
  have h' : ((G.diam : ℚ) + 3) * (12 * p ^ 2 + 36 * p + 16) ≤
      (7 * p + 17) * (Fintype.card V + 16 * p + 8) := by exact_mod_cast h
  have hN : (0 : ℚ) < 12 * p ^ 2 + 36 * p + 16 := by positivity
  rw [div_mul_eq_mul_div, ← sub_lt_iff_lt_add, lt_div_iff₀ hN]
  have hp2 : (0 : ℚ) ≤ (p : ℚ) ^ 2 := by positivity
  have hp1 : (0 : ℚ) ≤ p := by positivity
  linarith

end

end Erdos612.DiameterUpperBoundTwoModFour
