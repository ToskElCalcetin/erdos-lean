import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open Finset

namespace Erdos720.OrderedPaths

def HasIncreasingPath {n : ℕ} (H : SimpleGraph (Fin n)) (m : ℕ) : Prop :=
  ∃ p : Fin (m + 1) → Fin n, StrictMono p ∧ ∀ i : Fin m, H.Adj (p i.castSucc) (p i.succ)

def Arrows {n : ℕ} (G : SimpleGraph (Fin n)) (r s : ℕ) : Prop :=
  ∀ red : SimpleGraph (Fin n), red ≤ G →
    HasIncreasingPath red r ∨ HasIncreasingPath (G \ red) s

noncomputable def orderedSizeRamsey (r s : ℕ) : ℕ :=
  sInf {m | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), Arrows G r s ∧ G.edgeSet.ncard = m}

theorem not_path_of_label {n m : ℕ} {H : SimpleGraph (Fin n)} (φ : Fin n → ℕ)
    (hφ : ∀ v, φ v < m) (h : ∀ u v, u < v → H.Adj u v → φ u < φ v) :
    ¬ HasIncreasingPath H m := by
  rintro ⟨p, hp, hadj⟩
  have hmono : StrictMono (fun i => φ (p i)) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    exact h _ _ (hp Fin.castSucc_lt_succ) (hadj i)
  have hinj : Function.Injective (fun i : Fin (m + 1) => (⟨φ (p i), hφ _⟩ : Fin m)) := by
    intro i j hij
    exact hmono.injective (by simpa using hij)
  have := Fintype.card_le_of_injective _ hinj
  simp at this

theorem not_arrows_of_labels {n r s : ℕ} {G : SimpleGraph (Fin n)} (Ψ Φ : Fin n → ℕ)
    (hΨ : ∀ v, Ψ v < r) (hΦ : ∀ v, Φ v < s)
    (h : ∀ u v, u < v → G.Adj u v → Ψ u < Ψ v ∨ Φ u < Φ v) : ¬ Arrows G r s := by
  intro hA
  have key : ∀ u v, (SimpleGraph.fromRel (fun u v => G.Adj u v ∧ u < v ∧ Ψ u < Ψ v)).Adj u v →
      G.Adj u v ∧ (u < v → Ψ u < Ψ v) := by
    intro u v huv
    rw [SimpleGraph.fromRel_adj] at huv
    rcases huv with ⟨_, h1 | h1⟩
    · exact ⟨h1.1, fun _ => h1.2.2⟩
    · exact ⟨h1.1.symm, fun h2 => absurd h1.2.1 h2.asymm⟩
  rcases hA (SimpleGraph.fromRel (fun u v => G.Adj u v ∧ u < v ∧ Ψ u < Ψ v))
    (fun u v huv => (key u v huv).1) with hp | hp
  · exact not_path_of_label Ψ hΨ (fun u v huv hadj => (key u v hadj).2 huv) hp
  · refine not_path_of_label Φ hΦ (fun u v huv hadj => ?_) hp
    rw [SimpleGraph.sdiff_adj] at hadj
    rcases h u v huv hadj.1 with h1 | h1
    · exact absurd ((SimpleGraph.fromRel_adj _ _ _).2 ⟨huv.ne, Or.inl ⟨hadj.1, huv, h1⟩⟩) hadj.2
    · exact h1

def position {n : ℕ} (D : Finset (Fin n)) (v : Fin n) : ℕ := (D.filter (· < v)).card

theorem position_le {n : ℕ} (D : Finset (Fin n)) (v : Fin n) : position D v ≤ D.card :=
  card_le_card (filter_subset _ _)

theorem position_mono {n : ℕ} (D : Finset (Fin n)) {u v : Fin n} (h : u ≤ v) :
    position D u ≤ position D v := by
  apply card_le_card
  intro w hw
  rw [mem_filter] at hw ⊢
  exact ⟨hw.1, hw.2.trans_le h⟩

theorem position_lt {n : ℕ} {D : Finset (Fin n)} {u v : Fin n} (hu : u ∈ D) (h : u < v) :
    position D u < position D v := by
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · exact ⟨u, by simp [hu, h], by simp⟩
  · intro w hw
    rw [mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.trans h⟩

theorem position_lt_card {n : ℕ} {D : Finset (Fin n)} {v : Fin n} (hv : v ∈ D) :
    position D v < D.card := by
  apply card_lt_card
  rw [ssubset_iff_of_subset (filter_subset _ _)]
  exact ⟨v, hv, by simp⟩

theorem not_arrows_of_split {n r s a a' t L : ℕ} {G : SimpleGraph (Fin n)}
    (D : Finset (Fin n)) (f g : Fin n → ℕ) (ht : 0 < t) (hr : a' + a ≤ r) (hs : L + t ≤ s)
    (hD : D.card ≤ a' * t) (hf : ∀ v, f v < a) (hg : ∀ v, g v < L)
    (h : ∀ u v, u < v → G.Adj u v → u ∉ D → v ∉ D → f u < f v ∨ g u < g v) :
    ¬ Arrows G r s := by
  classical
  have hblock : ∀ v ∈ D, position D v / t < a' := fun v hv =>
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (position_lt_card hv).trans_le hD)
  refine not_arrows_of_labels
    (fun v => if v ∈ D then position D v / t else a' + f v)
    (fun v => if v ∈ D then L + position D v % t else g v) ?_ ?_ ?_
  · intro v
    by_cases hv : v ∈ D
    · have := hblock v hv
      simp only [hv, ite_true]
      omega
    · have := hf v
      simp only [hv, ite_false]
      omega
  · intro v
    by_cases hv : v ∈ D
    · have := Nat.mod_lt (position D v) ht
      simp only [hv, ite_true]
      omega
    · have := hg v
      simp only [hv, ite_false]
      omega
  · intro u v huv hadj
    by_cases hu : u ∈ D <;> by_cases hv : v ∈ D <;> simp only [hu, hv, ite_true, ite_false]
    · have h1 := position_lt hu huv
      have h2 : position D u / t ≤ position D v / t := Nat.div_le_div_right h1.le
      rcases h2.lt_or_eq with h3 | h3
      · exact Or.inl h3
      · right
        have e1 := Nat.div_add_mod (position D u) t
        have e2 := Nat.div_add_mod (position D v) t
        rw [h3] at e1
        omega
    · have := hblock u hu
      left
      omega
    · have := hg u
      right
      omega
    · rcases h u v huv hadj hu hv with h1 | h1
      · left
        omega
      · exact Or.inr h1

open Classical in
theorem exists_colour {n a : ℕ} (M : Fin n → Fin n → Prop)
    (hM : ∀ u, (univ.filter (M u)).card < a) :
    ∃ f : Fin n → ℕ, (∀ v, f v < a) ∧ ∀ u v, u < v → M u v → f u ≠ f v := by
  suffices H : ∀ d : ℕ, ∃ f : Fin n → ℕ, (∀ v, f v < a) ∧
      ∀ u v : Fin n, n ≤ u.val + d → u < v → M u v → f u ≠ f v by
    obtain ⟨f, hf, h⟩ := H n
    exact ⟨f, hf, fun u v => h u v (by omega)⟩
  intro d
  induction d with
  | zero =>
    refine ⟨fun _ => 0, fun v => (Nat.zero_le _).trans_lt (hM v), fun u v hu => ?_⟩
    have := u.isLt
    omega
  | succ d ih =>
    obtain ⟨f, hf, h⟩ := ih
    by_cases hd : d + 1 ≤ n
    · obtain ⟨w, hw⟩ : ∃ w : Fin n, w.val = n - (d + 1) := ⟨⟨n - (d + 1), by omega⟩, rfl⟩
      obtain ⟨c, hc, hc'⟩ : ∃ c ∈ range a, c ∉ (univ.filter (M w)).image f := by
        apply Finset.exists_mem_notMem_of_card_lt_card
        rw [card_range]
        exact card_image_le.trans_lt (hM w)
      refine ⟨Function.update f w c, ?_, ?_⟩
      · intro v
        by_cases hv : v = w
        · rw [hv, Function.update_self]
          exact mem_range.1 hc
        · rw [Function.update_of_ne hv]
          exact hf v
      · intro u v hu huv hm
        have huv' : u.val < v.val := huv
        have hvw : v ≠ w := by
          intro e
          rw [e] at huv'
          omega
        rw [Function.update_of_ne hvw]
        by_cases huw : u = w
        · subst huw
          rw [Function.update_self]
          intro e
          exact hc' (mem_image.2 ⟨v, by simp [hm], e.symm⟩)
        · rw [Function.update_of_ne huw]
          have : u.val ≠ w.val := fun e => huw (Fin.ext e)
          exact h u v (by omega) huv hm
    · exact ⟨f, hf, fun u v hu => h u v (by have := u.isLt; omega)⟩

open Classical in
theorem mul_card_heavy_le {n : ℕ} (R : Fin n → Fin n → Prop) (a : ℕ) :
    a * (univ.filter fun u => a ≤ (univ.filter (R u)).card).card ≤
      (univ.filter fun p : Fin n × Fin n => R p.1 p.2).card := by
  have h1 : (univ.filter fun p : Fin n × Fin n => R p.1 p.2).card =
      ∑ u, (univ.filter (R u)).card := by
    simp only [card_filter]
    rw [← univ_product_univ, sum_product]
  rw [h1, mul_comm, ← smul_eq_mul]
  calc _ ≤ ∑ u ∈ univ.filter (fun u => a ≤ (univ.filter (R u)).card), (univ.filter (R u)).card :=
        card_nsmul_le_sum _ _ _ (fun u hu => (mem_filter.1 hu).2)
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

open Classical in
theorem card_pairs_le {n : ℕ} {G : SimpleGraph (Fin n)} {E : Fin n → Fin n → Prop}
    (hE : ∀ u v, E u v ↔ u < v ∧ G.Adj u v) :
    (univ.filter fun p : Fin n × Fin n => E p.1 p.2).card ≤ G.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun p => s(p.1, p.2)) ?_ ?_ (Set.toFinite _)
  · intro p hp
    simpa using ((hE _ _).1 (mem_filter.1 (mem_coe.1 hp)).2).2
  · intro p hp q hq hpq
    have h1 := ((hE _ _).1 (mem_filter.1 (mem_coe.1 hp)).2).1
    have h2 := ((hE _ _).1 (mem_filter.1 (mem_coe.1 hq)).2).1
    rcases Sym2.eq_iff.1 hpq with h3 | h3
    · exact Prod.ext h3.1 h3.2
    · rw [h3.1, h3.2] at h1
      exact absurd h1 h2.asymm

theorem exists_small_class {α : Type} [DecidableEq α] (T : ℕ → Finset α) (E : Finset α) {k : ℕ}
    (hk : 1 ≤ k) (hT : ∀ i, T i ⊆ E) (hd : ∀ i j, i < j → Disjoint (T i) (T j)) :
    ∃ i < k, k * (T i).card ≤ E.card := by
  by_contra! hc
  have h1 : ∑ i ∈ range k, (T i).card ≤ E.card := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.2 fun i _ => hT i)
    · intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact hd i j h
      · exact (hd j i h).symm
  have h2 : ∑ _i ∈ range k, E.card < ∑ i ∈ range k, k * (T i).card :=
    sum_lt_sum_of_nonempty ⟨0, mem_range.2 hk⟩ fun i hi => hc i (mem_range.1 hi)
  rw [sum_const, card_range, smul_eq_mul, ← mul_sum] at h2
  exact absurd (Nat.mul_le_mul_left k h1) (not_le.2 h2)

theorem halves (r : ℕ) : r ^ 2 / 4 = r / 2 * (r - r / 2) := by
  rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
  · have h1 : 2 * m / 2 = m := by omega
    have h2 : 2 * m - m = m := by omega
    rw [h1, h2]
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    ring
  · have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : 2 * m + 1 - m = m + 1 := by omega
    rw [h1, h2]
    have h3 : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    omega

theorem fits_first {r s a a' t Y : ℕ} (hr : r = a + a') (haa : a ≤ a') (ha : 1 ≤ a)
    (ht : 2 * t ≤ s) (hs : 3 * r ≤ s) (hY : 3 * r * Y ≤ a' * t) :
    (a + Y) * 2 + t ≤ s := by
  by_contra! hc
  subst hr
  have h1 : 3 * (a + a') * (s + 1) ≤ 3 * (a + a') * ((a + Y) * 2 + t) :=
    Nat.mul_le_mul_left _ hc
  have h2 : (2 * a' + 3 * (a + a')) * (2 * t) ≤ (2 * a' + 3 * (a + a')) * s :=
    Nat.mul_le_mul_left _ ht
  have h3 : (3 * a + a') * (3 * (a + a')) ≤ (3 * a + a') * s := Nat.mul_le_mul_left _ hs
  have h4 : a * (a + a') ≤ a' * (a + a') := Nat.mul_le_mul_right _ haa
  nlinarith

theorem fits_later {r s k a a' t q Y : ℕ} (hr : r = a + a') (haa : a ≤ a') (haa' : a' ≤ a + 1)
    (ha : 1 ≤ a) (ht : 2 * t ≤ s) (hk : 2 ≤ k) (hq : 3 * k * r ≤ q) (hs : 3 * k * r * q ≤ s)
    (hY : 3 * r * (Y * q) ≤ a' * t) : (a + Y) * (q + 1) + t ≤ s := by
  have hr2 : 2 ≤ r := by omega
  have h0 : 6 * r ≤ 3 * k * r := Nat.mul_le_mul_right r (by omega)
  have h1 : 6 * r * q ≤ s := (Nat.mul_le_mul_right q h0).trans hs
  have h2 : 12 * (a * q) ≤ s := by
    have : 12 * a * q ≤ 6 * r * q := Nat.mul_le_mul_right q (by omega)
    linarith
  have h3 : 144 * a ≤ s := by
    have h4 : 6 * r * 12 ≤ 6 * r * q := Nat.mul_le_mul_left _ (by omega)
    omega
  have h4 : 9 * (Y * q) ≤ 2 * t := by
    have h5 : 3 * a' * t ≤ 2 * r * t := Nat.mul_le_mul_right t (by omega)
    have : r * (9 * (Y * q)) ≤ r * (2 * t) := by linarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have h5 : Y ≤ Y * q := Nat.le_mul_of_pos_right _ (by omega)
  have h6 : (a + Y) * (q + 1) = a * q + a + Y * q + Y := by ring
  omega

theorem fits {r s k i a a' t : ℕ} (hr : r = a + a') (haa : a ≤ a') (haa' : a' ≤ a + 1)
    (ha : 1 ≤ a) (ht : 2 * t ≤ s) (hi : i < k) (hs : (3 * k * r) ^ k ≤ s) :
    (a + k * a' * t / (3 * k * r) ^ (i + 1)) * ((3 * k * r) ^ i + 1) + t ≤ s := by
  have hb : 1 ≤ 3 * k * r := Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
  have hpow : (3 * k * r) ^ (i + 1) ≤ s := (Nat.pow_le_pow_right hb hi).trans hs
  have hY : 3 * r * (k * a' * t / (3 * k * r) ^ (i + 1) * (3 * k * r) ^ i) ≤ a' * t := by
    have h1 := Nat.div_mul_le_self (k * a' * t) ((3 * k * r) ^ (i + 1))
    have h2 : k * (3 * r * (k * a' * t / (3 * k * r) ^ (i + 1) * (3 * k * r) ^ i)) ≤
        k * (a' * t) := by
      calc _ = k * a' * t / (3 * k * r) ^ (i + 1) * (3 * k * r) ^ (i + 1) := by
            rw [pow_succ]
            ring
        _ ≤ k * a' * t := h1
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  generalize k * a' * t / (3 * k * r) ^ (i + 1) = Y at hY ⊢
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [pow_zero, mul_one] at hY
    rw [zero_add, pow_one] at hpow
    rw [pow_zero]
    have h3 : 3 * r ≤ 3 * k * r := Nat.mul_le_mul_right r (by omega)
    exact fits_first hr haa ha ht (h3.trans hpow) hY
  · refine fits_later (k := k) hr haa haa' ha ht (by omega) ?_ ?_ hY
    · exact Nat.le_self_pow (by omega) _
    · rw [pow_succ, mul_comm] at hpow
      exact hpow

theorem step_high {x y e d q : ℕ} (h : x < y) (he : e ≤ q) :
    x * (q + 1) + e < y * (q + 1) + d := by
  have := Nat.mul_le_mul_right (q + 1) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this
  omega

theorem step_low {x y e d q : ℕ} (h : x ≤ y) (he : e < d) :
    x * (q + 1) + e < y * (q + 1) + d := by
  have := Nat.mul_le_mul_right (q + 1) h
  omega

theorem div_pow_congr {x y b i j : ℕ} (hij : i ≤ j) (h : x / b ^ i = y / b ^ i) :
    x / b ^ j = y / b ^ j := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

open Classical in
theorem base_bound {n r s : ℕ} {G : SimpleGraph (Fin n)} (hr : 2 ≤ r) (hrs : r ≤ s)
    (h : Arrows G r s) : r ^ 2 / 4 * (s / 2) < G.edgeSet.ncard := by
  by_contra! hE
  rw [halves] at hE
  obtain ⟨E, hE'⟩ : ∃ E : Fin n → Fin n → Prop, ∀ u v, E u v ↔ u < v ∧ G.Adj u v :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hpairs := card_pairs_le hE'
  obtain ⟨D, hD⟩ : ∃ D : Finset (Fin n), D = univ.filter fun u =>
      r / 2 ≤ (univ.filter (E u)).card := ⟨_, rfl⟩
  have hDcard : D.card ≤ (r - r / 2) * (s / 2) := by
    have h1 := mul_card_heavy_le E (r / 2)
    rw [← hD] at h1
    have h2 : r / 2 * D.card ≤ r / 2 * ((r - r / 2) * (s / 2)) := by
      rw [← mul_assoc]
      exact h1.trans (hpairs.trans hE)
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  obtain ⟨M, hM⟩ : ∃ M : Fin n → Fin n → Prop, ∀ u v, M u v ↔ u ∉ D ∧ E u v :=
    ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨f, hf, hfM⟩ := exists_colour (a := r / 2) M (by
    intro u
    by_cases hu : u ∈ D
    · rw [filter_eq_empty_iff.2 fun v _ h1 => ((hM u v).1 h1).1 hu, card_empty]
      omega
    · have h1 : ¬ r / 2 ≤ (univ.filter (E u)).card := fun h2 =>
        hu (by rw [hD, mem_filter]; exact ⟨mem_univ _, h2⟩)
      refine lt_of_le_of_lt (card_le_card fun v hv => ?_) (not_le.1 h1)
      rw [mem_filter] at hv ⊢
      exact ⟨hv.1, ((hM u v).1 hv.2).2⟩)
  refine not_arrows_of_split (a := r / 2) (a' := r - r / 2) (t := s / 2) (L := r / 2)
    D f (fun v => r / 2 - 1 - f v) (by omega) (by omega) (by omega) hDcard hf
    (fun v => by omega) ?_ h
  intro u v huv hadj hu _
  have h1 := hfM u v huv ((hM u v).2 ⟨hu, (hE' u v).2 ⟨huv, hadj⟩⟩)
  have h2 := hf u
  have h3 := hf v
  omega

open Classical in
theorem scale_bound {n r s k : ℕ} {G : SimpleGraph (Fin n)} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hs : (3 * k * r) ^ k ≤ s) (h : Arrows G r s) :
    k * (r ^ 2 / 4) * (s / 2) < G.edgeSet.ncard := by
  by_contra! hE
  rw [halves] at hE
  obtain ⟨E, hE'⟩ : ∃ E : Fin n → Fin n → Prop, ∀ u v, E u v ↔ u < v ∧ G.Adj u v :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hpairs := card_pairs_le hE'
  have hb : 6 ≤ 3 * k * r := Nat.mul_le_mul (by omega : 3 ≤ 3 * k) hr
  have hs6 : 6 ≤ s := hb.trans ((Nat.le_self_pow (by omega) _).trans hs)
  have hfits := fun i (hi : i < k) => fits (r := r) (s := s) (k := k) (i := i) (a := r / 2)
    (a' := r - r / 2) (t := s / 2) (by omega) (by omega) (by omega) (by omega) (by omega) hi hs
  obtain ⟨b, hbd⟩ : ∃ b, b = 3 * k * r := ⟨_, rfl⟩
  rw [← hbd] at hfits hb
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin n), B = univ.filter fun u =>
      r / 2 ≤ (univ.filter (E u)).card := ⟨_, rfl⟩
  have hBcard : B.card ≤ k * (r - r / 2) * (s / 2) := by
    have h1 := mul_card_heavy_le E (r / 2)
    rw [← hB] at h1
    have h2 : r / 2 * B.card ≤ r / 2 * (k * (r - r / 2) * (s / 2)) := by
      calc _ ≤ _ := h1.trans (hpairs.trans hE)
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Fin n → Fin n → Prop, ∀ i u v, S i u v ↔
      (u ∈ B ∧ v ∈ B) ∧ E u v ∧
        position B u / b ^ (i + 1) = position B v / b ^ (i + 1) ∧
        position B u / b ^ i ≠ position B v / b ^ i := ⟨_, fun _ _ _ => Iff.rfl⟩
  obtain ⟨i, hik, hi⟩ := exists_small_class
    (fun i => univ.filter fun p : Fin n × Fin n => S i p.1 p.2)
    (univ.filter fun p : Fin n × Fin n => E p.1 p.2) hk
    (fun i p hp => by
      rw [mem_filter] at hp ⊢
      exact ⟨hp.1, ((hS _ _ _).1 hp.2).2.1⟩)
    (fun i j hij => by
      rw [disjoint_left]
      intro p hp hq
      have h1 := ((hS _ _ _).1 (mem_filter.1 hp).2).2.2.1
      have h2 := ((hS _ _ _).1 (mem_filter.1 hq).2).2.2.2
      exact h2 (div_pow_congr hij h1))
  obtain ⟨D, hD⟩ : ∃ D : Finset (Fin n), D = univ.filter fun u =>
      r / 2 ≤ (univ.filter (S i u)).card := ⟨_, rfl⟩
  have hDcard : D.card ≤ (r - r / 2) * (s / 2) := by
    have h1 := mul_card_heavy_le (S i) (r / 2)
    rw [← hD] at h1
    have h2 : k * (r / 2) * D.card ≤ k * (r / 2) * ((r - r / 2) * (s / 2)) := by
      calc _ = k * (r / 2 * D.card) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left k h1).trans (hi.trans (hpairs.trans hE))
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos (by omega) (by omega))
  obtain ⟨M, hM⟩ : ∃ M : Fin n → Fin n → Prop, ∀ u v, M u v ↔
      u ∉ D ∧ E u v ∧ (u ∉ B ∨ S i u v) := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨f, hf, hfM⟩ := exists_colour (a := r / 2) M (by
    intro u
    by_cases hu : u ∈ D
    · rw [filter_eq_empty_iff.2 fun v _ h1 => ((hM u v).1 h1).1 hu, card_empty]
      omega
    · by_cases huB : u ∈ B
      · have h1 : ¬ r / 2 ≤ (univ.filter (S i u)).card := fun h2 =>
          hu (by rw [hD, mem_filter]; exact ⟨mem_univ _, h2⟩)
        refine lt_of_le_of_lt (card_le_card fun v hv => ?_) (not_le.1 h1)
        rw [mem_filter] at hv ⊢
        exact ⟨hv.1, ((hM u v).1 hv.2).2.2.resolve_left fun h3 => h3 huB⟩
      · have h1 : ¬ r / 2 ≤ (univ.filter (E u)).card := fun h2 =>
          huB (by rw [hB, mem_filter]; exact ⟨mem_univ _, h2⟩)
        refine lt_of_le_of_lt (card_le_card fun v hv => ?_) (not_le.1 h1)
        rw [mem_filter] at hv ⊢
        exact ⟨hv.1, ((hM u v).1 hv.2).2.1⟩)
  have hq : 0 < b ^ i := Nat.pow_pos (by omega)
  have he : ∀ v, (if v ∈ B then position B v % b ^ i else b ^ i) ≤ b ^ i := by
    intro v
    split
    · exact (Nat.mod_lt _ hq).le
    · exact le_rfl
  refine not_arrows_of_split (a := r / 2) (a' := r - r / 2) (t := s / 2)
    (L := (r / 2 + k * (r - r / 2) * (s / 2) / b ^ (i + 1)) * (b ^ i + 1)) D f
    (fun v => (r / 2 - 1 - f v + position B v / b ^ (i + 1)) * (b ^ i + 1) +
      (if v ∈ B then position B v % b ^ i else b ^ i))
    (by omega) (by omega) (hfits i hik) hDcard hf ?_ ?_ h
  · intro v
    have h1 : position B v / b ^ (i + 1) ≤ k * (r - r / 2) * (s / 2) / b ^ (i + 1) :=
      Nat.div_le_div_right ((position_le B v).trans hBcard)
    have h2 := step_high (d := 0) (show r / 2 - 1 - f v + position B v / b ^ (i + 1) <
      r / 2 + k * (r - r / 2) * (s / 2) / b ^ (i + 1) by omega) (he v)
    simpa using h2
  · intro u v huv hadj hu _
    have h1 : position B u / b ^ (i + 1) ≤ position B v / b ^ (i + 1) :=
      Nat.div_le_div_right (position_mono B huv.le)
    have h2 := hf u
    have h3 := hf v
    by_cases hfuv : f u < f v
    · exact Or.inl hfuv
    · right
      by_cases hm : u ∉ B ∨ S i u v
      · have h4 := hfM u v huv ((hM u v).2 ⟨hu, (hE' u v).2 ⟨huv, hadj⟩, hm⟩)
        exact step_high (by omega) (he u)
      · push Not at hm
        by_cases hvB : v ∈ B
        · by_cases h5 : position B u / b ^ (i + 1) = position B v / b ^ (i + 1)
          · have h6 : position B u / b ^ i = position B v / b ^ i := by
              by_contra h7
              exact hm.2 ((hS _ _ _).2 ⟨⟨hm.1, hvB⟩, (hE' u v).2 ⟨huv, hadj⟩, h5, h7⟩)
            refine step_low (by omega) ?_
            simp only [hm.1, hvB, ite_true]
            have e1 := Nat.div_add_mod (position B u) (b ^ i)
            have e2 := Nat.div_add_mod (position B v) (b ^ i)
            have e3 := position_lt hm.1 huv
            rw [h6] at e1
            omega
          · exact step_high (by omega) (he u)
        · refine step_low (by omega) ?_
          simp only [hm.1, hvB, ite_true, ite_false]
          exact Nat.mod_lt _ hq

theorem two_mul_sq_le {r : ℕ} (hr : 2 ≤ r) : 2 * r ^ 2 ≤ 9 * (r ^ 2 / 4) := by
  rw [halves]
  obtain ⟨a, ha⟩ : ∃ a, a = r / 2 := ⟨_, rfl⟩
  rw [← ha]
  have h1 : 1 ≤ a := by omega
  rcases (by omega : r = 2 * a ∨ r = 2 * a + 1) with rfl | rfl
  · have h2 : 2 * a - a = a := by omega
    rw [h2]
    nlinarith
  · have h2 : 2 * a + 1 - a = a + 1 := by omega
    rw [h2]
    nlinarith

theorem two_mul_sq_mul_le {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    2 * (r ^ 2 * s) ≤ 27 * (r ^ 2 / 4 * (s / 2)) := by
  have h1 := Nat.mul_le_mul (two_mul_sq_le hr) (by omega : s ≤ 3 * (s / 2))
  linarith

theorem one_le_log {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) :
    1 ≤ Real.log (3 * r * Real.log s) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hr.trans hrs
  have h1 : Real.log 2 ≤ Real.log s := Real.log_le_log (by norm_num) hs'
  have h2 := Real.log_two_gt_d9
  have h3 : Real.exp 1 ≤ 3 * r * Real.log s := by
    have h4 := Real.exp_one_lt_d9
    nlinarith
  rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) h3)]
  exact h3

theorem pow_le_of_floor {r s k : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s)
    (hk : (k : ℝ) ≤ Real.log s / Real.log (3 * r * Real.log s)) : (3 * k * r) ^ k ≤ s := by
  have h1 := one_le_log hr hrs
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hr.trans hrs
  have h0 : 0 < Real.log s := Real.log_pos (by linarith)
  have hy : (0 : ℝ) < 3 * r * Real.log s := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    positivity
  have h2 : (k : ℝ) * Real.log (3 * r * Real.log s) ≤ Real.log s :=
    (le_div_iff₀ (by linarith)).1 hk
  have h3 : (k : ℝ) ≤ Real.log s := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have h4 : ((3 * k * r : ℕ) : ℝ) ≤ 3 * r * Real.log s := by
    push_cast
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  have h5 : ((3 * k * r : ℕ) : ℝ) ^ k ≤ s := by
    calc _ ≤ (3 * r * Real.log s) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) h4 k
      _ = Real.exp (k * Real.log (3 * r * Real.log s)) := by
          rw [Real.exp_nat_mul, Real.exp_log hy]
      _ ≤ Real.exp (Real.log s) := Real.exp_le_exp.2 h2
      _ = s := Real.exp_log (by linarith)
  exact_mod_cast h5

theorem log_bound {n r s : ℕ} {G : SimpleGraph (Fin n)} (hr : 2 ≤ r) (hrs : r ≤ s)
    (h : Arrows G r s) :
    1 / 27 * (r : ℝ) ^ 2 * s * Real.log s / Real.log (3 * r * Real.log s) <
      G.edgeSet.ncard := by
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log s / Real.log (3 * r * Real.log s) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = r ^ 2 / 4 * (s / 2) := ⟨_, rfl⟩
  have h1 : 2 * (r ^ 2 * s) ≤ 27 * W := hW ▸ two_mul_sq_mul_le hr (hr.trans hrs)
  have h2 : 2 * ((r : ℝ) ^ 2 * s) ≤ 27 * W := by exact_mod_cast h1
  have h3 : 0 ≤ x := by
    rw [hx]
    exact div_nonneg (Real.log_natCast_nonneg s) (by linarith [one_le_log hr hrs])
  have h4 : 1 / 27 * (r : ℝ) ^ 2 * s * x ≤ W * (x / 2) := by nlinarith
  rw [mul_div_assoc, ← hx]
  refine h4.trans_lt ?_
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  rcases lt_or_ge x 1 with h5 | h5
  · have h6 : (W : ℝ) < G.edgeSet.ncard := by
      rw [hW]
      exact_mod_cast base_bound hr hrs h
    nlinarith
  · obtain ⟨k, hk⟩ : ∃ k, k = ⌊x⌋₊ := ⟨_, rfl⟩
    have hk1 : 1 ≤ k := by
      rw [hk]
      exact Nat.le_floor (by exact_mod_cast h5)
    have hk2 : (k : ℝ) ≤ x := by
      rw [hk]
      exact Nat.floor_le h3
    have hk3 : x < k + 1 := by
      rw [hk]
      exact Nat.lt_floor_add_one x
    have h6 := scale_bound hr hk1 (pow_le_of_floor hr hrs (by rw [← hx]; exact hk2)) h
    rw [mul_assoc, ← hW] at h6
    have h7 : (k : ℝ) * W < G.edgeSet.ncard := by exact_mod_cast h6
    have h8 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith

theorem uniform_bound (C : ℕ) : ∃ m s₀ : ℕ, ∀ (n r s : ℕ) (G : SimpleGraph (Fin n)),
    2 ≤ r → r ^ m ≤ s → s₀ ≤ s → Arrows G r s → C * (r ^ 2 * s) < G.edgeSet.ncard := by
  obtain ⟨k, hk⟩ : ∃ k, k = 14 * C + 1 := ⟨_, rfl⟩
  refine ⟨k * 2, (3 * k) ^ (k * 2), fun n r s G hr hrs hs h => ?_⟩
  have h1 : ((3 * k * r) ^ k) ^ 2 ≤ s ^ 2 := by
    rw [← pow_mul, mul_pow, sq s]
    exact Nat.mul_le_mul hs hrs
  have h2 : (3 * k * r) ^ k ≤ s := (Nat.pow_le_pow_iff_left two_ne_zero).1 h1
  have h3 : r ≤ s := (Nat.le_self_pow (by omega) r).trans hrs
  have h4 := scale_bound hr (by omega) h2 h
  have h5 := Nat.mul_le_mul_left C (two_mul_sq_mul_le hr (hr.trans h3))
  rw [mul_assoc, hk] at h4
  generalize r ^ 2 / 4 * (s / 2) = W at h4 h5
  have h6 : 2 * (C * (r ^ 2 * s)) ≤ 2 * ((14 * C + 1) * W) := by
    calc _ = C * (2 * (r ^ 2 * s)) := by ring
      _ ≤ C * (27 * W) := h5
      _ ≤ C * (27 * W) + (C * W + 2 * W) := Nat.le_add_right _ _
      _ = _ := by ring
  omega

theorem exists_label_of_not_path {n m : ℕ} {H : SimpleGraph (Fin n)}
    (h : ¬ HasIncreasingPath H m) :
    ∃ φ : Fin n → ℕ, (∀ v, φ v < m) ∧ ∀ u v, u < v → H.Adj u v → φ u < φ v := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Fin n → ℕ → Prop, ∀ v j, P v j ↔ ∃ p : Fin (j + 1) → Fin n,
      StrictMono p ∧ (∀ i : Fin j, H.Adj (p i.castSucc) (p i.succ)) ∧ p (Fin.last j) = v :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have h0 : ∀ v, P v 0 := fun v => (hP v 0).2
    ⟨fun _ => v, fun a b hab => absurd (Fin.lt_def.1 hab) (by omega), fun i => i.elim0, rfl⟩
  have hspec : ∀ v, P v (Nat.findGreatest (P v) m) := fun v =>
    Nat.findGreatest_spec (Nat.zero_le m) (h0 v)
  have hlt : ∀ v, Nat.findGreatest (P v) m < m := by
    intro v
    refine lt_of_le_of_ne (Nat.findGreatest_le m) fun e => h ?_
    have h1 := hspec v
    rw [e] at h1
    obtain ⟨p, hp, hadj, _⟩ := (hP v m).1 h1
    exact ⟨p, hp, hadj⟩
  refine ⟨fun v => Nat.findGreatest (P v) m, hlt, fun u v huv hadj => ?_⟩
  obtain ⟨p, hp, hpadj, hpu⟩ := (hP u _).1 (hspec u)
  refine Nat.lt_of_succ_le (Nat.le_findGreatest (hlt u) ((hP v _).2 ⟨Fin.snoc p v, ?_, ?_, ?_⟩))
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hpu]
      exact huv
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact hp Fin.castSucc_lt_succ
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hpu]
      exact hadj
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact hpadj j
  · exact Fin.snoc_last _ _

theorem complete_graph_arrows (r s : ℕ) :
    Arrows (⊤ : SimpleGraph (Fin (r * s + 1))) r s := by
  intro red _
  by_contra! hc
  obtain ⟨φ, hφ, h1⟩ := exists_label_of_not_path hc.1
  obtain ⟨ψ, hψ, h2⟩ := exists_label_of_not_path hc.2
  have hne : ∀ u v, u < v → ¬ (φ u = φ v ∧ ψ u = ψ v) := by
    intro u v huv he
    by_cases hr : red.Adj u v
    · exact (h1 u v huv hr).ne he.1
    · exact (h2 u v huv ((SimpleGraph.sdiff_adj _ _ _ _).2 ⟨huv.ne, hr⟩)).ne he.2
  have hinj : Function.Injective
      (fun v => ((⟨φ v, hφ v⟩, ⟨ψ v, hψ v⟩) : Fin r × Fin s)) := by
    intro u v huv
    have h3 : φ u = φ v ∧ ψ u = ψ v := by simpa using huv
    by_contra hn
    rcases lt_or_gt_of_ne hn with h4 | h4
    · exact hne u v h4 h3
    · exact hne v u h4 ⟨h3.1.symm, h3.2.symm⟩
  have := Fintype.card_le_of_injective _ hinj
  simp at this

theorem exists_optimal (r s : ℕ) : ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    Arrows G r s ∧ G.edgeSet.ncard = orderedSizeRamsey r s :=
  Nat.sInf_mem (s := {m | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    Arrows G r s ∧ G.edgeSet.ncard = m}) ⟨_, _, _, complete_graph_arrows r s, rfl⟩

theorem ordered_size_ramsey :
    (∀ r s k : ℕ, 2 ≤ r → 1 ≤ k → (3 * k * r) ^ k ≤ s →
      k * (r ^ 2 / 4) * (s / 2) < orderedSizeRamsey r s) ∧
    (∀ r s : ℕ, 2 ≤ r → r ≤ s →
      1 / 27 * (r : ℝ) ^ 2 * s * Real.log s / Real.log (3 * r * Real.log s) <
        orderedSizeRamsey r s) ∧
    (∀ C : ℕ, ∃ m s₀ : ℕ, ∀ r s : ℕ, 2 ≤ r → r ^ m ≤ s → s₀ ≤ s →
      C * (r ^ 2 * s) < orderedSizeRamsey r s) := by
  refine ⟨fun r s k hr hk hs => ?_, fun r s hr hrs => ?_, fun C => ?_⟩
  · obtain ⟨n, G, hG, hm⟩ := exists_optimal r s
    rw [← hm]
    exact scale_bound hr hk hs hG
  · obtain ⟨n, G, hG, hm⟩ := exists_optimal r s
    rw [← hm]
    exact log_bound hr hrs hG
  · obtain ⟨m, s₀, h⟩ := uniform_bound C
    refine ⟨m, s₀, fun r s hr hrs hs => ?_⟩
    obtain ⟨n, G, hG, hm⟩ := exists_optimal r s
    rw [← hm]
    exact h n r s G hr hrs hs hG

end Erdos720.OrderedPaths
