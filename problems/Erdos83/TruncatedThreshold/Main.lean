import Mathlib

namespace Erdos83.TruncatedThreshold

open Finset

def PairwiseMeet {n : ℕ} (t : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, t ≤ (A ∩ B).card

def franklFamily (n t r : ℕ) : Finset (Finset (Fin n)) :=
  {A | t + r ≤ (A.filter fun i => i.val < t + 2 * r).card}

def upTo {n : ℕ} (k : ℕ) (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  F.filter fun A => A.card ≤ k

def initial (n a : ℕ) : Finset (Fin n) := {i | i.val < a}

theorem card_initial {n a : ℕ} (h : a ≤ n) : (initial n a).card = a := by
  unfold initial
  rw [Fin.card_filter_val_lt]
  omega

theorem mem_frankl {n t r : ℕ} (A : Finset (Fin n)) :
    A ∈ franklFamily n t r ↔ t + r ≤ (A ∩ initial n (t + 2 * r)).card := by
  have : A ∩ initial n (t + 2 * r) = A.filter fun i => i.val < t + 2 * r := by
    ext i
    simp [initial]
  rw [this]
  simp [franklFamily]

theorem frankl_meet {n t r : ℕ} (h : t + 2 * r ≤ n) : PairwiseMeet t (franklFamily n t r) := by
  intro A hA B hB
  rw [mem_frankl] at hA hB
  have hM := card_initial h
  have h1 := card_union_add_card_inter (A ∩ initial n (t + 2 * r)) (B ∩ initial n (t + 2 * r))
  have h2 : ((A ∩ initial n (t + 2 * r)) ∪ (B ∩ initial n (t + 2 * r))).card ≤
      (initial n (t + 2 * r)).card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  have h3 : ((A ∩ initial n (t + 2 * r)) ∩ (B ∩ initial n (t + 2 * r))).card ≤ (A ∩ B).card :=
    card_le_card (inter_subset_inter inter_subset_left inter_subset_left)
  omega

theorem card_split {n : ℕ} (M : Finset (Fin n)) (P Q : ℕ → Prop) [DecidablePred P]
    [DecidablePred Q] :
    (univ.filter fun A : Finset (Fin n) => P (A ∩ M).card ∧ Q (A \ M).card).card =
      (M.powerset.filter fun B => P B.card).card * (Mᶜ.powerset.filter fun C => Q C.card).card := by
  rw [← card_product]
  have key : ∀ B C : Finset (Fin n), B ⊆ M → C ⊆ Mᶜ → (B ∪ C) ∩ M = B ∧ (B ∪ C) \ M = C := by
    intro B C hB hC
    constructor
    · ext i
      have h1 := @hB i
      have h2 := @hC i
      simp only [mem_compl, mem_inter, mem_union] at *
      tauto
    · ext i
      have h1 := @hB i
      have h2 := @hC i
      simp only [mem_compl, mem_sdiff, mem_union] at *
      tauto
  refine card_nbij' (fun A => (A ∩ M, A \ M)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_powerset]
    refine ⟨⟨inter_subset_right, hA.1⟩, ?_, hA.2⟩
    intro i hi
    simp only [mem_sdiff] at hi
    simpa using hi.2
  · intro p hp
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_powerset] at hp
    obtain ⟨h1, h2⟩ := key p.1 p.2 hp.1.1 hp.2.1
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    rw [h1, h2]
    exact ⟨hp.1.2, hp.2.2⟩
  · intro A _
    ext i
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  · intro p hp
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_powerset] at hp
    obtain ⟨h1, h2⟩ := key p.1 p.2 hp.1.1 hp.2.1
    exact Prod.ext h1 h2

theorem window_lower {n : ℕ} (M : Finset (Fin n)) (P : ℕ → Prop) [DecidablePred P]
    (I : Finset ℕ) (v : ℝ) (h : ∀ i ∈ I, P i ∧ v ≤ (M.card.choose i : ℝ)) :
    (I.card : ℝ) * v ≤ ((M.powerset.filter fun B => P B.card).card : ℝ) := by
  have h1 : (I.biUnion fun i => M.powersetCard i).card = ∑ i ∈ I, M.card.choose i := by
    rw [card_biUnion]
    · simp
    · intro i _ j _ hij
      exact M.pairwise_disjoint_powersetCard hij
  have h2 : (I.biUnion fun i => M.powersetCard i) ⊆ M.powerset.filter fun B => P B.card := by
    intro B hB
    simp only [mem_biUnion, mem_powersetCard] at hB
    obtain ⟨i, hi, hBM, hBi⟩ := hB
    simp only [mem_filter, mem_powerset]
    exact ⟨hBM, hBi ▸ (h i hi).1⟩
  have h3 := card_le_card h2
  rw [h1] at h3
  calc (I.card : ℝ) * v = ∑ _i ∈ I, v := by simp
    _ ≤ ∑ i ∈ I, (M.card.choose i : ℝ) := sum_le_sum fun i hi => (h i hi).2
    _ ≤ _ := by exact_mod_cast h3

theorem strip_upper {n : ℕ} (t r : ℕ) (h : t + 2 * r ≤ n) :
    (univ.filter fun A : Finset (Fin n) => r < (A ∩ initial n (t + 2 * r)).card ∧
      (A ∩ initial n (t + 2 * r)).card < t + r).card ≤
      (t - 1) * (t + 2 * r).choose ((t + 2 * r) / 2) * 2 ^ (n - (t + 2 * r)) := by
  have h0 := card_split (initial n (t + 2 * r)) (fun i => r < i ∧ i < t + r) (fun _ => True)
  simp only [and_true] at h0
  rw [h0]
  refine Nat.mul_le_mul ?_ ?_
  · have h2 : (initial n (t + 2 * r)).powerset.filter (fun B => r < B.card ∧ B.card < t + r) ⊆
        (Ioo r (t + r)).biUnion fun i => (initial n (t + 2 * r)).powersetCard i := by
      intro B hB
      simp only [mem_filter, mem_powerset] at hB
      simp only [mem_biUnion, mem_powersetCard, mem_Ioo]
      exact ⟨B.card, hB.2, hB.1, rfl⟩
    refine (card_le_card h2).trans ((card_biUnion_le_card_mul _ _
      ((t + 2 * r).choose ((t + 2 * r) / 2)) ?_).trans ?_)
    · intro i _
      rw [card_powersetCard, card_initial h]
      exact Nat.choose_le_middle _ _
    · rw [Nat.card_Ioo]
      exact Nat.mul_le_mul_right _ (by omega)
  · rw [filter_true, card_powerset, card_compl, card_initial h, Fintype.card_fin]

theorem half_identity {n t r : ℕ} (h : t + 2 * r ≤ n) (ht : 1 ≤ t) :
    2 * (franklFamily n t r).card +
      (univ.filter fun A : Finset (Fin n) => r < (A ∩ initial n (t + 2 * r)).card ∧
        (A ∩ initial n (t + 2 * r)).card < t + r).card = 2 ^ n := by
  have hc : ∀ A : Finset (Fin n), (Aᶜ ∩ initial n (t + 2 * r)).card +
      (A ∩ initial n (t + 2 * r)).card = t + 2 * r := by
    intro A
    have h1 := card_sdiff_add_card_inter (initial n (t + 2 * r)) A
    have h2 : Aᶜ ∩ initial n (t + 2 * r) = initial n (t + 2 * r) \ A := by
      ext i
      simp only [mem_inter, mem_compl, mem_sdiff]
      tauto
    rw [h2, inter_comm A, h1, card_initial h]
  have h1 : (franklFamily n t r).card =
      (univ.filter fun A : Finset (Fin n) => (A ∩ initial n (t + 2 * r)).card ≤ r).card := by
    refine card_nbij' (fun A => Aᶜ) (fun A => Aᶜ) ?_ ?_ ?_ ?_
    · intro A hA
      have h1 := (mem_frankl A).1 (mem_coe.1 hA)
      have h2 := hc A
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      change (Aᶜ ∩ initial n (t + 2 * r)).card ≤ r
      omega
    · intro A hA
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA
      have h2 := hc A
      refine mem_coe.2 ((mem_frankl _).2 ?_)
      change t + r ≤ (Aᶜ ∩ initial n (t + 2 * r)).card
      omega
    · intro A _
      exact compl_compl A
    · intro A _
      exact compl_compl A
  have h2 : (franklFamily n t r).card =
      (univ.filter fun A : Finset (Fin n) => t + r ≤ (A ∩ initial n (t + 2 * r)).card).card := by
    congr 1
    ext A
    simp [mem_frankl]
  have h3 : (univ : Finset (Finset (Fin n))).card = 2 ^ n := by simp
  rw [two_mul]
  nth_rewrite 1 [h1]
  rw [h2, ← h3, card_eq_sum_ones univ, card_filter, card_filter, card_filter, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  split_ifs <;> omega

theorem compare {n t r k : ℕ} (ht : 1 ≤ t) (hn : t ≤ n) (hk : t + (n - t) / 2 ≤ k)
    (h : 2 ^ n < 2 * (franklFamily n t r).card +
      2 * (univ.filter fun A : Finset (Fin n) => k < A.card ∧ A ∉ franklFamily n t r).card) :
    (upTo k (franklFamily n t ((n - t) / 2))).card < (upTo k (franklFamily n t r)).card := by
  have hq : t + 2 * ((n - t) / 2) ≤ n := by omega
  have h1 := half_identity hq ht
  have h2 : (upTo k (franklFamily n t ((n - t) / 2))).card +
      (univ.filter fun A : Finset (Fin n) => k < A.card).card ≤
      (franklFamily n t ((n - t) / 2)).card := by
    rw [← card_union_of_disjoint]
    · refine card_le_card (union_subset (filter_subset _ _) ?_)
      intro A hA
      simp only [mem_filter, mem_univ, true_and] at hA
      rw [mem_frankl]
      have h3 := card_inter_add_card_sdiff A (initial n (t + 2 * ((n - t) / 2)))
      have h4 : (A \ initial n (t + 2 * ((n - t) / 2))).card ≤
          (initial n (t + 2 * ((n - t) / 2)))ᶜ.card := by
        refine card_le_card fun i hi => ?_
        simp only [mem_sdiff] at hi
        simpa using hi.2
      rw [card_compl, card_initial hq, Fintype.card_fin] at h4
      omega
    · rw [disjoint_left]
      intro A hA hA'
      simp only [upTo, mem_filter, mem_univ, true_and] at hA hA'
      omega
  have h5 : (upTo k (franklFamily n t r)).card +
      (univ.filter fun A : Finset (Fin n) => k < A.card).card = (franklFamily n t r).card +
      (univ.filter fun A : Finset (Fin n) => k < A.card ∧ A ∉ franklFamily n t r).card := by
    have e1 : upTo k (franklFamily n t r) =
        univ.filter fun A => A ∈ franklFamily n t r ∧ A.card ≤ k := by
      ext A
      simp [upTo]
    have e2 : (franklFamily n t r).card =
        (univ.filter fun A => A ∈ franklFamily n t r).card := by
      congr 1
      ext A
      simp
    rw [e1, e2]
    simp only [card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    by_cases hA : A ∈ franklFamily n t r <;> by_cases hA' : A.card ≤ k <;>
      simp [hA, hA', not_lt.2, not_le.1]
  omega

theorem ratio (N x : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : 1 ≤ θ * (((N / 2 : ℕ) : ℝ) - x)) :
    ∀ i : ℕ, i ≤ x → (N.choose (N / 2) : ℝ) ≤ N.choose (N / 2 + i) * Real.exp ((i : ℝ) ^ 2 * θ) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have ih := ih (by omega)
    generalize hh : N / 2 = h at *
    have hx : (x : ℝ) < h := by
      by_contra hcon
      have : θ * ((h : ℝ) - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ0 (by linarith)
      linarith
    have hx' : x < h := by exact_mod_cast hx
    have e := Nat.choose_succ_right_eq N (h + i)
    have e' : (N.choose (h + i + 1) : ℝ) * (h + i + 1) = N.choose (h + i) * (N - (h + i)) := by
      have := congrArg (fun z : ℕ => (z : ℝ)) e
      push_cast [Nat.cast_sub (show h + i ≤ N by omega)] at this
      linarith
    have hN : (2 * h : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * h ≤ N)
    have hix : (i : ℝ) + 1 ≤ x := by exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hc0 : (0 : ℝ) ≤ N.choose h := Nat.cast_nonneg _
    have hc1 : (0 : ℝ) ≤ N.choose (h + i) := Nat.cast_nonneg _
    have hd : (0 : ℝ) ≤ (N : ℝ) - (h + i) := by linarith
    have hθi : 1 ≤ θ * ((N : ℝ) - (h + i)) :=
      hθ.trans (mul_le_mul_of_nonneg_left (by linarith) hθ0)
    have h1 : (h : ℝ) + i + 1 ≤ ((N : ℝ) - (h + i)) * Real.exp ((2 * i + 1) * θ) := by
      have h2 := Real.add_one_le_exp ((2 * (i : ℝ) + 1) * θ)
      have h3 := mul_le_mul_of_nonneg_left h2 hd
      have h4 : (2 * (i : ℝ) + 1) * 1 ≤ (2 * (i : ℝ) + 1) * (θ * ((N : ℝ) - (h + i))) :=
        mul_le_mul_of_nonneg_left hθi (by linarith)
      nlinarith
    have hpos : (0 : ℝ) < (h : ℝ) + i + 1 := by positivity
    have hexp : Real.exp (((i + 1 : ℕ) : ℝ) ^ 2 * θ) =
        Real.exp ((i : ℝ) ^ 2 * θ) * Real.exp ((2 * i + 1) * θ) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp, ← add_assoc]
    refine le_of_mul_le_mul_right ?_ hpos
    calc (N.choose h : ℝ) * (h + i + 1)
        ≤ (N.choose (h + i) * Real.exp ((i : ℝ) ^ 2 * θ)) *
          (((N : ℝ) - (h + i)) * Real.exp ((2 * i + 1) * θ)) :=
          mul_le_mul ih h1 hpos.le (by positivity)
      _ = (N.choose (h + i) * ((N : ℝ) - (h + i))) *
          (Real.exp ((i : ℝ) ^ 2 * θ) * Real.exp ((2 * i + 1) * θ)) := by ring
      _ = _ := by rw [← e']; ring

theorem central (p : ℕ) : 16 ^ p ≤ (4 * p + 1) * p.centralBinom ^ 2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    have e := Nat.succ_mul_centralBinom_succ p
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (p + 1) ^ 2 by positivity)
    calc (p + 1) ^ 2 * 16 ^ (p + 1) = 16 * (p + 1) ^ 2 * 16 ^ p := by ring
      _ ≤ 16 * (p + 1) ^ 2 * ((4 * p + 1) * p.centralBinom ^ 2) := Nat.mul_le_mul_left _ ih
      _ = (16 * (p + 1) ^ 2 * (4 * p + 1)) * p.centralBinom ^ 2 := by ring
      _ ≤ (4 * (4 * p + 5) * (2 * p + 1) ^ 2) * p.centralBinom ^ 2 :=
          Nat.mul_le_mul_right _ (by nlinarith)
      _ = (4 * p + 5) * (2 * (2 * p + 1) * p.centralBinom) ^ 2 := by ring
      _ = (4 * p + 5) * ((p + 1) * (p + 1).centralBinom) ^ 2 := by rw [e]
      _ = _ := by ring

theorem middle_lower {N b : ℕ} (hb : N + 1 ≤ b * b) : 2 ^ N ≤ 4 * b * N.choose (N / 2) := by
  have h1 := central (N / 2)
  have h2 : (4 ^ (N / 2)) ^ 2 ≤ (2 * b * (N / 2).centralBinom) ^ 2 := by
    calc (4 ^ (N / 2)) ^ 2 = 16 ^ (N / 2) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (4 * (N / 2) + 1) * (N / 2).centralBinom ^ 2 := h1
      _ ≤ (4 * (b * b)) * (N / 2).centralBinom ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have h3 : 4 ^ (N / 2) ≤ 2 * b * (N / 2).centralBinom :=
    (Nat.pow_le_pow_iff_left two_ne_zero).1 h2
  have h4 : (N / 2).centralBinom ≤ N.choose (N / 2) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.choose_le_choose _ (by omega)
  calc 2 ^ N ≤ 2 ^ (2 * (N / 2) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 * 4 ^ (N / 2) := by rw [pow_succ, pow_mul]; ring
    _ ≤ 2 * (2 * b * (N / 2).centralBinom) := Nat.mul_le_mul_left _ h3
    _ ≤ 2 * (2 * b * N.choose (N / 2)) := by gcongr
    _ = _ := by ring

theorem inner_window {n t r L : ℕ} (hn : t + 2 * r ≤ n) (hL : 1 ≤ L) (hr : L * L + L ≤ r) :
    (L : ℝ) * (((t + 2 * r).choose ((t + 2 * r) / 2) : ℝ) / 3) ≤
      (((initial n (t + 2 * r)).powerset.filter fun B =>
        r + t / 2 < B.card + L ∧ B.card ≤ r + t / 2).card : ℝ) := by
  have hu : (t + 2 * r) / 2 = r + t / 2 := by omega
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hrR : (L : ℝ) * L + L ≤ ((r + t / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : L * L + L ≤ r + t / 2)
  have hsq : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hI : (Ioc (r + t / 2 - L) (r + t / 2)).card = L := by
    rw [Nat.card_Ioc]
    have : L ≤ L * L + L := Nat.le_add_left _ _
    omega
  have key := window_lower (initial n (t + 2 * r))
    (fun i => r + t / 2 < i + L ∧ i ≤ r + t / 2) (Ioc (r + t / 2 - L) (r + t / 2))
    (((t + 2 * r).choose ((t + 2 * r) / 2) : ℝ) / 3) ?_
  · rwa [hI] at key
  · intro i hi
    rw [mem_Ioc] at hi
    refine ⟨by omega, ?_⟩
    rw [card_initial hn]
    have h1 := ratio (t + 2 * r) L (1 / (L : ℝ) ^ 2) (by positivity) (by
      rw [hu, one_div, ← div_eq_inv_mul, le_div_iff₀ hsq]
      nlinarith) (t + 2 * r - i - (r + t / 2)) (by omega)
    have h2 : (t + 2 * r) / 2 + (t + 2 * r - i - (r + t / 2)) = t + 2 * r - i := by omega
    rw [h2, Nat.choose_symm (by omega : i ≤ t + 2 * r)] at h1
    have h3 : Real.exp (((t + 2 * r - i - (r + t / 2) : ℕ) : ℝ) ^ 2 * (1 / (L : ℝ) ^ 2)) ≤ 3 := by
      refine (Real.exp_le_exp.2 ?_).trans Real.exp_one_lt_three.le
      rw [mul_one_div, div_le_one hsq]
      have : ((t + 2 * r - i - (r + t / 2) : ℕ) : ℝ) ≤ L := by
        exact_mod_cast (by omega : t + 2 * r - i - (r + t / 2) ≤ L)
      gcongr
    have h4 : (0 : ℝ) ≤ (t + 2 * r).choose i := Nat.cast_nonneg _
    rw [div_le_iff₀ (by norm_num)]
    exact h1.trans (mul_le_mul_of_nonneg_left h3 h4)

theorem outer_window {n a s b : ℕ} (hn : a ≤ n) (θ : ℝ) (hθ0 : 0 ≤ θ)
    (hθ : 1 ≤ θ * ((((n - a) / 2 : ℕ) : ℝ) - ((s + b : ℕ) : ℝ))) (hb : n + 1 ≤ b * b) :
    (2 : ℝ) ^ (n - a) * Real.exp (-(((s + b : ℕ) : ℝ) ^ 2 * θ)) / 4 ≤
      (((initial n a)ᶜ.powerset.filter fun C => (n - a) / 2 + s ≤ C.card).card : ℝ) := by
  have hc : (initial n a)ᶜ.card = n - a := by
    rw [card_compl, card_initial hn, Fintype.card_fin]
  have hI : (Ico ((n - a) / 2 + s) ((n - a) / 2 + s + b)).card = b := by
    rw [Nat.card_Ico]
    omega
  have key := window_lower (initial n a)ᶜ (fun i => (n - a) / 2 + s ≤ i)
    (Ico ((n - a) / 2 + s) ((n - a) / 2 + s + b))
    (((n - a).choose ((n - a) / 2) : ℝ) * Real.exp (-(((s + b : ℕ) : ℝ) ^ 2 * θ))) ?_
  · rw [hI] at key
    refine le_trans ?_ key
    have h1 : (2 : ℝ) ^ (n - a) ≤ 4 * b * (n - a).choose ((n - a) / 2) := by
      exact_mod_cast middle_lower (N := n - a) (b := b) (by omega)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(((s + b : ℕ) : ℝ) ^ 2 * θ))).le
    linarith
  · intro i hi
    rw [mem_Ico] at hi
    refine ⟨hi.1, ?_⟩
    rw [hc]
    have h1 := ratio (n - a) (s + b) θ hθ0 hθ (i - (n - a) / 2) (by omega)
    rw [show (n - a) / 2 + (i - (n - a) / 2) = i by omega] at h1
    have h2 : ((i - (n - a) / 2 : ℕ) : ℝ) ≤ ((s + b : ℕ) : ℝ) := by
      exact_mod_cast (by omega : i - (n - a) / 2 ≤ s + b)
    have h3 : Real.exp (((i - (n - a) / 2 : ℕ) : ℝ) ^ 2 * θ) ≤
        Real.exp (((s + b : ℕ) : ℝ) ^ 2 * θ) := by
      refine Real.exp_le_exp.2 ?_
      gcongr
    have h4 : (0 : ℝ) ≤ (n - a).choose i := Nat.cast_nonneg _
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact h1.trans (mul_le_mul_of_nonneg_left h3 h4)

theorem criterion {n t k L r s b : ℕ} (ht : 2 ≤ t) (hn : t + 2 * r ≤ n) (hL : 1 ≤ L)
    (hr : L * L + L ≤ r) (hk : t + (n - t) / 2 ≤ k)
    (hs : k + L = r + t / 2 + (n - (t + 2 * r)) / 2 + s) (hb : n + 1 ≤ b * b)
    (θ : ℝ) (hθ0 : 0 ≤ θ)
    (hθ : 1 ≤ θ * ((((n - (t + 2 * r)) / 2 : ℕ) : ℝ) - ((s + b : ℕ) : ℝ)))
    (hfin : 6 * ((t : ℝ) - 1) < L * Real.exp (-(((s + b : ℕ) : ℝ) ^ 2 * θ))) :
    (upTo k (franklFamily n t ((n - t) / 2))).card < (upTo k (franklFamily n t r)).card := by
  refine compare (by omega) (by omega) hk ?_
  have h1 := half_identity hn (by omega : 1 ≤ t)
  have h2 := strip_upper t r hn
  have h3 := inner_window hn hL hr
  have h4 := outer_window (s := s) hn θ hθ0 hθ hb
  have h5 := card_split (initial n (t + 2 * r))
    (fun i => r + t / 2 < i + L ∧ i ≤ r + t / 2) (fun j => (n - (t + 2 * r)) / 2 + s ≤ j)
  have h6 : (univ.filter fun A : Finset (Fin n) =>
      (r + t / 2 < (A ∩ initial n (t + 2 * r)).card + L ∧
        (A ∩ initial n (t + 2 * r)).card ≤ r + t / 2) ∧
        (n - (t + 2 * r)) / 2 + s ≤ (A \ initial n (t + 2 * r)).card).card ≤
      (univ.filter fun A : Finset (Fin n) => k < A.card ∧ A ∉ franklFamily n t r).card := by
    refine card_le_card fun A hA => ?_
    simp only [mem_filter, mem_univ, true_and] at hA ⊢
    have h7 := card_inter_add_card_sdiff A (initial n (t + 2 * r))
    rw [mem_frankl]
    omega
  rw [h5] at h6
  have hC : (0 : ℝ) < (t + 2 * r).choose ((t + 2 * r) / 2) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self _ _)
  have hP : (0 : ℝ) < 2 ^ (n - (t + 2 * r)) := by positivity
  have h2' : ((univ.filter fun A : Finset (Fin n) => r < (A ∩ initial n (t + 2 * r)).card ∧
      (A ∩ initial n (t + 2 * r)).card < t + r).card : ℝ) ≤
      ((t : ℝ) - 1) * (t + 2 * r).choose ((t + 2 * r) / 2) * 2 ^ (n - (t + 2 * r)) := by
    have := (Nat.cast_le (α := ℝ)).2 h2
    push_cast [Nat.cast_sub (by omega : 1 ≤ t)] at this
    exact this
  have h6' := (Nat.cast_le (α := ℝ)).2 h6
  push_cast at h6'
  have h8 := mul_le_mul h3 h4 (by positivity) (Nat.cast_nonneg _)
  have h9 := mul_lt_mul_of_pos_right hfin (mul_pos hC hP)
  have h10 : (univ.filter fun A : Finset (Fin n) => r < (A ∩ initial n (t + 2 * r)).card ∧
      (A ∩ initial n (t + 2 * r)).card < t + r).card <
      2 * (univ.filter fun A : Finset (Fin n) => k < A.card ∧ A ∉ franklFamily n t r).card := by
    have : ((univ.filter fun A : Finset (Fin n) => r < (A ∩ initial n (t + 2 * r)).card ∧
        (A ∩ initial n (t + 2 * r)).card < t + r).card : ℝ) <
        2 * ((univ.filter fun A : Finset (Fin n) => k < A.card ∧ A ∉ franklFamily n t r).card : ℝ) := by
      nlinarith
    exact_mod_cast this
  omega

theorem pick {v β γ ε T : ℝ} (hv : 1 ≤ v) (hγ : 0 < γ) (hγβ : γ < β) (hβ : β < 1 / 2)
    (hε : 0 < ε) (h2 : T + 1 < v ^ (β - γ)) (h3 : 1 / ε ≤ v ^ (1 - 2 * β)) :
    ∃ L : ℕ, 1 ≤ L ∧ (L : ℝ) ≤ √v ∧ (L : ℝ) * L + L ≤ 2 * (ε * v) ∧ T < L * v ^ (-γ) := by
  have hv0 : 0 < v := by linarith
  have hb1 : 1 ≤ v ^ β := Real.one_le_rpow hv (by linarith)
  have hL1 : (⌊v ^ β⌋₊ : ℝ) ≤ v ^ β := Nat.floor_le (by linarith)
  have hL2 : v ^ β < ⌊v ^ β⌋₊ + 1 := Nat.lt_floor_add_one _
  have hL3 : 1 ≤ ⌊v ^ β⌋₊ := (Nat.one_le_floor_iff _).2 hb1
  have hL4 : (1 : ℝ) ≤ ⌊v ^ β⌋₊ := by exact_mod_cast hL3
  refine ⟨⌊v ^ β⌋₊, hL3, hL1.trans ?_, ?_, ?_⟩
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hv hβ.le
  · have h4 : v ^ β * v ^ β * v ^ (1 - 2 * β) = v := by
      rw [← Real.rpow_add hv0, ← Real.rpow_add hv0,
        show β + β + (1 - 2 * β) = 1 by ring, Real.rpow_one]
    rw [div_le_iff₀ hε] at h3
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ v ^ β * v ^ β by positivity)
    have h6 : v ^ β * v ^ β * (v ^ (1 - 2 * β) * ε) = ε * v := by
      rw [← mul_assoc, h4, mul_comm]
    have h7 := mul_le_mul hL1 hL1 (by linarith) (by linarith)
    have h8 := mul_le_mul_of_nonneg_left hL4 (show (0 : ℝ) ≤ ⌊v ^ β⌋₊ by linarith)
    linarith
  · have h4 : v ^ (-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv (by linarith)
    have h5 : (v ^ β - 1) * v ^ (-γ) = v ^ (β - γ) - v ^ (-γ) := by
      rw [sub_mul, one_mul, ← Real.rpow_add hv0, ← sub_eq_add_neg]
    have h6 : (v ^ β - 1) * v ^ (-γ) ≤ ⌊v ^ β⌋₊ * v ^ (-γ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hv0 _).le
    linarith

theorem root_log {v d δ ε T : ℝ} (hv : 1 ≤ v) (hd : 0 < d) (hδ : 0 < δ) (hε : 0 < ε)
    (h1 : (T / δ) ^ 2 ≤ Real.log v) (h2 : Real.log v ≤ (ε / d) ^ 2 * v) :
    d * √(v * Real.log v) ≤ ε * v ∧ T * √v ≤ δ * √(v * Real.log v) := by
  have hv0 : 0 < v := by linarith
  constructor
  · have h3 : v * Real.log v ≤ (ε / d * v) ^ 2 :=
      (mul_le_mul_of_nonneg_left h2 hv0.le).trans_eq (by ring)
    have h4 : √(v * Real.log v) ≤ ε / d * v := Real.sqrt_le_iff.2 ⟨by positivity, h3⟩
    calc d * √(v * Real.log v) ≤ d * (ε / d * v) := mul_le_mul_of_nonneg_left h4 hd.le
      _ = ε * v := by field_simp
  · have h3 : T / δ ≤ √(Real.log v) := Real.le_sqrt_of_sq_le h1
    rw [div_le_iff₀ hδ] at h3
    rw [Real.sqrt_mul hv0.le]
    calc T * √v ≤ √(Real.log v) * δ * √v := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
      _ = _ := by ring

theorem growth (t : ℕ) (c : ℝ) (hc0 : 0 < c) (hc : c < 1 / 2) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ L : ℕ, 1 ≤ L ∧ t + 2 * (L * L + L) ≤ n ∧
      ∀ s : ℕ, (s : ℝ) ≤ c * √(n * Real.log n) + L + t / 2 + 1 →
        ∃ θ : ℝ, 0 ≤ θ ∧
          1 ≤ θ * ((((n - (t + 2 * (L * L + L))) / 2 : ℕ) : ℝ) - ((s + (n.sqrt + 1) : ℕ) : ℝ)) ∧
          6 * ((t : ℝ) - 1) < L * Real.exp (-(((s + (n.sqrt + 1) : ℕ) : ℝ) ^ 2 * θ)) := by
  obtain ⟨d, hcd, hd⟩ := exists_between hc
  have hd0 : 0 < d := hc0.trans hcd
  have hd2 : 2 * d ^ 2 < 1 / 2 := by nlinarith
  obtain ⟨γ, hγ1, hγ2⟩ := exists_between hd2
  obtain ⟨β, hβ1, hβ2⟩ := exists_between hγ2
  have hγ0 : 0 < γ := lt_of_le_of_lt (by positivity) hγ1
  have hβ0 : 0 < β := hγ0.trans hβ1
  set κ := d ^ 2 / γ with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ < 1 / 2 := by
    rw [hκ, div_lt_iff₀ hγ0]
    linarith
  set ε := (1 / 2 - κ) / 8 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have E1 := Real.tendsto_log_atTop.eventually_ge_atTop (((t + 7 : ℝ) / (d - c)) ^ 2)
  have E2 := (tendsto_rpow_atTop (show 0 < β - γ by linarith)).eventually_gt_atTop
    (6 * (t : ℝ) + 1)
  have E3 := (tendsto_rpow_atTop (show 0 < 1 - 2 * β by linarith)).eventually_ge_atTop (1 / ε)
  have E4 := Real.isLittleO_log_id_atTop.bound (show 0 < (ε / d) ^ 2 by positivity)
  have E5 := Filter.eventually_ge_atTop ((t + 2 : ℝ) / ε)
  have E6 := Filter.eventually_ge_atTop (1 : ℝ)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    (E1.and (E2.and (E3.and (E4.and (E5.and E6))))))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hn₀ n hn
  generalize hv : (n : ℝ) = v at *
  have hv0 : 0 < v := by linarith
  have hl0 : 0 ≤ Real.log v := Real.log_nonneg e6
  simp only [Real.norm_eq_abs, id, abs_of_nonneg hl0, abs_of_pos hv0] at e4
  have hsv : 1 ≤ √v := Real.one_le_sqrt.2 e6
  obtain ⟨L, hL3, hvb1, hLL, hLv⟩ := pick e6 hγ0 hβ1 hβ2 hε0 e2 e3
  obtain ⟨hW1, hW2⟩ := root_log e6 hd0 (by linarith : 0 < d - c) hε0 e1 e4
  have ht5 : (t : ℝ) + 2 ≤ ε * v := by
    rw [div_le_iff₀ hε0] at e5
    linarith
  have hεv : ε * v = v / 2 / 8 - κ * v / 8 := by rw [hε]; ring
  have hκv : 0 < κ * v := by positivity
  have hfit : t + 2 * (L * L + L) ≤ n := by
    have : ((t + 2 * (L * L + L) : ℕ) : ℝ) ≤ n := by
      push_cast
      rw [hv]
      linarith
    exact_mod_cast this
  refine ⟨L, hL3, hfit, fun s hs => ?_⟩
  have hx : ((s + (n.sqrt + 1) : ℕ) : ℝ) ≤ d * √(v * Real.log v) := by
    have h1 : (n.sqrt : ℝ) ≤ √v := hv ▸ Real.nat_sqrt_le_real_sqrt
    push_cast
    have h2 := mul_le_mul_of_nonneg_left hsv (Nat.cast_nonneg (α := ℝ) t)
    linarith
  have hh : v / 2 - (t + 2) / 2 - 2 * (ε * v) ≤ (((n - (t + 2 * (L * L + L))) / 2 : ℕ) : ℝ) := by
    have h1 : n ≤ 2 * ((n - (t + 2 * (L * L + L))) / 2) + 1 + (t + 2 * (L * L + L)) := by omega
    have h2 := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at h2 ⊢
    rw [hv] at h2
    linarith
  have hx0 : (0 : ℝ) ≤ ((s + (n.sqrt + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  generalize ((s + (n.sqrt + 1) : ℕ) : ℝ) = x at *
  generalize (((n - (t + 2 * (L * L + L))) / 2 : ℕ) : ℝ) = h at *
  have hκv1 : κ * v < 1 / 2 * v := mul_lt_mul_of_pos_right hκ1 hv0
  have hgap : κ * v ≤ h - x := by linarith
  have hgap0 : 0 < h - x := hκv.trans_le hgap
  refine ⟨1 / (h - x), by positivity, (one_div_mul_cancel hgap0.ne').ge, ?_⟩
  have hexp : x ^ 2 * (1 / (h - x)) ≤ γ * Real.log v := by
    rw [mul_one_div, div_le_iff₀ hgap0]
    calc x ^ 2 ≤ (d * √(v * Real.log v)) ^ 2 := by gcongr
      _ = d ^ 2 * (v * Real.log v) := by rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ = γ * Real.log v * (κ * v) := by rw [hκ]; field_simp
      _ ≤ γ * Real.log v * (h - x) := mul_le_mul_of_nonneg_left hgap (by positivity)
  have hpow : v ^ (-γ) ≤ Real.exp (-(x ^ 2 * (1 / (h - x)))) := by
    rw [Real.rpow_def_of_pos hv0]
    exact Real.exp_le_exp.2 (by linarith)
  have h1 : (L : ℝ) * v ^ (-γ) ≤ L * Real.exp (-(x ^ 2 * (1 / (h - x)))) :=
    mul_le_mul_of_nonneg_left hpow (by linarith)
  linarith

theorem truncated_threshold (t : ℕ) (ht : 2 ≤ t) (c : ℝ) (hc0 : 0 < c) (hc : c < 1 / 2) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ k : ℕ, t ≤ k →
      (k : ℝ) ≤ ((n : ℝ) + t) / 2 + c * √(n * Real.log n) →
      ∃ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card ≤ k) ∧ PairwiseMeet t F ∧
        (upTo k (franklFamily n t ((n - t) / 2))).card < F.card := by
  obtain ⟨n₀, hn₀⟩ := growth t c hc0 hc
  refine ⟨n₀, fun n hn k hk hkc => ?_⟩
  obtain ⟨L, hL, hfit, hgrow⟩ := hn₀ n hn
  by_cases hq : t + (n - t) / 2 ≤ k
  · refine ⟨upTo k (franklFamily n t (L * L + L)), fun A hA => (mem_filter.1 hA).2,
      fun A hA B hB => frankl_meet hfit A (mem_filter.1 hA).1 B (mem_filter.1 hB).1, ?_⟩
    generalize hr : L * L + L = r at *
    obtain ⟨s, hs⟩ : ∃ s, k + L = r + t / 2 + (n - (t + 2 * r)) / 2 + s :=
      Nat.exists_eq_add_of_le (by omega)
    have hsR : (s : ℝ) ≤ c * √(n * Real.log n) + L + t / 2 + 1 := by
      have h1 : 2 * s + 2 * r + t + (n - (t + 2 * r)) ≤ 2 * k + 2 * L + 2 := by omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast [Nat.cast_sub hfit] at h2
      linarith
    obtain ⟨θ, hθ0, hθ, hfin⟩ := hgrow s hsR
    exact criterion ht hfit hL hr.le hq hs (Nat.lt_succ_sqrt n) θ hθ0 hθ hfin
  · refine ⟨{initial n t}, ?_, ?_, ?_⟩
    · intro A hA
      rw [mem_singleton.1 hA, card_initial (by omega)]
      exact hk
    · intro A hA B hB
      rw [mem_singleton.1 hA, mem_singleton.1 hB, inter_self, card_initial (by omega)]
    · have h1 : upTo k (franklFamily n t ((n - t) / 2)) = ∅ := by
        refine filter_eq_empty_iff.2 fun A hA => ?_
        have h2 := (mem_frankl A).1 hA
        have h3 := card_le_card
          (inter_subset_left : A ∩ initial n (t + 2 * ((n - t) / 2)) ⊆ A)
        omega
      simp [h1]

end Erdos83.TruncatedThreshold
