import Mathlib

universe u

namespace Erdos112.FourFifthsUpperBound

open Finset

def Arrows (n m N : ℕ) : Prop :=
  ∀ A : Fin N → Fin N → Prop,
    (∃ S : Finset (Fin N), S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ A u v) ∨
    (∃ f : Fin m → Fin N, Function.Injective f ∧ ∀ i j, i < j → A (f i) (f j))

noncomputable def k (n m : ℕ) : ℕ := sInf {N | Arrows n m N}

section Local

variable {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev Ind (S : Finset V) : Prop := ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

lemma sum_powerset_sub (Y : Finset V) :
    ∀ t : ℝ, ∑ J ∈ Y.powerset, (t - 2 * (J.card : ℝ)) = 2 ^ Y.card * (t - Y.card) := by
  induction Y using Finset.induction_on with
  | empty => intro t; simp
  | insert a Y ha ih =>
    intro t
    rw [Finset.sum_powerset_insert ha, ih t]
    have h : ∑ J ∈ Y.powerset, (t - 2 * ((insert a J).card : ℝ)) =
        ∑ J ∈ Y.powerset, ((t - 2) - 2 * (J.card : ℝ)) := by
      refine Finset.sum_congr rfl fun J hJ => ?_
      have : a ∉ J := fun h => ha (Finset.mem_powerset.mp hJ h)
      rw [Finset.card_insert_of_notMem this]
      push_cast
      ring
    rw [h, ih (t - 2), Finset.card_insert_of_notMem ha]
    push_cast
    ring

lemma split_sum {A B : Finset V} (hd : Disjoint A B) (hA : Ind G A) (hB : Ind G B) (K : ℝ) :
    ∑ J ∈ (A ∪ B).powerset with Ind G J, (K - 2 * (J.card : ℝ)) =
      ∑ T ∈ B.powerset, 2 ^ (A.filter fun a => ∀ b ∈ T, ¬ G.Adj a b).card *
        (K - 2 * (T.card : ℝ) - ((A.filter fun a => ∀ b ∈ T, ¬ G.Adj a b).card : ℝ)) := by
  have h : ∀ T ∈ B.powerset, 2 ^ (A.filter fun a => ∀ b ∈ T, ¬ G.Adj a b).card *
        (K - 2 * (T.card : ℝ) - ((A.filter fun a => ∀ b ∈ T, ¬ G.Adj a b).card : ℝ)) =
      ∑ J ∈ (A.filter fun a => ∀ b ∈ T, ¬ G.Adj a b).powerset,
        ((K - 2 * (T.card : ℝ)) - 2 * (J.card : ℝ)) := fun T _ =>
    (sum_powerset_sub _ _).symm
  rw [Finset.sum_congr rfl h, Finset.sum_sigma']
  have hdis : ∀ a ∈ A, a ∉ B := fun a ha hb => Finset.disjoint_left.mp hd ha hb
  refine Finset.sum_bij' (fun J _ => (⟨J ∩ B, J ∩ A⟩ : Σ _ : Finset V, Finset V))
    (fun p _ => p.2 ∪ p.1) ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
    simp only [Finset.mem_sigma, Finset.mem_powerset]
    refine ⟨Finset.inter_subset_right, fun a ha => ?_⟩
    rw [Finset.mem_inter] at ha
    exact Finset.mem_filter.mpr
      ⟨ha.2, fun b hb => hJ.2 a ha.1 b (Finset.mem_inter.mp hb).1⟩
  · rintro ⟨T, J⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
    obtain ⟨hT, hJ⟩ := hp
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.union_subset_union (hJ.trans (Finset.filter_subset _ _)) hT, ?_⟩
    intro u hu v hv
    rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
    · exact hA u (Finset.mem_filter.mp (hJ hu)).1 v (Finset.mem_filter.mp (hJ hv)).1
    · exact (Finset.mem_filter.mp (hJ hu)).2 v hv
    · exact fun h => (Finset.mem_filter.mp (hJ hv)).2 u hu h.symm
    · exact hB u (hT hu) v (hT hv)
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
    ext a
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases Finset.mem_union.mp (hJ.1 h) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  · rintro ⟨T, J⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
    obtain ⟨hT, hJ⟩ := hp
    have hJA : J ⊆ A := hJ.trans (Finset.filter_subset _ _)
    have e1 : (J ∪ T) ∩ B = T := by
      ext a
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨h | h, hb⟩
        · exact absurd hb (hdis a (hJA h))
        · exact h
      · exact fun h => ⟨Or.inr h, hT h⟩
    have e2 : (J ∪ T) ∩ A = J := by
      ext a
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨h | h, hb⟩
        · exact h
        · exact absurd (hT h) (hdis a hb)
      · exact fun h => ⟨Or.inl h, hJA h⟩
    simp only [e1, e2]
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
    have e : J = (J ∩ B) ∪ (J ∩ A) := by
      rw [← Finset.inter_union_distrib_left, Finset.union_comm B A]
      exact (Finset.inter_eq_left.mpr hJ.1).symm
    have hc : J.card = (J ∩ B).card + (J ∩ A).card := by
      conv_lhs => rw [e]
      refine Finset.card_union_of_disjoint ?_
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact hdis a (Finset.mem_inter.mp h2).2 (Finset.mem_inter.mp h1).2
    simp only
    rw [hc]
    push_cast
    ring

lemma term_five (j y : ℕ) :
    (2 : ℝ) ^ y * (5 - 2 * (j : ℝ) - y) ≤
      5 - 2 * (j : ℝ) + ((if j = 0 then 11 else 0) + (if j = 1 then 1 else 0)) := by
  have h1 : (1 : ℝ) ≤ 2 ^ y := one_le_pow₀ (by norm_num)
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  rcases Nat.lt_or_ge j 3 with hj | hj
  · rcases Nat.lt_or_ge y 5 with hy | hy
    · interval_cases j <;> interval_cases y <;> norm_num
    · have hy' : (5 : ℝ) ≤ y := by exact_mod_cast hy
      have hle : (2 : ℝ) ^ y * (5 - 2 * (j : ℝ) - y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by
          have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          linarith)
      refine hle.trans ?_
      interval_cases j <;> norm_num
  · have hj' : (3 : ℝ) ≤ j := by exact_mod_cast hj
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    nlinarith

lemma final_five (b : ℕ) : (2 : ℝ) ^ b * (5 - b) + (11 + b) ≤ 31 := by
  rcases Nat.lt_or_ge b 6 with hb | hb
  · interval_cases b <;> norm_num
  · have h1 : ((b : ℝ) + 1) ≤ 2 ^ b := by exact_mod_cast Nat.lt_two_pow_self (n := b)
    have hb' : (6 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith

lemma local_five {A B : Finset V} (hd : Disjoint A B) (hA : Ind G A) (hB : Ind G B) :
    ∑ J ∈ (A ∪ B).powerset with Ind G J, ((5 : ℝ) - 2 * (J.card : ℝ)) ≤ 31 := by
  rw [split_sum G hd hA hB]
  refine (Finset.sum_le_sum fun T _ => term_five T.card _).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_powerset_sub]
  have h0 : ∑ T ∈ B.powerset, (if T.card = 0 then (11 : ℝ) else 0) = 11 := by
    rw [Finset.sum_eq_single (∅ : Finset V)]
    · simp
    · intro T _ hT
      simp [hT]
    · simp
  have h1 : ∑ T ∈ B.powerset, (if T.card = 1 then (1 : ℝ) else 0) = B.card := by
    rw [Finset.sum_boole, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
    simp
  rw [h0, h1]
  exact final_five _

end Local

section Global

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma fiber_nonneg {K c : ℝ}
    (hloc : ∀ A B : Finset V, Disjoint A B → Ind G A → Ind G B →
      ∑ J ∈ (A ∪ B).powerset with Ind G J, (K - 2 * (J.card : ℝ)) ≤ c)
    (v : V) {A B : Finset V} (hd : Disjoint A B) (hA : Ind G A) (hB : Ind G B)
    (hN : ∀ u, G.Adj v u ↔ u ∈ A ∪ B) (S : Finset V) :
    0 ≤ ∑ W ∈ ((univ : Finset (Finset V)).filter (Ind G)) with W \ insert v (A ∪ B) = S,
      ((K + c) * (if v ∈ W then 1 else 0) + 2 * ((W ∩ (A ∪ B)).card : ℝ) - K) := by
  rcases (((univ : Finset (Finset V)).filter (Ind G)).filter
    (fun W => W \ insert v (A ∪ B) = S)).eq_empty_or_nonempty with he | ⟨W₀, hW₀⟩
  · rw [he]
    simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW₀
  obtain ⟨hWi, hWS⟩ := hW₀
  have hvN : v ∉ A ∪ B := fun h => G.loopless.irrefl v ((hN v).mpr h)
  have hSi : Ind G S := by
    intro a ha b hb
    rw [← hWS] at ha hb
    exact hWi a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1
  have hSd : ∀ a ∈ S, a ≠ v ∧ a ∉ A ∪ B := by
    intro a ha
    rw [← hWS, Finset.mem_sdiff, Finset.mem_insert, not_or] at ha
    exact ha.2
  let P : V → Prop := fun a => ∀ s ∈ S, ¬ G.Adj a s
  let X : Finset V := A.filter P ∪ B.filter P
  have hXN : X ⊆ A ∪ B :=
    Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hXP : ∀ a ∈ X, P a := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h <;> exact (Finset.mem_filter.mp h).2
  have hfib : ((univ : Finset (Finset V)).filter (Ind G)).filter
      (fun W => W \ insert v (A ∪ B) = S) =
      insert (insert v S) ((X.powerset.filter (Ind G)).image (fun J => S ∪ J)) := by
    ext W
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨hW, hWs⟩
      have hmem : ∀ a ∈ W, a ∈ S ∨ a = v ∨ a ∈ A ∪ B := by
        intro a ha
        by_cases h : a ∈ insert v (A ∪ B)
        · exact Or.inr (Finset.mem_insert.mp h)
        · left
          rw [← hWs]
          exact Finset.mem_sdiff.mpr ⟨ha, h⟩
      have hSW : S ⊆ W := by
        rw [← hWs]
        exact Finset.sdiff_subset
      by_cases hv : v ∈ W
      · left
        ext a
        rw [Finset.mem_insert]
        constructor
        · intro ha
          rcases hmem a ha with h | h | h
          · exact Or.inr h
          · exact Or.inl h
          · exact absurd ((hN a).mpr h) (hW v hv a ha)
        · rintro (h | h)
          · exact h ▸ hv
          · exact hSW h
      · right
        refine ⟨W ∩ (A ∪ B), ⟨?_, ?_⟩, ?_⟩
        · intro a ha
          rw [Finset.mem_inter] at ha
          have hp : P a := fun s hs => hW a ha.1 s (hSW hs)
          rcases Finset.mem_union.mp ha.2 with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, hp⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, hp⟩)
        · intro a ha b hb
          exact hW a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
        · ext a
          rw [Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro (h | h)
            · exact hSW h
            · exact h.1
          · intro ha
            rcases hmem a ha with h | h | h
            · exact Or.inl h
            · exact absurd (h ▸ ha) hv
            · exact Or.inr ⟨ha, h⟩
    · rintro (rfl | ⟨J, ⟨hJX, hJi⟩, rfl⟩)
      · constructor
        · intro a ha b hb
          rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact G.loopless.irrefl _
          · exact fun h => (hSd b hb').2 ((hN b).mp h)
          · exact fun h => (hSd a ha').2 ((hN a).mp h.symm)
          · exact hSi a ha' b hb'
        · ext a
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, not_or]
          constructor
          · rintro ⟨h | h, h1, h2⟩
            · exact absurd h h1
            · exact h
          · exact fun h => ⟨Or.inr h, hSd a h⟩
      · constructor
        · intro a ha b hb
          rcases Finset.mem_union.mp ha with ha' | ha' <;>
            rcases Finset.mem_union.mp hb with hb' | hb'
          · exact hSi a ha' b hb'
          · exact fun h => hXP b (hJX hb') a ha' h.symm
          · exact hXP a (hJX ha') b hb'
          · exact hJi a ha' b hb'
        · ext a
          rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, not_or]
          constructor
          · rintro ⟨h | h, _, h2⟩
            · exact h
            · exact absurd (hXN (hJX h)) h2
          · exact fun h => ⟨Or.inl h, hSd a h⟩
  have hvS : v ∉ S := fun h => (hSd v h).1 rfl
  have hnot : insert v S ∉ (X.powerset.filter (Ind G)).image (fun J => S ∪ J) := by
    intro h
    obtain ⟨J, hJ, he⟩ := Finset.mem_image.mp h
    have hv : v ∈ S ∪ J := by
      rw [he]
      exact Finset.mem_insert_self _ _
    rcases Finset.mem_union.mp hv with h | h
    · exact hvS h
    · exact hvN (hXN (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1 h))
  have hSN : S ∩ (A ∪ B) = ∅ := by
    ext a
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    exact fun ha => (hSd a ha).2
  rw [hfib, Finset.sum_insert hnot, Finset.sum_image]
  · have e1 : (insert v S) ∩ (A ∪ B) = ∅ := by
      rw [Finset.insert_inter_of_notMem hvN, hSN]
    have e2 : ∀ J ∈ X.powerset.filter (Ind G),
        ((K + c) * (if v ∈ S ∪ J then 1 else 0) + 2 * (((S ∪ J) ∩ (A ∪ B)).card : ℝ) - K) =
          -(K - 2 * (J.card : ℝ)) := by
      intro J hJ
      have hJX := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
      have hv : v ∉ S ∪ J := by
        rw [Finset.mem_union, not_or]
        exact ⟨hvS, fun h => hvN (hXN (hJX h))⟩
      have hi : (S ∪ J) ∩ (A ∪ B) = J := by
        rw [Finset.union_inter_distrib_right, hSN, Finset.empty_union]
        exact Finset.inter_eq_left.mpr (hJX.trans hXN)
      rw [ite_eq_right hv, hi]
      ring
    rw [Finset.sum_congr rfl e2, Finset.sum_neg_distrib, e1,
      ite_eq_left (Finset.mem_insert_self v S)]
    have h := hloc (A.filter P) (B.filter P)
      (Finset.disjoint_filter_filter hd)
      (fun a ha b hb => hA a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
      (fun a ha b hb => hB a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
    simp only [Finset.card_empty, Nat.cast_zero, mul_one, mul_zero, add_zero]
    linarith
  · intro J hJ J' hJ' he
    have hJX := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
    have hJX' := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ').1
    have hi : ∀ J ⊆ X, (S ∪ J) ∩ (A ∪ B) = J := by
      intro J hJX
      rw [Finset.union_inter_distrib_right, hSN, Finset.empty_union]
      exact Finset.inter_eq_left.mpr (hJX.trans hXN)
    rw [← hi J hJX, ← hi J' hJX']
    exact congrArg (fun Z => Z ∩ (A ∪ B)) he

lemma global_bound {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (x : ℕ)
    (hloc : ∀ A B : Finset V, Disjoint A B → Ind G A → Ind G B →
      ∑ J ∈ (A ∪ B).powerset with Ind G J, (K - 2 * (J.card : ℝ)) ≤ c)
    (hα : ∀ S : Finset V, Ind G S → S.card ≤ x)
    (hN : ∀ v, ∃ A B : Finset V, Disjoint A B ∧ Ind G A ∧ Ind G B ∧
      ∀ u, G.Adj v u ↔ u ∈ A ∪ B) :
    K * (Fintype.card V : ℝ) ≤ x * (K + c + 4 * x) := by
  let I := (univ : Finset (Finset V)).filter (Ind G)
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hdeg : ∀ v, ((univ.filter (G.Adj v)).card : ℝ) ≤ 2 * x := by
    intro v
    obtain ⟨A, B, _, hA, hB, h⟩ := hN v
    have e : univ.filter (G.Adj v) = A ∪ B := by
      ext u
      simp [h u]
    rw [e]
    have := Finset.card_union_le A B
    have h1 := hα A hA
    have h2 := hα B hB
    exact_mod_cast (by omega : (A ∪ B).card ≤ 2 * x)
  have hv : ∀ v, 0 ≤ ∑ W ∈ I, ((K + c) * (if v ∈ W then 1 else 0) +
      2 * ((W ∩ univ.filter (G.Adj v)).card : ℝ) - K) := by
    intro v
    obtain ⟨A, B, hd, hA, hB, h⟩ := hN v
    have e : univ.filter (G.Adj v) = A ∪ B := by
      ext u
      simp [h u]
    rw [e, ← Finset.sum_fiberwise I (fun W => W \ insert v (A ∪ B))]
    exact Finset.sum_nonneg fun S _ => fiber_nonneg G hloc v hd hA hB h S
  have hsum := Finset.sum_nonneg fun v (_ : v ∈ (univ : Finset V)) => hv v
  rw [Finset.sum_comm] at hsum
  have hW : ∀ W ∈ I, ∑ v, ((K + c) * (if v ∈ W then 1 else 0) +
      2 * ((W ∩ univ.filter (G.Adj v)).card : ℝ) - K) ≤
      x * (K + c + 4 * x) - K * (Fintype.card V : ℝ) := by
    intro W hW
    have hWx : (W.card : ℝ) ≤ x := by exact_mod_cast hα W (Finset.mem_filter.mp hW).2
    have hcount : ∑ v, ((W ∩ univ.filter (G.Adj v)).card : ℝ) ≤ W.card * (2 * x) := by
      have h1 : ∀ v, ((W ∩ univ.filter (G.Adj v)).card : ℝ) =
          ∑ w ∈ W, if G.Adj v w then (1 : ℝ) else 0 := by
        intro v
        rw [Finset.sum_boole]
        congr 2
        ext u
        simp
      rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
      calc ∑ w ∈ W, ∑ v, (if G.Adj v w then (1 : ℝ) else 0) ≤ ∑ w ∈ W, 2 * (x : ℝ) := by
            refine Finset.sum_le_sum fun w _ => ?_
            rw [Finset.sum_boole]
            refine le_trans (le_of_eq ?_) (hdeg w)
            congr 2
            ext u
            simp [G.adj_comm]
        _ = W.card * (2 * x) := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Finset.sum_boole]
    have e : (univ.filter fun v => v ∈ W) = W := by
      ext u
      simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hWx (by positivity : (0 : ℝ) ≤ K + c + 4 * x)]
  have htot := hsum.trans (Finset.sum_le_sum hW)
  rw [Finset.sum_const, nsmul_eq_mul] at htot
  have hne : (0 : ℝ) < (I.card : ℝ) := by
    have : (∅ : Finset V) ∈ I := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun u hu => absurd hu (Finset.notMem_empty u)⟩
    exact_mod_cast Finset.card_pos.mpr ⟨_, this⟩
  have := nonneg_of_mul_nonneg_right htot hne
  linarith

end Global

section Local

variable {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma term_K (K j y : ℕ) :
    (2 : ℝ) ^ y * ((K : ℝ) - 2 * (j : ℝ) - y) ≤ 2 ^ K / 2 * (1 / 4) ^ j := by
  have hpos : (0 : ℝ) ≤ 2 ^ K / 2 * (1 / 4) ^ j := by positivity
  rcases Nat.lt_or_ge (2 * j + y) K with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h1 : ((t : ℝ) + 1) ≤ 2 ^ t := by exact_mod_cast Nat.lt_two_pow_self (n := t)
    have e1 : (((2 * j + y + t + 1 : ℕ) : ℝ) - 2 * (j : ℝ) - y) = t + 1 := by
      push_cast
      ring
    have e2 : (2 : ℝ) ^ (2 * j + y + t + 1) / 2 * (1 / 4) ^ j = 2 ^ y * 2 ^ t := by
      have h4 : (2 : ℝ) ^ (2 * j) * (1 / 4) ^ j = 1 := by
        rw [pow_mul, ← mul_pow]
        norm_num
      calc (2 : ℝ) ^ (2 * j + y + t + 1) / 2 * (1 / 4) ^ j
          = (2 ^ (2 * j) * (1 / 4) ^ j) * (2 ^ y * 2 ^ t) := by
            rw [pow_add, pow_add, pow_add]
            ring
        _ = 2 ^ y * 2 ^ t := by rw [h4, one_mul]
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · refine le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_) hpos
    have : (K : ℝ) ≤ 2 * (j : ℝ) + y := by exact_mod_cast h
    linarith

lemma sqrt_pow_sq (K : ℕ) : (√(125 / 16 : ℝ) ^ K) ^ 2 = (125 / 16) ^ K := by
  rw [← pow_mul, mul_comm K 2, pow_mul, Real.sq_sqrt (by norm_num)]

lemma small_side {K b : ℕ} (h : 2 * b ≤ 3 * K) :
    (2 : ℝ) ^ K * (5 / 4) ^ b ≤ √(125 / 16 : ℝ) ^ K := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)]
  rw [sqrt_pow_sq, mul_pow, ← pow_mul, ← pow_mul]
  have h1 : ((5 : ℝ) / 4) ^ (b * 2) ≤ (5 / 4) ^ (3 * K) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc (2 : ℝ) ^ (K * 2) * (5 / 4) ^ (b * 2) ≤ 2 ^ (K * 2) * (5 / 4) ^ (3 * K) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (125 / 16) ^ K := by
        rw [mul_comm K 2, pow_mul, pow_mul, ← mul_pow]
        norm_num

lemma large_side {K a : ℕ} (h : 3 * K ≤ 2 * a) : (2 : ℝ) ^ K ≤ (8 / 5) ^ a := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)]
  rw [← pow_mul, ← pow_mul]
  calc (2 : ℝ) ^ (K * 2) = 4 ^ K := by
        rw [mul_comm, pow_mul]
        norm_num
    _ ≤ ((8 / 5) ^ 3) ^ K := pow_le_pow_left₀ (by norm_num) (by norm_num) K
    _ = (8 / 5) ^ (3 * K) := by rw [pow_mul]
    _ ≤ (8 / 5) ^ (a * 2) := pow_le_pow_right₀ (by norm_num) (by omega)

omit [DecidableEq V] in
lemma sum_quarter (B : Finset V) :
    ∑ T ∈ B.powerset, ((1 : ℝ) / 4) ^ T.card = (5 / 4) ^ B.card := by
  have h := Finset.sum_pow_mul_eq_add_pow ((1 : ℝ) / 4) 1 B
  simp only [one_pow, mul_one] at h
  rw [h]
  norm_num

lemma local_K_aux {K : ℕ} (hK : 1 ≤ K) {A B : Finset V} (hd : Disjoint A B) (hA : Ind G A)
    (hB : Ind G B) (hab : B.card ≤ A.card) :
    ∑ J ∈ (A ∪ B).powerset with Ind G J, ((K : ℝ) - 2 * (J.card : ℝ)) ≤
      √(125 / 16 : ℝ) ^ K / 2 := by
  rw [split_sum G hd hA hB]
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  rcases Nat.lt_or_ge (2 * A.card) (3 * K) with h | h
  · refine (Finset.sum_le_sum fun T _ => term_K K T.card _).trans ?_
    rw [← Finset.mul_sum, sum_quarter]
    have := small_side (K := K) (b := B.card) (by omega)
    linarith
  · have hterm : ∀ T ∈ B.powerset, (2 : ℝ) ^ (A.filter fun a => ∀ b ∈ T, ¬ G.Adj a b).card *
        ((K : ℝ) - 2 * (T.card : ℝ) - ((A.filter fun a => ∀ b ∈ T, ¬ G.Adj a b).card : ℝ)) ≤
        2 ^ K / 2 * (1 / 4) ^ T.card +
          (if T = ∅ then (2 : ℝ) ^ A.card * ((K : ℝ) - A.card) else 0) := by
      intro T _
      by_cases hT : T = ∅
      · subst hT
        have e : (A.filter fun a => ∀ b ∈ (∅ : Finset V), ¬ G.Adj a b) = A := by simp
        rw [e, ite_eq_left rfl]
        have : (0 : ℝ) ≤ 2 ^ K / 2 * (1 / 4) ^ (∅ : Finset V).card := by positivity
        simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero] at this ⊢
        linarith
      · rw [ite_eq_right hT, add_zero]
        exact term_K K T.card _
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_quarter, Finset.sum_ite_eq' ,
      ite_eq_left (Finset.empty_mem_powerset B)]
    have h1 := large_side h
    have h2 : ((5 : ℝ) / 4) ^ B.card ≤ (5 / 4) ^ A.card :=
      pow_le_pow_right₀ (by norm_num) hab
    have h3 : (2 : ℝ) ^ K * (5 / 4) ^ A.card ≤ 2 ^ A.card := by
      calc (2 : ℝ) ^ K * (5 / 4) ^ A.card ≤ (8 / 5) ^ A.card * (5 / 4) ^ A.card :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 ^ A.card := by
            rw [← mul_pow]
            norm_num
    have h4 : (2 : ℝ) ^ K * (5 / 4) ^ B.card ≤ 2 ^ A.card :=
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h3
    have h5 : (3 : ℝ) * K ≤ 2 * A.card := by exact_mod_cast h
    have h6 : (0 : ℝ) < 2 ^ A.card := by positivity
    have h7 : (2 : ℝ) ^ A.card * ((K : ℝ) - A.card) ≤ 2 ^ A.card * (-(1 / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) h6.le
    have h8 : (0 : ℝ) ≤ √(125 / 16 : ℝ) ^ K / 2 := by positivity
    linarith

lemma local_K {K : ℕ} (hK : 1 ≤ K) (A B : Finset V) (hd : Disjoint A B) (hA : Ind G A)
    (hB : Ind G B) :
    ∑ J ∈ (A ∪ B).powerset with Ind G J, ((K : ℝ) - 2 * (J.card : ℝ)) ≤
      √(125 / 16 : ℝ) ^ K / 2 := by
  rcases le_total B.card A.card with h | h
  · exact local_K_aux G hK hd hA hB h
  · rw [Finset.union_comm]
    exact local_K_aux G hK hd.symm hB hA h

end Local

section Digraphs

def HasInd {V : Type u} (A : V → V → Prop) (n : ℕ) : Prop :=
  ∃ S : Finset V, S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ A u v

def HasTT {V : Type u} (A : V → V → Prop) (m : ℕ) : Prop :=
  ∃ f : Fin m → V, Function.Injective f ∧ ∀ i j, i < j → A (f i) (f j)

lemma hasTT_three {V : Type u} {A : V → V → Prop} {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (h1 : A p q) (h2 : A p r) (h3 : A q r) : HasTT A 3 := by
  refine ⟨![p, q, r], ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

lemma digraph_bound {V : Type u} [Fintype V] [DecidableEq V] (A : V → V → Prop) (x : ℕ)
    (hI : ¬ HasInd A (x + 1)) (hT : ¬ HasTT A 3) {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hloc : ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V), Disjoint A B →
      Ind G A → Ind G B →
      ∑ J ∈ (A ∪ B).powerset with Ind G J, (K - 2 * (J.card : ℝ)) ≤ c) :
    K * (Fintype.card V : ℝ) ≤ x * (K + c + 4 * x) := by
  classical
  let G : SimpleGraph V :=
    { Adj := fun u v => u ≠ v ∧ (A u v ∨ A v u)
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  refine global_bound G hK hc x (fun A B => hloc G A B) ?_ ?_
  · intro S hS
    by_contra hlt
    obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (Nat.lt_of_not_le hlt)
    exact hI ⟨T, hTc, fun u hu v hv huv h =>
      hS u (hTS hu) v (hTS hv) ⟨huv, Or.inl h⟩⟩
  · intro v
    refine ⟨univ.filter fun u => v ≠ u ∧ A v u, univ.filter fun u => v ≠ u ∧ A u v ∧ ¬ A v u,
      ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro u h1 h2
      exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2
    · intro u hu w hw h
      obtain ⟨hvu, hu'⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨hvw, hw'⟩ := (Finset.mem_filter.mp hw).2
      rcases h with ⟨huw, h | h⟩
      · exact hT (hasTT_three hvu hvw huw hu' hw' h)
      · exact hT (hasTT_three hvw hvu huw.symm hw' hu' h)
    · intro u hu w hw h
      obtain ⟨hvu, hu', _⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨hvw, hw', _⟩ := (Finset.mem_filter.mp hw).2
      rcases h with ⟨huw, h | h⟩
      · exact hT (hasTT_three huw hvu.symm hvw.symm h hu' hw')
      · exact hT (hasTT_three huw.symm hvw.symm hvu.symm h hw' hu')
    · intro u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h, h1 | h1⟩
        · exact Or.inl ⟨h, h1⟩
        · by_cases h2 : A v u
          · exact Or.inl ⟨h, h2⟩
          · exact Or.inr ⟨h, h1, h2⟩
      · rintro (⟨h, h1⟩ | ⟨h, h1, _⟩)
        · exact ⟨h, Or.inl h1⟩
        · exact ⟨h, Or.inr h1⟩

lemma triangle_bound {V : Type u} [Fintype V] (A : V → V → Prop) (x : ℕ)
    (hI : ¬ HasInd A (x + 1)) (hT : ¬ HasTT A 3) :
    (Fintype.card V : ℝ) ≤ 4 / 5 * (x : ℝ) ^ 2 + 36 / 5 * x := by
  classical
  have h := digraph_bound A x hI hT (K := 5) (c := 31) (by norm_num) (by norm_num)
    (fun G _ A B hd hA hB => by convert local_five G hd hA hB)
  nlinarith

lemma family_bound {V : Type u} [Fintype V] (A : V → V → Prop) (x : ℕ)
    (hI : ¬ HasInd A (x + 1)) (hT : ¬ HasTT A 3) {K : ℕ} (hK : 1 ≤ K) :
    (Fintype.card V : ℝ) ≤ x * (1 + (4 * x + √(125 / 16 : ℝ) ^ K / 2) / K) := by
  classical
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h := digraph_bound A x hI hT (K := K) (c := √(125 / 16 : ℝ) ^ K / 2) hK'.le
    (by positivity) (fun G _ A B hd hA hB => by convert local_K G hK A B hd hA hB)
  have e : (x : ℝ) * (1 + (4 * x + √(125 / 16 : ℝ) ^ K / 2) / K) =
      x * (K + √(125 / 16 : ℝ) ^ K / 2 + 4 * x) / K := by
    field_simp
    ring
  rw [e, le_div_iff₀ hK']
  linarith

lemma k_spec {n m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (N : ℕ) (A : Fin N → Fin N → Prop), ¬ HasInd A n → ¬ HasTT A m → (N : ℝ) ≤ B) :
    Arrows n m (k n m) ∧ (k n m : ℝ) ≤ B + 1 := by
  have hA : Arrows n m (⌊B⌋₊ + 1) := by
    intro A
    by_contra hcon
    rw [not_or] at hcon
    have h1 := h _ A hcon.1 hcon.2
    have h2 := Nat.lt_floor_add_one B
    push_cast at h1
    linarith
  refine ⟨Nat.sInf_mem (s := {N | Arrows n m N}) ⟨_, hA⟩, ?_⟩
  have h1 : k n m ≤ ⌊B⌋₊ + 1 := Nat.sInf_le hA
  have h2 : (k n m : ℝ) ≤ (⌊B⌋₊ : ℝ) + 1 := by exact_mod_cast h1
  have h3 := Nat.floor_le hB
  linarith

end Digraphs

section Log

lemma two_rpow_ge {a p : ℝ} {q : ℕ} (ha : 0 ≤ a) (h : a ^ 4 ≤ 2 ^ q) (hp : p * 4 = q) :
    a ≤ (2 : ℝ) ^ p := by
  rw [← pow_le_pow_iff_left₀ ha (by positivity) (four_ne_zero)]
  have e : ((2 : ℝ) ^ p) ^ 4 = 2 ^ q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    push_cast
    rw [hp, Real.rpow_natCast]
  rw [e]
  exact h

lemma weight_bound (K : ℕ) (hK : 6 ≤ K) :
    (7 * (K : ℝ) - 3) / 4 * (√(125 / 16 : ℝ) ^ K / 2 + K) ≤
      2.77 * (2 : ℝ) ^ ((7 * (K : ℝ) - 3) / 4) := by
  have hM2 : √(125 / 16 : ℝ) ^ 2 = 125 / 16 := Real.sq_sqrt (by norm_num)
  have hM0 : 0 ≤ √(125 / 16 : ℝ) := Real.sqrt_nonneg _
  have hMu : √(125 / 16 : ℝ) ≤ 2.7951 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hMl : 2 ≤ √(125 / 16 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  induction K, hK using Nat.le_induction with
  | base =>
    have h6 : √(125 / 16 : ℝ) ^ 6 = (125 / 16) ^ 3 := by
      rw [show 6 = 2 * 3 by norm_num, pow_mul, hM2]
    have hE : (861 : ℝ) ≤ 2 ^ ((7 * ((6 : ℕ) : ℝ) - 3) / 4) :=
      two_rpow_ge (q := 39) (by norm_num) (by norm_num) (by norm_num)
    rw [h6]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hE (by norm_num))
    norm_num
  | succ K hK ih =>
    have hK' : (6 : ℝ) ≤ K := by exact_mod_cast hK
    have hs : (3.36 : ℝ) ≤ 2 ^ (7 / 4 : ℝ) :=
      two_rpow_ge (q := 7) (by norm_num) (by norm_num) (by norm_num)
    have hE : (2 : ℝ) ^ ((7 * ((K + 1 : ℕ) : ℝ) - 3) / 4) =
        2 ^ ((7 * (K : ℝ) - 3) / 4) * 2 ^ (7 / 4 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    set E : ℝ := 2 ^ ((7 * (K : ℝ) - 3) / 4) with hEd
    have hE0 : 0 < E := by positivity
    set M : ℝ := √(125 / 16 : ℝ) with hMd
    have hp : 0 ≤ M ^ K := by positivity
    have h1 : M ^ (K + 1) / 2 + ((K + 1 : ℕ) : ℝ) ≤ M * (M ^ K / 2 + K) := by
      push_cast
      rw [pow_succ]
      nlinarith
    have h2 : (7 * ((K + 1 : ℕ) : ℝ) - 3) / 4 ≤ 46 / 39 * ((7 * (K : ℝ) - 3) / 4) := by
      push_cast
      linarith
    have hu : 0 ≤ M ^ K / 2 + K := by positivity
    have hq : 0 ≤ (7 * (K : ℝ) - 3) / 4 := by linarith
    calc (7 * ((K + 1 : ℕ) : ℝ) - 3) / 4 * (M ^ (K + 1) / 2 + ((K + 1 : ℕ) : ℝ))
        ≤ 46 / 39 * ((7 * (K : ℝ) - 3) / 4) * (M * (M ^ K / 2 + K)) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 46 / 39 * M * ((7 * (K : ℝ) - 3) / 4 * (M ^ K / 2 + K)) := by ring
      _ ≤ 46 / 39 * M * (2.77 * E) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ 3.36 * (2.77 * E) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 2.77 * (E * 2 ^ (7 / 4 : ℝ)) := by nlinarith
      _ = 2.77 * (2 : ℝ) ^ ((7 * ((K + 1 : ℕ) : ℝ) - 3) / 4) := by rw [hE]

lemma two_rpow_le_line {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 7 / 4) :
    (2 : ℝ) ^ t ≤ 1 + 1.36 * t := by
  have hs : (2 : ℝ) ^ (7 / 4 : ℝ) ≤ 3.38 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (four_ne_zero)]
    have e : ((2 : ℝ) ^ (7 / 4 : ℝ)) ^ 4 = 2 ^ 7 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [e]
    norm_num
  have hs1 : (1 : ℝ) ≤ 2 ^ (7 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have h := rpow_one_add_le_one_add_mul_self (s := (2 : ℝ) ^ (7 / 4 : ℝ) - 1)
    (by linarith) (p := 4 * t / 7) (by positivity) (by linarith)
  rw [add_sub_cancel, ← Real.rpow_mul (by norm_num),
    show (7 / 4 : ℝ) * (4 * t / 7) = t by ring] at h
  nlinarith

lemma log_bound {n κ : ℝ} (hn : 2 ≤ n)
    (h1 : κ ≤ 4 / 5 * (n - 1) ^ 2 + 36 / 5 * (n - 1) + 1)
    (hf : ∀ K : ℕ, 1 ≤ K →
      κ ≤ 1 + (n - 1) * (1 + (4 * (n - 1) + √(125 / 16 : ℝ) ^ K / 2) / K)) :
    κ ≤ 7 * n ^ 2 / Real.logb 2 n := by
  have hn0 : 0 < n := by linarith
  set L := Real.logb 2 n with hLd
  have hnL : (2 : ℝ) ^ L = n := Real.rpow_logb (by norm_num) (by norm_num) hn0
  have hL1 : 1 ≤ L := by
    rw [hLd, Real.le_logb_iff_rpow_le (by norm_num) hn0]
    simpa using hn
  have hL0 : 0 < L := by linarith
  rcases lt_or_ge L 8 with h8 | h8
  · have hj1 : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by exact_mod_cast hL1)
    have hj2 : ⌊L⌋₊ < 8 := (Nat.floor_lt hL0.le).mpr (by exact_mod_cast h8)
    have hj3 : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hL0.le
    have hj4 : L ≤ (⌊L⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one L).le
    have hj5 : (2 : ℝ) ^ ⌊L⌋₊ ≤ n := by
      rw [← hnL, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hj3
    generalize ⌊L⌋₊ = j at hj1 hj2 hj3 hj4 hj5
    have hstep : 7 * n ^ 2 / ((j : ℝ) + 1) ≤ 7 * n ^ 2 / L :=
      div_le_div_of_nonneg_left (by positivity) hL0 hj4
    refine le_trans (h1.trans ?_) hstep
    rw [le_div_iff₀ (by positivity)]
    interval_cases j <;> norm_num at hj5 ⊢ <;> nlinarith
  · set K := ⌊(4 * L + 3) / 7⌋₊ + 1 with hKd
    have hq0 : 0 ≤ (4 * L + 3) / 7 := by linarith
    have hK6 : 6 ≤ K := by
      have : 5 ≤ ⌊(4 * L + 3) / 7⌋₊ := Nat.le_floor (by
        push_cast
        linarith)
      omega
    have hKl : (K : ℝ) - 1 ≤ (4 * L + 3) / 7 := by
      have := Nat.floor_le hq0
      rw [hKd]
      push_cast
      linarith
    have hKu : (4 * L + 3) / 7 < K := by
      have := Nat.lt_floor_add_one ((4 * L + 3) / 7)
      rw [hKd]
      push_cast
      linarith
    have hK0 : (0 : ℝ) < K := by
      have : (6 : ℝ) ≤ K := by exact_mod_cast hK6
      linarith
    have hfK := hf K (by omega)
    have hw := weight_bound K hK6
    set u : ℝ := √(125 / 16 : ℝ) ^ K / 2 + K with hud
    have hu0 : 0 ≤ u := by positivity
    set t : ℝ := (7 * (K : ℝ) - 3) / 4 - L with htd
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 7 / 4 := by linarith
    have hE : (2 : ℝ) ^ ((7 * (K : ℝ) - 3) / 4) = n * 2 ^ t := by
      rw [← hnL, ← Real.rpow_add (by norm_num)]
      congr 1
      rw [htd]
      ring
    have hline := two_rpow_le_line ht0 ht1
    have hmain : L * u ≤ (7 * K - 4 * L) * n := by
      calc L * u ≤ (7 * (K : ℝ) - 3) / 4 * u := mul_le_mul_of_nonneg_right (by linarith) hu0
        _ ≤ 2.77 * (n * 2 ^ t) := by rw [← hE]; exact hw
        _ ≤ 2.77 * (n * (1 + 1.36 * t)) := by gcongr
        _ ≤ (3 + 4 * t) * n := by nlinarith [mul_nonneg ht0 hn0.le]
        _ = (7 * K - 4 * L) * n := by
          rw [htd]
          ring
    have hP : 0 ≤ √(125 / 16 : ℝ) ^ K / 2 := by positivity
    have hstep : 1 + (n - 1) * (1 + (4 * (n - 1) + √(125 / 16 : ℝ) ^ K / 2) / K) ≤
        n * (4 * n + u) / K := by
      have e : n * (4 * n + u) / K = n + n * ((4 * n + √(125 / 16 : ℝ) ^ K / 2) / K) := by
        rw [hud]
        field_simp
        ring
      have h2 : (4 * (n - 1) + √(125 / 16 : ℝ) ^ K / 2) / K ≤
          (4 * n + √(125 / 16 : ℝ) ^ K / 2) / K := by
        gcongr
        linarith
      have h3 : 0 ≤ (4 * n + √(125 / 16 : ℝ) ^ K / 2) / K := by positivity
      have h4 : (n - 1) * ((4 * (n - 1) + √(125 / 16 : ℝ) ^ K / 2) / K) ≤
          n * ((4 * n + √(125 / 16 : ℝ) ^ K / 2) / K) := by
        refine (mul_le_mul_of_nonneg_left h2 (by linarith)).trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith) h3
      rw [e]
      linarith
    refine hfK.trans (hstep.trans ?_)
    rw [div_le_div_iff₀ hK0 hL0]
    nlinarith [mul_le_mul_of_nonneg_left hmain hn0.le]

end Log

section Recursion

lemma HasInd.lift {V : Type} {A : V → V → Prop} {U : Finset V} {n : ℕ}
    (h : HasInd (fun a b : U => A a b) n) :
    ∃ S : Finset V, S ⊆ U ∧ S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ A u v := by
  obtain ⟨S, hS, hi⟩ := h
  refine ⟨S.map (Function.Embedding.subtype _), ?_, by rw [Finset.card_map, hS], ?_⟩
  · intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
    exact b.2
  · intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    exact hi a' ha' b' hb' fun h => hab (congrArg _ h)

lemma HasTT.lift {V : Type} {A : V → V → Prop} {U : Finset V} {m : ℕ}
    (h : HasTT (fun a b : U => A a b) m) :
    ∃ f : Fin m → V, (∀ i, f i ∈ U) ∧ Function.Injective f ∧ ∀ i j, i < j → A (f i) (f j) := by
  obtain ⟨f, hf, ha⟩ := h
  exact ⟨fun i => f i, fun i => (f i).2, Subtype.val_injective.comp hf, ha⟩

lemma remove_vertex {V : Type} [Fintype V] (A : V → V → Prop) (v : V) (n m : ℕ)
    (hI : ¬ HasInd A (n + 1)) (hT : ¬ HasTT A (m + 1)) :
    ∃ P Q W : Finset V, Fintype.card V ≤ 1 + P.card + Q.card + W.card ∧
      ¬ HasInd (fun a b : P => A a b) (n + 1) ∧ ¬ HasTT (fun a b : P => A a b) m ∧
      ¬ HasInd (fun a b : Q => A a b) (n + 1) ∧ ¬ HasTT (fun a b : Q => A a b) m ∧
      ¬ HasInd (fun a b : W => A a b) n ∧ ¬ HasTT (fun a b : W => A a b) (m + 1) := by
  classical
  have hsubI : ∀ U : Finset V, ¬ HasInd (fun a b : U => A a b) (n + 1) := fun U h => by
    obtain ⟨S, _, h1, h2⟩ := h.lift
    exact hI ⟨S, h1, h2⟩
  refine ⟨univ.filter fun u => u ≠ v ∧ A v u, univ.filter fun u => u ≠ v ∧ A u v,
    univ.filter fun u => u ≠ v ∧ ¬ A v u ∧ ¬ A u v, ?_, hsubI _, ?_, hsubI _, ?_, ?_, ?_⟩
  · have hcov : (univ : Finset V) ⊆ {v} ∪ (univ.filter fun u => u ≠ v ∧ A v u) ∪
        (univ.filter fun u => u ≠ v ∧ A u v) ∪
        (univ.filter fun u => u ≠ v ∧ ¬ A v u ∧ ¬ A u v) := by
      intro u _
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and]
      tauto
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le ({v} ∪ (univ.filter fun u => u ≠ v ∧ A v u) ∪
        (univ.filter fun u => u ≠ v ∧ A u v)) (univ.filter fun u => u ≠ v ∧ ¬ A v u ∧ ¬ A u v)
    have h3 := Finset.card_union_le ({v} ∪ (univ.filter fun u => u ≠ v ∧ A v u))
        (univ.filter fun u => u ≠ v ∧ A u v)
    have h4 := Finset.card_union_le {v} (univ.filter fun u => u ≠ v ∧ A v u)
    rw [Finset.card_singleton] at h4
    rw [Finset.card_univ] at h1
    omega
  · intro h
    obtain ⟨f, hU, hf, ha⟩ := h.lift
    refine hT ⟨Fin.cons v f, ?_, ?_⟩
    · rw [Fin.cons_injective_iff]
      refine ⟨?_, hf⟩
      rintro ⟨i, hi⟩
      exact (Finset.mem_filter.mp (hU i)).2.1 hi
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h
        exact absurd h (lt_irrefl _)
      · intro _
        rw [Fin.cons_zero, Fin.cons_succ]
        exact (Finset.mem_filter.mp (hU j)).2.2
      · intro h
        exact absurd h (Fin.not_lt_zero _)
      · intro h
        rw [Fin.cons_succ, Fin.cons_succ]
        exact ha i j (Fin.succ_lt_succ_iff.mp h)
  · intro h
    obtain ⟨f, hU, hf, ha⟩ := h.lift
    refine hT ⟨Fin.snoc f v, ?_, ?_⟩
    · rw [Fin.snoc_injective_iff]
      refine ⟨hf, ?_⟩
      rintro ⟨i, hi⟩
      exact (Finset.mem_filter.mp (hU i)).2.1 hi
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · intro h
        exact absurd h (lt_irrefl _)
      · intro h
        exact absurd h (not_lt.mpr (Fin.le_last _))
      · intro _
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact (Finset.mem_filter.mp (hU i)).2.2
      · intro h
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact ha i j (Fin.castSucc_lt_castSucc_iff.mp h)
  · intro h
    obtain ⟨S, hS, h1, h2⟩ := h.lift
    have hv : v ∉ S := fun hv => (Finset.mem_filter.mp (hS hv)).2.1 rfl
    refine hI ⟨insert v S, by rw [Finset.card_insert_of_notMem hv, h1], ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hab
    · exact (Finset.mem_filter.mp (hS hb')).2.2.1
    · exact (Finset.mem_filter.mp (hS ha')).2.2.2
    · exact h2 a ha' b hb' hab
  · intro h
    obtain ⟨f, _, hf, ha⟩ := h.lift
    exact hT ⟨f, hf, ha⟩

noncomputable def R (x p : ℕ) : ℝ :=
  2 ^ p * (16 / 5 * ((x + p + 1).choose (p + 2) : ℝ) + 64 / 5 * ((x + p).choose (p + 1) : ℝ)) +
    ∑ j ∈ range (p + 1), 2 ^ j * ((x + j - 1).choose j : ℝ)

lemma R_rec (x p : ℕ) : R (x + 1) (p + 1) = R x (p + 1) + 2 * R (x + 1) p := by
  have h1 : (((x + 1 + (p + 1) + 1).choose (p + 1 + 2) : ℕ) : ℝ) =
      ((x + 1 + p + 1).choose (p + 2) : ℝ) + ((x + (p + 1) + 1).choose (p + 1 + 2) : ℝ) := by
    rw [show x + 1 + (p + 1) + 1 = (x + 1 + p + 1) + 1 by ring,
      show x + (p + 1) + 1 = x + 1 + p + 1 by ring, Nat.choose_succ_succ]
    push_cast
    ring
  have h2 : (((x + 1 + (p + 1)).choose (p + 1 + 1) : ℕ) : ℝ) =
      ((x + 1 + p).choose (p + 1) : ℝ) + ((x + (p + 1)).choose (p + 1 + 1) : ℝ) := by
    rw [show x + 1 + (p + 1) = (x + 1 + p) + 1 by ring,
      show x + (p + 1) = x + 1 + p by ring, Nat.choose_succ_succ]
    push_cast
    ring
  have h3 : ∑ j ∈ range (p + 1 + 1), (2 : ℝ) ^ j * ((x + 1 + j - 1).choose j : ℝ) =
      ∑ j ∈ range (p + 1 + 1), (2 : ℝ) ^ j * ((x + j - 1).choose j : ℝ) +
        2 * ∑ j ∈ range (p + 1), (2 : ℝ) ^ j * ((x + 1 + j - 1).choose j : ℝ) := by
    rw [Finset.sum_range_succ' _ (p + 1), Finset.sum_range_succ' _ (p + 1), Finset.mul_sum]
    have e : ∀ i ∈ range (p + 1), (2 : ℝ) ^ (i + 1) * ((x + 1 + (i + 1) - 1).choose (i + 1) : ℝ) =
        2 ^ (i + 1) * ((x + (i + 1) - 1).choose (i + 1) : ℝ) +
          2 * (2 ^ i * ((x + 1 + i - 1).choose i : ℝ)) := by
      intro i _
      rw [show x + 1 + (i + 1) - 1 = (x + i) + 1 by omega,
        show x + (i + 1) - 1 = x + i by omega, show x + 1 + i - 1 = x + i by omega,
        Nat.choose_succ_succ]
      push_cast
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
    simp only [Nat.choose_zero_right]
    ring
  unfold R
  rw [h1, h2, h3]
  ring

lemma one_le_R (x p : ℕ) : 1 ≤ R x p := by
  unfold R
  rw [Finset.sum_range_succ']
  have h1 : (0 : ℝ) ≤ 2 ^ p * (16 / 5 * ((x + p + 1).choose (p + 2) : ℝ) +
      64 / 5 * ((x + p).choose (p + 1) : ℝ)) := by positivity
  have h2 : (0 : ℝ) ≤ ∑ i ∈ range p, 2 ^ (i + 1) * ((x + (i + 1) - 1).choose (i + 1) : ℝ) :=
    Finset.sum_nonneg fun i _ => by positivity
  simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, mul_one]
  linarith

lemma card_eq_zero_of_no_one {V : Type} [Fintype V] (A : V → V → Prop) (hI : ¬ HasInd A 1) :
    Fintype.card V = 0 := by
  by_contra h
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h)
  refine hI ⟨{v}, Finset.card_singleton v, ?_⟩
  intro a ha b hb hab
  rw [Finset.mem_singleton] at ha hb
  exact absurd (ha.trans hb.symm) hab

lemma general_bound (p : ℕ) : ∀ (x : ℕ) (V : Type) [Fintype V] (A : V → V → Prop),
    ¬ HasInd A (x + 1) → ¬ HasTT A (p + 3) → 2 * (Fintype.card V : ℝ) + 1 ≤ R x p := by
  induction p with
  | zero =>
    intro x V _ A hI hT
    have h := triangle_bound A x hI hT
    have hc : (((x + 1).choose 2 : ℕ) : ℝ) = (x + 1) * x / 2 := by
      rw [Nat.cast_choose_two]
      push_cast
      ring
    unfold R
    simp only [Nat.add_zero, zero_add, pow_zero, one_mul, Finset.sum_range_one, Nat.choose_one_right,
      Nat.choose_zero_right, Nat.cast_one]
    rw [hc]
    nlinarith
  | succ p ihp =>
    intro x
    induction x with
    | zero =>
      intro V _ A hI _
      rw [card_eq_zero_of_no_one A hI]
      simpa using one_le_R 0 (p + 1)
    | succ x ihx =>
      intro V _ A hI hT
      by_cases h0 : Fintype.card V = 0
      · rw [h0]
        simpa using one_le_R (x + 1) (p + 1)
      · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h0)
        obtain ⟨P, Q, W, hc, h1, h2, h3, h4, h5, h6⟩ := remove_vertex A v (x + 1) (p + 3) hI hT
        have a1 := ihp (x + 1) P _ h1 h2
        have a2 := ihp (x + 1) Q _ h3 h4
        have a3 := ihx W _ h5 h6
        rw [Fintype.card_coe] at a1 a2 a3
        have hc' : (Fintype.card V : ℝ) ≤ 1 + P.card + Q.card + W.card := by exact_mod_cast hc
        rw [R_rec]
        linarith

end Recursion

theorem upper_bounds (n : ℕ) (hn : 2 ≤ n) :
    Arrows n 3 (k n 3) ∧
    (k n 3 : ℝ) ≤ 4 / 5 * ((n : ℝ) - 1) ^ 2 + 36 / 5 * ((n : ℝ) - 1) + 1 ∧
    (33 ≤ n → (k n 3 : ℝ) < (n : ℝ) ^ 2 - n + 1) ∧
    (∀ K : ℕ, 1 ≤ K → (k n 3 : ℝ) ≤
      1 + ((n : ℝ) - 1) * (1 + (4 * ((n : ℝ) - 1) + √(125 / 16 : ℝ) ^ K / 2) / K)) ∧
    (k n 3 : ℝ) ≤ 7 * (n : ℝ) ^ 2 / Real.logb 2 n ∧
    ∀ m : ℕ, 3 ≤ m → Arrows n m (k n m) ∧
      2 * (k n m : ℝ) - 1 ≤
        2 ^ (m - 3) * (16 / 5 * ((n + m - 3).choose (m - 1) : ℝ) +
          64 / 5 * ((n + m - 4).choose (m - 2) : ℝ)) +
        ∑ j ∈ range (m - 2), 2 ^ j * ((n + j - 2).choose j : ℝ) := by
  obtain ⟨x, rfl⟩ : ∃ x, n = x + 1 := ⟨n - 1, by omega⟩
  have hx : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hxe : (((x + 1 : ℕ) : ℝ)) - 1 = x := by
    push_cast
    ring
  have h1 := k_spec (n := x + 1) (m := 3) (B := 4 / 5 * (x : ℝ) ^ 2 + 36 / 5 * x) (by positivity)
    (fun N A hI hT => by simpa using triangle_bound A x hI hT)
  have hf : ∀ K : ℕ, 1 ≤ K → (k (x + 1) 3 : ℝ) ≤
      1 + (((x + 1 : ℕ) : ℝ) - 1) *
        (1 + (4 * (((x + 1 : ℕ) : ℝ) - 1) + √(125 / 16 : ℝ) ^ K / 2) / K) := by
    intro K hK
    rw [hxe]
    have := (k_spec (n := x + 1) (m := 3)
      (B := x * (1 + (4 * x + √(125 / 16 : ℝ) ^ K / 2) / K)) (by positivity)
      (fun N A hI hT => by simpa using family_bound A x hI hT hK)).2
    linarith
  have h2 : (k (x + 1) 3 : ℝ) ≤
      4 / 5 * (((x + 1 : ℕ) : ℝ) - 1) ^ 2 + 36 / 5 * (((x + 1 : ℕ) : ℝ) - 1) + 1 := by
    rw [hxe]
    exact h1.2
  refine ⟨h1.1, h2, ?_, hf, log_bound (by exact_mod_cast hn) h2 hf, ?_⟩
  · intro h33
    have h32 : (32 : ℝ) ≤ x := by exact_mod_cast (by omega : 32 ≤ x)
    rw [hxe] at h2
    refine lt_of_le_of_lt h2 ?_
    push_cast
    nlinarith
  · intro m hm
    obtain ⟨p, rfl⟩ : ∃ p, m = p + 3 := ⟨m - 3, by omega⟩
    have hR := one_le_R x p
    have h3 := k_spec (n := x + 1) (m := p + 3) (B := (R x p - 1) / 2) (by linarith)
      (fun N A hI hT => by
        have := general_bound p x (Fin N) A hI hT
        rw [Fintype.card_fin] at this
        linarith)
    refine ⟨h3.1, ?_⟩
    have e : R x p = 2 ^ (p + 3 - 3) * (16 / 5 * ((x + 1 + (p + 3) - 3).choose (p + 3 - 1) : ℝ) +
        64 / 5 * ((x + 1 + (p + 3) - 4).choose (p + 3 - 2) : ℝ)) +
        ∑ j ∈ range (p + 3 - 2), 2 ^ j * ((x + 1 + j - 2).choose j : ℝ) := by
      unfold R
      rw [show p + 3 - 3 = p by omega, show x + 1 + (p + 3) - 3 = x + p + 1 by omega,
        show p + 3 - 1 = p + 2 by omega, show x + 1 + (p + 3) - 4 = x + p by omega,
        show p + 3 - 2 = p + 1 by omega]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [show x + 1 + j - 2 = x + j - 1 by omega]
    rw [← e]
    linarith [h3.2]

end Erdos112.FourFifthsUpperBound
