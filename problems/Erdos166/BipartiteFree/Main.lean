import Mathlib
open Finset
namespace Erdos166.BipartiteFree
universe u v w

section Counting
open scoped Classical
variable {V : Type u} [Fintype V]

noncomputable def sharedNbrs (G : SimpleGraph V) {j : ℕ} (x : Fin j → V) : Finset V :=
  univ.filter fun v => ∀ i, G.Adj (x i) v

noncomputable def pairNbrs (G : SimpleGraph V) (y z : V) : Finset V :=
  univ.filter fun v => G.Adj y v ∧ G.Adj z v

def IndepSmall (G : SimpleGraph V) (a : ℕ) : Prop :=
  ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ a

def EdgeSmall (G : SimpleGraph V) (a : ℕ) : Prop :=
  ∀ y z, G.Adj y z → (pairNbrs G y z).card ≤ a

lemma exists_indep (G : SimpleGraph V) (W : Finset V) :
    ∃ I ⊆ W, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ ∀ w ∈ W, w ∉ I → ∃ i ∈ I, G.Adj w i := by
  obtain ⟨I, hI, hmax⟩ := (W.powerset.filter fun I => ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y).exists_max_image
    card ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset] at hI hmax
  refine ⟨I, hI.1, hI.2, fun w hw hwI => ?_⟩
  by_contra hno
  push Not at hno
  have h := hmax (insert w I) ⟨insert_subset hw hI.1, ?_⟩
  · rw [card_insert_of_notMem hwI] at h
    omega
  · intro x hx y hy
    rw [mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact G.irrefl
    · exact hno y hy
    · exact fun h => hno x hx h.symm
    · exact hI.2 x hx y hy

lemma degree_bound (G : SimpleGraph V) {a : ℕ} (hI : IndepSmall G a) (hE : EdgeSmall G a) (v : V) :
    (univ.filter fun u => G.Adj v u).card ≤ a * (a + 1) := by
  obtain ⟨I, hIW, hind, hdom⟩ := exists_indep G (univ.filter fun u => G.Adj v u)
  have hsub : (univ.filter fun u => G.Adj v u) ⊆ I ∪ I.biUnion fun i => pairNbrs G v i := by
    intro w hw
    by_cases hwI : w ∈ I
    · exact mem_union_left _ hwI
    · obtain ⟨i, hi, hwi⟩ := hdom w hw hwI
      refine mem_union_right _ (mem_biUnion.2 ⟨i, hi, ?_⟩)
      simp only [pairNbrs, mem_filter, mem_univ, true_and] at hw ⊢
      exact ⟨hw, hwi.symm⟩
  have h1 : (I.biUnion fun i => pairNbrs G v i).card ≤ I.card * a := by
    refine card_biUnion_le_card_mul _ _ _ fun i hi => hE v i ?_
    have := hIW hi
    simpa using this
  have h2 := hI I hind
  calc _ ≤ _ := card_le_card hsub
    _ ≤ I.card + I.card * a := (card_union_le _ _).trans (by omega)
    _ ≤ a + a * a := by gcongr
    _ = a * (a + 1) := by ring

lemma edges_inside (G : SimpleGraph V) {a : ℕ} (hI : IndepSmall G a) (W : Finset V)
    (hW : 2 * a ≤ W.card) :
    a ≤ ((univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2 ∧ p.1 ∈ W ∧ p.2 ∈ W).card := by
  obtain ⟨I, hIW, hind, hdom⟩ := exists_indep G W
  have h2 := hI I hind
  have h3 : a ≤ (W \ I).card := by
    have := le_card_sdiff I W
    omega
  choose! g hg hadj using hdom
  refine h3.trans (card_le_card_of_injOn (fun w => (w, g w)) ?_ ?_)
  · intro w hw
    have hw' := mem_sdiff.1 (mem_coe.1 hw)
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨hadj w hw'.1 hw'.2, hw'.1, hIW (hg w hw'.1 hw'.2)⟩
  · intro w _ w' _ h
    exact (Prod.mk.inj h).1

lemma darts_card (G : SimpleGraph V) {a : ℕ} (hI : IndepSmall G a) (hE : EdgeSmall G a) :
    ((univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2).card
      ≤ Fintype.card V * (a * (a + 1)) := by
  rw [card_filter, Fintype.sum_prod_type]
  calc _ ≤ ∑ _v : V, a * (a + 1) := by
        refine sum_le_sum fun v _ => ?_
        have := degree_bound G hI hE v
        rwa [card_filter] at this
    _ = _ := by simp

noncomputable def richTuples (G : SimpleGraph V) (a j : ℕ) : Finset (Fin j → V) :=
  univ.filter fun x => 2 * a ≤ (sharedNbrs G x).card

lemma rich_count (G : SimpleGraph V) {a : ℕ} (ha : 0 < a) (hI : IndepSmall G a)
    (hE : EdgeSmall G a) (j : ℕ) :
    (richTuples G a j).card ≤ Fintype.card V * (a + 1) * a ^ j := by
  have key : (richTuples G a j).card * a
      ≤ ((univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2).card * a ^ j := by
    refine card_mul_le_card_mul (fun (x : Fin j → V) (p : V × V) =>
      ∀ i, G.Adj (x i) p.1 ∧ G.Adj (x i) p.2) ?_ ?_
    · intro x hx
      have hx' : 2 * a ≤ (sharedNbrs G x).card := by simpa [richTuples] using hx
      refine (edges_inside G hI _ hx').trans (card_le_card ?_)
      intro p hp
      simp only [sharedNbrs, mem_filter, mem_univ, true_and, bipartiteAbove] at hp ⊢
      exact ⟨hp.1, fun i => ⟨hp.2.1 i, hp.2.2 i⟩⟩
    · intro p hp
      have hp' : G.Adj p.1 p.2 := by simpa using hp
      calc _ ≤ (Fintype.piFinset fun _ : Fin j => pairNbrs G p.1 p.2).card := by
            refine card_le_card fun x hx => ?_
            simp only [bipartiteBelow, mem_filter] at hx
            simp only [Fintype.mem_piFinset, pairNbrs, mem_filter, mem_univ, true_and]
            exact fun i => ⟨(hx.2 i).1.symm, (hx.2 i).2.symm⟩
        _ = (pairNbrs G p.1 p.2).card ^ j := by simp
        _ ≤ a ^ j := Nat.pow_le_pow_left (hE _ _ hp') j
  have h2 := key.trans (Nat.mul_le_mul_right (a ^ j) (darts_card G hI hE))
  refine Nat.le_of_mul_le_mul_right (h2.trans_eq ?_) ha
  ring

noncomputable def poorAt (G : SimpleGraph V) (a : ℕ) {t : ℕ} (i : Fin t) :
    Finset ((Fin t → V) × (Fin t → V)) :=
  univ.filter fun p => (∀ k l, G.Adj (p.1 k) (p.2 l)) ∧ (sharedNbrs G p.2).card < 2 * a ∧
    2 * a ≤ (sharedNbrs G fun k : Fin i => p.1 (Fin.castLE i.2.le k)).card ∧
    (sharedNbrs G fun k : Fin (i + 1) => p.1 (Fin.castLE i.2 k)).card < 2 * a

noncomputable def turnTuples (G : SimpleGraph V) (a i : ℕ) : Finset (Fin (i + 1) → V) :=
  univ.filter fun q => 2 * a ≤ (sharedNbrs G fun k : Fin i => q k.castSucc).card ∧
    (sharedNbrs G q).card < 2 * a

lemma turn_count (G : SimpleGraph V) (a i : ℕ) :
    (turnTuples G a i).card ≤ (richTuples G a i).card * Fintype.card V := by
  rw [← card_univ, ← card_product]
  refine card_le_card_of_injOn (fun q => (fun k : Fin i => q k.castSucc, q (Fin.last i))) ?_ ?_
  · intro q hq
    simp only [turnTuples, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq
    simp [richTuples, hq.1]
  · intro q _ q' _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    funext k
    refine Fin.lastCases h2 (fun k => congrFun h1 k) k

noncomputable def turnPairs (G : SimpleGraph V) (a t i : ℕ) :
    Finset ((Fin (i + 1) → V) × (Fin t → V)) :=
  univ.filter fun p => p.1 ∈ turnTuples G a i ∧ ∀ l, p.2 l ∈ sharedNbrs G p.1

lemma turn_pairs_count (G : SimpleGraph V) (a t i : ℕ) :
    (turnPairs G a t i).card ≤ (2 * a) ^ t * (turnTuples G a i).card := by
  refine card_le_mul_card_image_of_maps_to (f := Prod.fst) ?_ _ ?_
  · intro p hp
    simp only [turnPairs, mem_filter, mem_univ, true_and] at hp
    exact hp.1
  · intro q hq
    have hq' : (sharedNbrs G q).card < 2 * a := by
      simp only [turnTuples, mem_filter] at hq
      exact hq.2.2
    calc _ ≤ (Fintype.piFinset fun _ : Fin t => sharedNbrs G q).card := by
          refine card_le_card_of_injOn Prod.snd ?_ ?_
          · intro p hp
            simp only [turnPairs, coe_filter, mem_filter, mem_univ, true_and,
              Set.mem_ofPred_eq] at hp
            simp only [mem_coe, Fintype.mem_piFinset]
            rw [← hp.2]
            exact hp.1.2
          · intro p hp p' hp' h
            simp only [coe_filter, Set.mem_ofPred_eq] at hp hp'
            exact Prod.ext (hp.2.trans hp'.2.symm) h
      _ = (sharedNbrs G q).card ^ t := by simp
      _ ≤ (2 * a) ^ t := Nat.pow_le_pow_left hq'.le t

lemma poor_at_count (G : SimpleGraph V) (a : ℕ) {t : ℕ} (i : Fin t) :
    (poorAt G a i).card ≤ (2 * a) ^ (t - 1 - i) * (turnPairs G a t i).card := by
  refine card_le_mul_card_image_of_maps_to
    (f := fun p => (fun k : Fin (i + 1) => p.1 (Fin.castLE i.2 k), p.2)) ?_ _ ?_
  · intro p hp
    simp only [poorAt, mem_filter, mem_univ, true_and] at hp
    simp only [turnPairs, turnTuples, mem_filter, mem_univ, true_and]
    refine ⟨⟨hp.2.2.1, hp.2.2.2⟩, fun l => ?_⟩
    simp only [sharedNbrs, mem_filter, mem_univ, true_and]
    exact fun k => hp.1 _ l
  · intro q hq
    by_cases hc : (sharedNbrs G q.2).card < 2 * a
    · calc _ ≤ (Fintype.piFinset fun k : Fin t =>
              if h : (k : ℕ) < i + 1 then {q.1 ⟨k, h⟩} else sharedNbrs G q.2).card := by
            refine card_le_card_of_injOn Prod.fst ?_ ?_
            · intro p hp
              simp only [poorAt, coe_filter, mem_filter, mem_univ, true_and,
                Set.mem_ofPred_eq] at hp
              simp only [mem_coe, Fintype.mem_piFinset]
              intro k
              split_ifs with h
              · rw [mem_singleton, ← hp.2]
                rfl
              · rw [← hp.2]
                simp only [sharedNbrs, mem_filter, mem_univ, true_and]
                exact fun l => (hp.1.1 k l).symm
            · intro p hp p' hp' h
              simp only [coe_filter, Set.mem_ofPred_eq] at hp hp'
              exact Prod.ext h (Prod.mk.inj (hp.2.trans hp'.2.symm)).2
        _ = ∏ k : Fin t, if (k : ℕ) < i + 1 then 1 else (sharedNbrs G q.2).card := by
            rw [Fintype.card_piFinset]
            refine prod_congr rfl fun k _ => ?_
            split_ifs <;> simp
        _ = (sharedNbrs G q.2).card ^ (t - 1 - i) := by
            rw [Fin.prod_univ_eq_prod_range
              (fun k => if k < (i : ℕ) + 1 then 1 else (sharedNbrs G q.2).card) t]
            rw [prod_ite, prod_const_one, one_mul, prod_const]
            congr 1
            have : (range t).filter (fun k => ¬ k < (i : ℕ) + 1) = Ico ((i : ℕ) + 1) t := by
              ext k
              simp only [mem_filter, mem_range, mem_Ico]
              omega
            rw [this, Nat.card_Ico]
            omega
        _ ≤ _ := Nat.pow_le_pow_left hc.le _
    · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun p hp h => hc ?_)).le.trans (Nat.zero_le _)
      simp only [poorAt, mem_filter] at hp
      rw [← h]
      exact hp.2.2.1

noncomputable def poorPairs (G : SimpleGraph V) (a t : ℕ) : Finset ((Fin t → V) × (Fin t → V)) :=
  univ.filter fun p => (∀ k l, G.Adj (p.1 k) (p.2 l)) ∧ (sharedNbrs G p.1).card < 2 * a ∧
    (sharedNbrs G p.2).card < 2 * a

lemma first_poor (G : SimpleGraph V) {a t : ℕ} (hn : 2 * a ≤ Fintype.card V) (x : Fin t → V)
    (hx : (sharedNbrs G x).card < 2 * a) :
    ∃ i : Fin t, 2 * a ≤ (sharedNbrs G fun k : Fin i => x (Fin.castLE i.2.le k)).card ∧
      (sharedNbrs G fun k : Fin (i + 1) => x (Fin.castLE i.2 k)).card < 2 * a := by
  let P : ℕ → Prop := fun i =>
    ∃ h : i ≤ t, (sharedNbrs G fun k : Fin i => x (Fin.castLE h k)).card < 2 * a
  have hex : ∃ i, P i := ⟨t, le_rfl, hx⟩
  obtain ⟨hle, hpoor⟩ := Nat.find_spec hex
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    obtain ⟨h', hp⟩ : P 0 := h ▸ Nat.find_spec hex
    simp [sharedNbrs] at hp
    omega
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hit : i < t := by omega
  refine ⟨⟨i, hit⟩, ?_, ?_⟩
  · have := Nat.find_min hex (m := i) (by omega)
    by_contra hlt
    exact this ⟨hit.le, not_le.1 hlt⟩
  · obtain ⟨h', hp⟩ : P (i + 1) := by
      have := Nat.find_spec hex
      rwa [hi] at this
    exact hp

lemma poor_count (G : SimpleGraph V) {a t : ℕ} (ha : 0 < a) (hI : IndepSmall G a)
    (hE : EdgeSmall G a) (hn : 2 * a ≤ Fintype.card V) :
    (poorPairs G a t).card * a ≤ Fintype.card V ^ 2 * (a + 1) * (2 * a) ^ (2 * t) := by
  have hsub : poorPairs G a t ⊆ univ.biUnion fun i : Fin t => poorAt G a i := by
    intro p hp
    simp only [poorPairs, mem_filter, mem_univ, true_and] at hp
    obtain ⟨i, h1, h2⟩ := first_poor G hn p.1 hp.2.1
    refine mem_biUnion.2 ⟨i, mem_univ _, ?_⟩
    simp only [poorAt, mem_filter, mem_univ, true_and]
    exact ⟨hp.1, hp.2.2, h1, h2⟩
  have hone : ∀ i : Fin t, (poorAt G a i).card ≤
      Fintype.card V ^ 2 * (a + 1) * (2 * a) ^ t * (a ^ (i : ℕ) * (2 * a) ^ (t - 1 - i)) := by
    intro i
    calc _ ≤ _ := poor_at_count G a i
      _ ≤ (2 * a) ^ (t - 1 - i) * ((2 * a) ^ t *
          (Fintype.card V * (a + 1) * a ^ (i : ℕ) * Fintype.card V)) := by
        refine Nat.mul_le_mul_left _ ((turn_pairs_count G a t i).trans ?_)
        refine Nat.mul_le_mul_left _ ((turn_count G a i).trans ?_)
        exact Nat.mul_le_mul_right _ (rich_count G ha hI hE i)
      _ = _ := by ring
  have hgeom : (∑ i : Fin t, a ^ (i : ℕ) * (2 * a) ^ (t - 1 - i)) * a ≤ (2 * a) ^ t := by
    rw [Fin.sum_univ_eq_sum_range (fun i => a ^ i * (2 * a) ^ (t - 1 - i)) t]
    have h := geom_sum₂_mul_add a a t
    rw [← two_mul, geom_sum₂_comm] at h
    omega
  calc _ ≤ (∑ i : Fin t, (poorAt G a i).card) * a :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ (∑ i : Fin t, Fintype.card V ^ 2 * (a + 1) * (2 * a) ^ t *
          (a ^ (i : ℕ) * (2 * a) ^ (t - 1 - i))) * a :=
        Nat.mul_le_mul_right _ (sum_le_sum fun i _ => hone i)
    _ = Fintype.card V ^ 2 * (a + 1) * (2 * a) ^ t *
          ((∑ i : Fin t, a ^ (i : ℕ) * (2 * a) ^ (t - 1 - i)) * a) := by
        rw [← mul_sum]
        ring
    _ ≤ Fintype.card V ^ 2 * (a + 1) * (2 * a) ^ t * (2 * a) ^ t := Nat.mul_le_mul_left _ hgeom
    _ = _ := by ring

lemma choose_ratio (n m j : ℕ) (hj : j ≤ m) (hm : m ≤ n) :
    (n - j).choose (m - j) * n ^ j ≤ n.choose m * m ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨K, rfl⟩ : ∃ K, m = K + 1 + j := ⟨m - 1 - j, by omega⟩
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 + j := ⟨n - 1 - j, by omega⟩
    have ih := ih (by omega)
    have e1 : N + 1 + j - (j + 1) = N := by omega
    have e2 : K + 1 + j - (j + 1) = K := by omega
    have e3 : N + 1 + j - j = N + 1 := by omega
    have e4 : K + 1 + j - j = K + 1 := by omega
    rw [e1, e2]
    rw [e3, e4] at ih
    have h1 := Nat.add_one_mul_choose_eq N K
    have h2 : N.choose K ≤ (N + 1).choose (K + 1) := by
      rw [Nat.choose_succ_succ]
      omega
    have h3 : N.choose K * (N + 1 + j) ≤ (N + 1).choose (K + 1) * (K + 1 + j) := by
      nlinarith
    calc _ = N.choose K * (N + 1 + j) * (N + 1 + j) ^ j := by ring
      _ ≤ (N + 1).choose (K + 1) * (K + 1 + j) * (N + 1 + j) ^ j := Nat.mul_le_mul_right _ h3
      _ = (N + 1).choose (K + 1) * (N + 1 + j) ^ j * (K + 1 + j) := by ring
      _ ≤ (N + 1 + j).choose (K + 1 + j) * (K + 1 + j) ^ j * (K + 1 + j) :=
        Nat.mul_le_mul_right _ ih
      _ = _ := by ring

lemma supersets_count (m : ℕ) (hm : m ≤ Fintype.card V) (T : Finset V) :
    ((powersetCard m (univ : Finset V)).filter fun S => T ⊆ S).card * Fintype.card V ^ T.card
      ≤ (Fintype.card V).choose m * m ^ T.card := by
  by_cases hT : T.card ≤ m
  · refine (Nat.mul_le_mul_right _ ?_).trans (choose_ratio _ _ _ hT hm)
    rw [← card_univ_sdiff T, ← card_powersetCard]
    refine card_le_card_of_injOn (fun S => S \ T) ?_ ?_
    · intro S hS
      simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hS
      simp only [mem_coe, mem_powersetCard]
      exact ⟨sdiff_subset_sdiff hS.1.1 le_rfl, by rw [card_sdiff_of_subset hS.2, hS.1.2]⟩
    · intro S hS S' hS' h
      simp only [coe_filter, Set.mem_ofPred_eq] at hS hS'
      have h' : S \ T = S' \ T := h
      rw [← sdiff_union_of_subset hS.2, h', sdiff_union_of_subset hS'.2]
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun S hS h => ?_), zero_mul]
    · exact Nat.zero_le _
    · have := card_le_card h
      rw [(mem_powersetCard.1 hS).2] at this
      exact hT this

lemma average_count {ι : Type v} (m : ℕ) (hm : m ≤ Fintype.card V) (A : Finset ι)
    (T : ι → Finset V) (j : ℕ) (hT : ∀ i ∈ A, (T i).card = j) :
    (∑ S ∈ powersetCard m (univ : Finset V), (A.filter fun i => T i ⊆ S).card) *
      Fintype.card V ^ j ≤ A.card * ((Fintype.card V).choose m * m ^ j) := by
  have hswap : ∑ S ∈ powersetCard m (univ : Finset V), (A.filter fun i => T i ⊆ S).card =
      ∑ i ∈ A, ((powersetCard m (univ : Finset V)).filter fun S => T i ⊆ S).card := by
    simp only [card_filter]
    exact sum_comm
  rw [hswap, sum_mul, ← smul_eq_mul (A.card), ← sum_const]
  refine sum_le_sum fun i hi => ?_
  have := supersets_count m hm (T i)
  rwa [hT i hi] at this

lemma final_arith {a t n M B₁ B₂ R P : ℕ} (ha : 3 ≤ a) (ht : 2 ≤ t) (hn : 0 < n) (hM : 0 < M)
    (h : (2 * a) ^ (2 * t) ≤ n ^ (t - 1)) (hR : R ≤ n * (a + 1) * a ^ t)
    (hP : P * a ≤ n ^ 2 * (a + 1) * (2 * a) ^ (2 * t))
    (h₁ : B₁ * n ^ t ≤ R * (M * (2 * a) ^ t))
    (h₂ : B₂ * n ^ (2 * t) ≤ P * (M * (2 * a) ^ (2 * t))) : B₁ + B₂ < M * a := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  have e1 : 4 * B₁ ≤ (a + 1) * M := by
    have h4 : 4 ≤ 2 ^ (s + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) ht
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := s + 1) hn)
    calc 4 * B₁ * n ^ (s + 1) ≤ 2 ^ (s + 1) * B₁ * n ^ (s + 1) := by gcongr
      _ = 2 ^ (s + 1) * (B₁ * n ^ (s + 1)) := by ring
      _ ≤ 2 ^ (s + 1) * (n * (a + 1) * a ^ (s + 1) * (M * (2 * a) ^ (s + 1))) :=
        Nat.mul_le_mul_left _ (h₁.trans (Nat.mul_le_mul_right _ hR))
      _ = n * (a + 1) * M * (2 * a) ^ (2 * (s + 1)) := by
        rw [two_mul (s + 1), pow_add, mul_pow]
        ring
      _ ≤ n * (a + 1) * M * n ^ s := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  have e2 : B₂ * a ≤ (a + 1) * M := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := 2 * (s + 1)) hn)
    calc B₂ * a * n ^ (2 * (s + 1)) = B₂ * n ^ (2 * (s + 1)) * a := by ring
      _ ≤ P * (M * (2 * a) ^ (2 * (s + 1))) * a := Nat.mul_le_mul_right _ h₂
      _ = P * a * (M * (2 * a) ^ (2 * (s + 1))) := by ring
      _ ≤ n ^ 2 * (a + 1) * (2 * a) ^ (2 * (s + 1)) * (M * (2 * a) ^ (2 * (s + 1))) :=
        Nat.mul_le_mul_right _ hP
      _ ≤ n ^ 2 * (a + 1) * n ^ s * (M * n ^ s) := by gcongr
      _ = _ := by ring
  have e3 : a * (4 * (B₁ + B₂)) < a * (4 * (M * a)) := by
    calc a * (4 * (B₁ + B₂)) = a * (4 * B₁) + 4 * (B₂ * a) := by ring
      _ ≤ a * ((a + 1) * M) + 4 * ((a + 1) * M) := by gcongr
      _ = M * ((a + 1) * (a + 4)) := by ring
      _ < M * (4 * a * a) := by
        refine Nat.mul_lt_mul_of_pos_left ?_ hM
        nlinarith
      _ = _ := by ring
  have := Nat.lt_of_mul_lt_mul_left e3
  omega

lemma exists_large (G : SimpleGraph V) {a t : ℕ} (ha : 3 ≤ a) (ht : 2 ≤ t) (hI : IndepSmall G a)
    (hE : EdgeSmall G a) (hn : 2 * a ≤ Fintype.card V)
    (h : (2 * a) ^ (2 * t) ≤ Fintype.card V ^ (t - 1)) :
    ∃ S : Finset V, a < S.card ∧ ¬ ∃ x y : Fin t → V, Function.Injective x ∧ Function.Injective y ∧
      (∀ k l, G.Adj (x k) (y l)) ∧ (∀ k, x k ∈ S) ∧ ∀ l, y l ∈ S := by
  let A₁ := (richTuples G a t).filter fun x => Function.Injective x
  let A₂ := (poorPairs G a t).filter fun p => Function.Injective p.1 ∧ Function.Injective p.2
  let T₁ : (Fin t → V) → Finset V := fun x => univ.image x
  let T₂ : (Fin t → V) × (Fin t → V) → Finset V := fun p => univ.image p.1 ∪ univ.image p.2
  have hT₁ : ∀ x ∈ A₁, (T₁ x).card = t := by
    intro x hx
    rw [card_image_of_injective _ (mem_filter.1 hx).2, card_univ, Fintype.card_fin]
  have hT₂ : ∀ p ∈ A₂, (T₂ p).card = 2 * t := by
    intro p hp
    obtain ⟨hp1, hx, hy⟩ := mem_filter.1 hp
    simp only [poorPairs, mem_filter, mem_univ, true_and] at hp1
    rw [card_union_of_disjoint, card_image_of_injective _ hx, card_image_of_injective _ hy,
      card_univ, Fintype.card_fin, two_mul]
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨k, _, rfl⟩ := mem_image.1 hv
    obtain ⟨l, _, hl⟩ := mem_image.1 hv'
    exact G.ne_of_adj (hp1.1 k l) hl.symm
  have b₁ := average_count (2 * a) hn A₁ T₁ t hT₁
  have b₂ := average_count (2 * a) hn A₂ T₂ (2 * t) hT₂
  have hR : A₁.card ≤ Fintype.card V * (a + 1) * a ^ t :=
    (card_filter_le _ _).trans (rich_count G (by omega) hI hE t)
  have hP : A₂.card * a ≤ Fintype.card V ^ 2 * (a + 1) * (2 * a) ^ (2 * t) :=
    (Nat.mul_le_mul_right _ (card_filter_le _ _)).trans (poor_count G (by omega) hI hE hn)
  have hlt := final_arith ha ht (by omega) (Nat.choose_pos hn) h hR hP b₁ b₂
  rw [← sum_add_distrib] at hlt
  have hsum : (Fintype.card V).choose (2 * a) * a =
      ∑ _S ∈ powersetCard (2 * a) (univ : Finset V), a := by
    rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]
  rw [hsum] at hlt
  obtain ⟨S, hS, hSlt⟩ := exists_lt_of_sum_lt hlt
  have hScard : S.card = 2 * a := (mem_powersetCard.1 hS).2
  have z : Fin t := ⟨0, by omega⟩
  let D₁ := (A₁.filter fun x => T₁ x ⊆ S).image fun x => x z
  let D₂ := (A₂.filter fun p => T₂ p ⊆ S).image fun p => p.1 z
  refine ⟨S \ (D₁ ∪ D₂), ?_, ?_⟩
  · have c1 : D₁.card ≤ _ := card_image_le
    have c2 : D₂.card ≤ _ := card_image_le
    have c3 := card_union_le D₁ D₂
    have c4 := le_card_sdiff (D₁ ∪ D₂) S
    omega
  · rintro ⟨x, y, hx, hy, hadj, hxS, hyS⟩
    have hrich : ∀ x : Fin t → V, Function.Injective x → (∀ k, x k ∈ S \ (D₁ ∪ D₂)) →
        (sharedNbrs G x).card < 2 * a := by
      intro x hx hxS
      by_contra hr
      refine (mem_sdiff.1 (hxS z)).2 (mem_union_left _ (mem_image.2 ⟨x, ?_, rfl⟩))
      refine mem_filter.2 ⟨mem_filter.2 ⟨?_, hx⟩, ?_⟩
      · exact mem_filter.2 ⟨mem_univ _, not_lt.1 hr⟩
      · exact image_subset_iff.2 fun k _ => (mem_sdiff.1 (hxS k)).1
    refine (mem_sdiff.1 (hxS z)).2 (mem_union_right _ (mem_image.2 ⟨(x, y), ?_, rfl⟩))
    refine mem_filter.2 ⟨mem_filter.2 ⟨?_, hx, hy⟩, ?_⟩
    · exact mem_filter.2 ⟨mem_univ _, hadj, hrich x hx hxS, hrich y hy hyS⟩
    · exact union_subset (image_subset_iff.2 fun k _ => (mem_sdiff.1 (hxS k)).1)
        (image_subset_iff.2 fun k _ => (mem_sdiff.1 (hyS k)).1)

lemma edge_small {W : Type w} (G : SimpleGraph V) (F : SimpleGraph W) {s a : ℕ}
    (hG : G.CliqueFree (s + 2)) (hC : (SimpleGraph.completeGraph (Fin s)).IsContained F)
    (hmax : ∀ S : Finset V, F.Free (G.induce (S : Set V)) → S.card ≤ a) : EdgeSmall G a := by
  refine fun y z hyz => hmax _ fun hF => ?_
  obtain ⟨f⟩ := hC.trans hF
  let g : Fin s → V := fun k => (f k : V)
  have hg : ∀ k, G.Adj y (g k) ∧ G.Adj z (g k) := fun k => by
    have := (f k).2
    simpa [g, pairNbrs] using this
  have hadj : ∀ k l, k ≠ l → G.Adj (g k) (g l) := fun k l hkl =>
    f.toHom.map_adj ((SimpleGraph.top_adj _ _).2 hkl)
  have hinj : Function.Injective g := fun k l hkl => by
    by_contra hne
    exact G.ne_of_adj (hadj k l hne) hkl
  have h1 : G.IsNClique s (univ.image g) := by
    refine ⟨?_, by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]⟩
    intro u hu v hv huv
    obtain ⟨k, _, rfl⟩ := mem_image.1 (mem_coe.1 hu)
    obtain ⟨l, _, rfl⟩ := mem_image.1 (mem_coe.1 hv)
    exact hadj k l fun h => huv (by rw [h])
  have h2 : G.IsNClique (s + 1) (insert z (univ.image g)) := h1.insert fun b hb => by
    obtain ⟨k, _, rfl⟩ := mem_image.1 hb
    exact (hg k).2
  refine hG _ (h2.insert (a := y) fun b hb => ?_)
  rcases mem_insert.1 hb with rfl | hb
  · exact hyz
  · obtain ⟨k, _, rfl⟩ := mem_image.1 hb
    exact (hg k).1

end Counting

lemma indep_small {V : Type u} {W : Type w} (G : SimpleGraph V) (F : SimpleGraph W) {s a : ℕ} (hs : 2 ≤ s)
    (hC : (SimpleGraph.completeGraph (Fin s)).IsContained F)
    (hmax : ∀ S : Finset V, F.Free (G.induce (S : Set V)) → S.card ≤ a) : IndepSmall G a := by
  refine fun I hI => hmax I fun hF => ?_
  obtain ⟨f⟩ := hC.trans hF
  have hne : (⟨0, by omega⟩ : Fin s) ≠ ⟨1, by omega⟩ := by simp
  have h := f.toHom.map_adj ((SimpleGraph.top_adj _ _).2 hne)
  exact hI _ (f ⟨0, by omega⟩).2 _ (f ⟨1, by omega⟩).2 h

theorem free_subset {V : Type u} [Fintype V] [Nonempty V] {W : Type w} {r t : ℕ} (hr : 4 ≤ r)
    (ht : 2 ≤ t) (F : SimpleGraph W)
    (hK : (completeBipartiteGraph (Fin t) (Fin t)).IsContained F)
    (hC : (SimpleGraph.completeGraph (Fin (r - 2))).IsContained F) (G : SimpleGraph V) (hG : G.CliqueFree r) :
    ∃ S : Finset V, F.Free (G.induce (S : Set V)) ∧
      Fintype.card V ^ (t - 1) < (2 * S.card) ^ (2 * t) := by
  classical
  have hsmall : ∀ S : Finset V, S.card ≤ 3 → F.Free (G.induce (S : Set V)) := by
    intro S hS hF
    obtain ⟨f⟩ := hK.trans hF
    have h := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_sum, Fintype.card_fin, Finset.coe_sort_coe, Fintype.card_coe] at h
    omega
  obtain ⟨S, hS, hmax⟩ := ((univ : Finset (Finset V)).filter fun S : Finset V =>
    F.Free (G.induce (S : Set V))).exists_max_image card
      ⟨∅, mem_filter.2 ⟨mem_univ _, hsmall ∅ (by simp)⟩⟩
  have hmax' : ∀ T : Finset V, F.Free (G.induce (T : Set V)) → T.card ≤ S.card :=
    fun T hT => hmax T (mem_filter.2 ⟨mem_univ _, hT⟩)
  refine ⟨S, (mem_filter.1 hS).2, ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hn : 2 * S.card ≤ Fintype.card V := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : Fintype.card V ^ (t - 1) ≤ Fintype.card V ^ (2 * t) :=
      Nat.pow_le_pow_right hpos (by omega)
    have h2 := Nat.pow_lt_pow_left hlt (show 2 * t ≠ 0 by omega)
    omega
  have ha : 3 ≤ S.card := by
    obtain ⟨T, _, hT⟩ := exists_subset_card_eq
      (show min (Fintype.card V) 3 ≤ (univ : Finset V).card by rw [card_univ]; omega)
    have := hmax' T (hsmall T (by omega))
    omega
  have hG' : G.CliqueFree (r - 2 + 2) := by rwa [show r - 2 + 2 = r by omega]
  obtain ⟨T, hT, hno⟩ := exists_large G ha ht (indep_small G F (by omega) hC hmax')
    (edge_small G F hG' hC hmax') hn hcon
  refine absurd (hmax' T fun hF => hno ?_) (by omega)
  obtain ⟨f⟩ := hK.trans hF
  refine ⟨fun k => (f (Sum.inl k) : V), fun l => (f (Sum.inr l) : V), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun k l h => Sum.inl_injective (f.injective (Subtype.ext h))
  · exact fun k l h => Sum.inr_injective (f.injective (Subtype.ext h))
  · exact fun k l => f.toHom.map_adj (by simp)
  · exact fun k => (f (Sum.inl k)).2
  · exact fun l => (f (Sum.inr l)).2

theorem free_subset_four {V : Type u} [Fintype V] [Nonempty V] {t : ℕ} (ht : 2 ≤ t)
    (G : SimpleGraph V) (hG : G.CliqueFree 4) :
    ∃ S : Finset V, (completeBipartiteGraph (Fin t) (Fin t)).Free (G.induce (S : Set V)) ∧
      Fintype.card V ^ (t - 1) < (2 * S.card) ^ (2 * t) := by
  refine free_subset le_rfl ht _ (SimpleGraph.IsContained.refl _) ?_ G hG
  let c : Fin 2 → Fin t ⊕ Fin t := ![Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩]
  refine ⟨⟨⟨c, ?_⟩, ?_⟩⟩
  · intro x y hxy
    have hne : x ≠ y := hxy.ne
    fin_cases x <;> fin_cases y <;> simp_all [c]
  · intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [c]

theorem bipartite_free_subsets :
    (∀ r t : ℕ, 4 ≤ r → 2 ≤ t → ∀ (W : Type w) (F : SimpleGraph W),
      (completeBipartiteGraph (Fin t) (Fin t)).IsContained F →
      (SimpleGraph.completeGraph (Fin (r - 2))).IsContained F →
      ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V), G.CliqueFree r →
        ∃ S : Finset V, F.Free (G.induce (S : Set V)) ∧
          Fintype.card V ^ (t - 1) < (2 * S.card) ^ (2 * t)) ∧
    (∀ t : ℕ, 2 ≤ t → ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      G.CliqueFree 4 →
        ∃ S : Finset V, (completeBipartiteGraph (Fin t) (Fin t)).Free (G.induce (S : Set V)) ∧
          Fintype.card V ^ (t - 1) < (2 * S.card) ^ (2 * t)) ∧
    ∀ t k : ℕ, 2 ≤ t → ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.CliqueFree 4 →
      (2 * k) ^ (2 * t) ≤ Fintype.card V ^ (t - 1) →
        ∃ S : Finset V, S.card = k ∧
          (completeBipartiteGraph (Fin t) (Fin t)).Free (G.induce (S : Set V)) := by
  refine ⟨fun r t hr ht W F hK hC V _ _ G hG => free_subset hr ht F hK hC G hG,
    fun t ht V _ _ G hG => free_subset_four ht G hG, fun t k ht V _ G hG hk => ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨∅, ?_, ?_⟩
    · rw [Fintype.card_eq_zero, zero_pow (by omega), Nat.le_zero] at hk
      have := Nat.pow_eq_zero.1 hk
      simp
      omega
    · rintro ⟨f⟩
      exact hV.elim (f (Sum.inl ⟨0, by omega⟩) : V)
  · obtain ⟨S, hS, hlt⟩ := free_subset_four ht G hG
    have h1 : 2 * k < 2 * S.card := lt_of_pow_lt_pow_left₀ _ (Nat.zero_le _) (hk.trans_lt hlt)
    obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq (show k ≤ S.card by omega)
    refine ⟨T, hT, fun hF => hS (hF.trans ?_)⟩
    exact ⟨(G.induceHomOfLE (by exact_mod_cast hTS)).toCopy⟩

end Erdos166.BipartiteFree
