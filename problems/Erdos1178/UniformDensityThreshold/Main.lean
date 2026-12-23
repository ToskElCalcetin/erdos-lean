import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace Erdos1178.UniformDensityThreshold

open Finset

def IsLinearTripleSystem {V : Type*} [DecidableEq V] (H : Finset (Finset V)) : Prop :=
  (∀ e ∈ H, e.card = 3) ∧ ∀ e ∈ H, ∀ g ∈ H, e ≠ g → (e ∩ g).card ≤ 1

def HasConfiguration {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ F ⊆ H, F.card = k ∧ (F.biUnion id).card ≤ k + 3

section

variable {V : Type*} [DecidableEq V]

def SparseBelow (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∀ F ⊆ H, 2 ≤ F.card → F.card < k → F.card + 3 ≤ (F.biUnion id).card

def Tri (e g h : Finset V) : Prop :=
  (∃ p, p ∈ e ∧ p ∈ g ∧ p ∉ h) ∧ (∃ q, q ∈ e ∧ q ∈ h ∧ q ∉ g) ∧ ∃ r, r ∈ g ∧ r ∈ h ∧ r ∉ e

def Crossing (H : Finset (Finset V)) (K : Finset (Finset V × Finset V)) : Prop :=
  ∀ e g, (e, g) ∈ K → e ∈ H ∧ g ∈ H ∧ e ≠ g ∧ ∃ p, p ∈ e ∧ p ∈ g

def TriClosed (H : Finset (Finset V)) (K : Finset (Finset V × Finset V)) : Prop :=
  ∀ e g, (e, g) ∈ K → (g, e) ∈ K ∧ ∀ h ∈ H, Tri e g h → (e, h) ∈ K

def nb (K : Finset (Finset V × Finset V)) (A : Finset (Finset V)) (e : Finset V) :
    Finset (Finset V) :=
  A.filter (fun g => (e, g) ∈ K)

def dg (K : Finset (Finset V × Finset V)) (A : Finset (Finset V)) (e : Finset V) (t : V) : ℕ :=
  ((nb K A e).filter (fun g => t ∈ g)).card

def wt (d : ℕ) : ℕ := 2 * (if 1 ≤ d then 1 else 0) + (if 3 ≤ d then 1 else 0)

def linkScore [Fintype V] (K : Finset (Finset V × Finset V)) (A : Finset (Finset V)) : ℕ :=
  ∑ e ∈ A, ∑ t ∈ eᶜ, wt (dg K A e t)

def pairTotal (K : Finset (Finset V × Finset V)) (A : Finset (Finset V)) : ℕ :=
  ∑ e ∈ A, (nb K A e).card

def reach [Fintype V] (H : Finset (Finset V)) (K : Finset (Finset V × Finset V)) : ℕ :=
  ∑ e ∈ H, (eᶜ.filter (fun t => ∃ g, (e, g) ∈ K ∧ t ∈ g)).card

lemma lin_eq {H : Finset (Finset V)} (hH : IsLinearTripleSystem H) {e g : Finset V}
    (he : e ∈ H) (hg : g ∈ H) {u v : V} (huv : u ≠ v) (hue : u ∈ e) (hve : v ∈ e)
    (hug : u ∈ g) (hvg : v ∈ g) : e = g := by
  by_contra hne
  exact huv (card_le_one.1 (hH.2 e he g hg hne) u (mem_inter.2 ⟨hue, hug⟩) v
    (mem_inter.2 ⟨hve, hvg⟩))

lemma dcw (E : Finset (Finset V)) (T : Finset V) (φ : V → ℕ) :
    ∑ t ∈ T, (E.filter (fun h => t ∈ h)).card * φ t = ∑ h ∈ E, ∑ t ∈ h ∩ T, φ t := by
  simp_rw [card_filter, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [← sum_filter]
  congr 1
  ext t
  simp [and_comm]

lemma dc (E : Finset (Finset V)) (T : Finset V) :
    ∑ t ∈ T, (E.filter (fun h => t ∈ h)).card = ∑ h ∈ E, (h ∩ T).card := by
  simpa using dcw E T (fun _ => 1)

lemma pairs_le {H : Finset (Finset V)} (hH : IsLinearTripleSystem H) {D : Finset (Finset V)}
    (hD : D ⊆ H) (Q : Finset V) :
    ∑ e ∈ D, ((e ∩ Q).card * (e ∩ Q).card - (e ∩ Q).card) ≤ Q.card * Q.card - Q.card := by
  simp_rw [← offDiag_card]
  rw [← card_biUnion]
  · refine card_le_card fun p hp => ?_
    simp only [mem_biUnion, mem_offDiag, mem_inter] at hp ⊢
    obtain ⟨e, -, h1, h2, h3⟩ := hp
    exact ⟨h1.2, h2.2, h3⟩
  · intro e he g hg hne
    rw [Function.onFun, disjoint_left]
    intro p h1 h2
    simp only [mem_offDiag, mem_inter] at h1 h2
    exact hne (lin_eq hH (hD he) (hD hg) h1.2.2 h1.1.1 h1.2.1.1 h2.1.1 h2.2.1.1)

lemma few_edges {ι : Type*} [DecidableEq ι] (f : ι → Finset V) (l : ℕ) (E : Finset ι) :
    (∀ i ∈ E, (f i).card ≤ 2) → (E.biUnion f).card + l ≤ E.card →
    ∃ A ⊆ E, A.card = l ∧ (A.biUnion f).card ≤ l + 1 := by
  induction E using strongInduction with
  | H E ih =>
    intro h2 hE
    by_contra hno
    have key : ∀ i ≤ l, ∃ A ⊆ E, A.card = i ∧ (A.biUnion f).card ≤ i + 1 := by
      intro i
      induction i with
      | zero => exact fun _ => ⟨∅, by simp, by simp, by simp⟩
      | succ i hi =>
        intro hil
        obtain ⟨A, hAE, hAc, hA⟩ := hi (by omega)
        have hsd := card_sdiff_add_card_eq_card hAE
        obtain ⟨j, hj, hjc⟩ : ∃ j ∈ E \ A, (f j ∪ A.biUnion f).card ≤ i + 2 := by
          by_cases hm : ∃ j ∈ E \ A, (f j ∩ A.biUnion f).Nonempty
          · obtain ⟨j, hj, hne⟩ := hm
            refine ⟨j, hj, ?_⟩
            have a1 := card_union_add_card_inter (f j) (A.biUnion f)
            have a2 := hne.card_pos
            have a3 := h2 j (mem_sdiff.1 hj).1
            omega
          · have hlow : (A.biUnion f).card ≤ i := by
              by_contra hbig
              have hAne : A.Nonempty := by
                rw [nonempty_iff_ne_empty]
                rintro rfl
                simp at hbig
              have hd : Disjoint ((E \ A).biUnion f) (A.biUnion f) := by
                rw [disjoint_biUnion_left]
                intro j hj
                rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
                exact fun h => hm ⟨j, hj, h⟩
              have hun := card_le_card (union_subset
                (biUnion_subset_biUnion_of_subset_left f (sdiff_subset (s := E) (t := A)))
                (biUnion_subset_biUnion_of_subset_left f hAE))
              rw [card_union_of_disjoint hd] at hun
              obtain ⟨B, hB, hB'⟩ := ih (E \ A) (sdiff_ssubset hAE hAne)
                (fun i hi => h2 i (mem_sdiff.1 hi).1) (by omega)
              exact hno ⟨B, hB.trans sdiff_subset, hB'⟩
            obtain ⟨j, hj⟩ : (E \ A).Nonempty := card_pos.1 (by omega)
            have a1 := card_union_le (f j) (A.biUnion f)
            have a3 := h2 j (mem_sdiff.1 hj).1
            exact ⟨j, hj, by omega⟩
        rw [mem_sdiff] at hj
        exact ⟨insert j A, insert_subset hj.1 hAE,
          by rw [card_insert_of_notMem hj.2, hAc], by rw [biUnion_insert]; exact hjc⟩
    exact hno (key l le_rfl)

lemma sparse {H : Finset (Finset V)} (hH : IsLinearTripleSystem H) {S : Finset V}
    (hS : ∀ e ∈ H, e ⊆ S) {k : ℕ} {a : ℝ} (ha : 13 / 144 ≤ a)
    (hn : 84 * (k : ℝ) < S.card)
    (hdeg : ∀ v ∈ S, 2 * a * S.card < ((H.filter (fun e => v ∈ e)).card : ℝ))
    (hfree : ¬ HasConfiguration H k) : SparseBelow H k := by
  intro F hF h2 hFk
  by_contra hlt
  push Not at hlt
  set W := F.biUnion id with hW
  have hsub : ∀ e ∈ F, e ⊆ W := fun e he => subset_biUnion_of_mem id he
  have h5 : ∀ e ∈ F, ∀ g ∈ F, e ≠ g → 5 ≤ (e ∪ g).card := by
    intro e he g hg hne
    have h1 := card_union_add_card_inter e g
    have h2 := hH.2 e (hF he) g (hF hg) hne
    have h3 := hH.1 e (hF he)
    have h4 := hH.1 g (hF hg)
    omega
  have h3 : 3 ≤ F.card := by
    by_contra h
    obtain ⟨e, he, g, hg, hne⟩ := one_lt_card.1 (show 1 < F.card by omega)
    have a1 := h5 e he g hg hne
    have a2 := card_le_card (union_subset (hsub e he) (hsub g hg))
    omega
  have h6 : 6 ≤ W.card := by
    obtain ⟨e, g, h, he, hg, hh, hne, hne', hne''⟩ :=
      two_lt_card_iff.1 (show 2 < F.card by omega)
    have a1 := h5 e he g hg hne
    have a2 := card_union_add_card_inter (e ∪ g) h
    have a3 : ((e ∪ g) ∩ h).card ≤ 2 := by
      rw [union_inter_distrib_right]
      have b1 := card_union_le (e ∩ h) (g ∩ h)
      have b2 := hH.2 e (hF he) h (hF hh) hne'
      have b3 := hH.2 g (hF hg) h (hF hh) hne''
      omega
    have a4 := hH.1 h (hF hh)
    have a5 := card_le_card (union_subset
      (union_subset (hsub e he) (hsub g hg)) (hsub h hh))
    omega
  set E := H.filter (fun g => (g ∩ W).card = 1) with hE
  have hWS : W ⊆ S := biUnion_subset.2 fun e he => hS e (hF he)
  have hd : ∀ w ∈ W, (H.filter (fun e => w ∈ e)).card
      ≤ (E.filter (fun e => w ∈ e)).card + (W.card - 1) := by
    intro w hw
    have h7 : (H.filter (fun e => w ∈ e ∧ ∃ u ∈ W.erase w, u ∈ e)).card ≤ (W.erase w).card := by
      refine card_le_card_of_forall_subsingleton (fun e u => u ∈ e) ?_ ?_
      · intro e he
        exact (mem_filter.1 he).2.2
      · intro u hu e he g hg
        simp only [Set.mem_ofPred_eq, mem_filter] at he hg
        exact lin_eq hH he.1.1 hg.1.1 (ne_of_mem_erase hu).symm he.1.2.1 he.2 hg.1.2.1 hg.2
    rw [card_erase_of_mem hw] at h7
    refine (card_le_card (t := E.filter (fun e => w ∈ e) ∪
      H.filter (fun e => w ∈ e ∧ ∃ u ∈ W.erase w, u ∈ e)) ?_).trans
      ((card_union_le _ _).trans (by omega))
    intro e he
    simp only [mem_filter] at he
    simp only [mem_union, mem_filter, hE]
    by_cases hu : ∃ u ∈ W.erase w, u ∈ e
    · exact Or.inr ⟨he.1, he.2, hu⟩
    · refine Or.inl ⟨⟨he.1, ?_⟩, he.2⟩
      rw [card_eq_one]
      refine ⟨w, eq_singleton_iff_unique_mem.2 ⟨mem_inter.2 ⟨he.2, hw⟩, ?_⟩⟩
      intro u hu'
      by_contra hne
      exact hu ⟨u, mem_erase.2 ⟨hne, (mem_inter.1 hu').2⟩, (mem_inter.1 hu').1⟩
  have hsum : ∑ w ∈ W, (E.filter (fun e => w ∈ e)).card = E.card := by
    rw [dc, card_eq_sum_ones]
    exact sum_congr rfl fun e he => (mem_filter.1 he).2
  have hreal : (W.card : ℝ) * (2 * a * S.card) ≤ E.card + W.card * ((W.card : ℝ) - 1) := by
    have h8 : ∑ w ∈ W, (2 * a * (S.card : ℝ))
        ≤ ∑ w ∈ W, (((E.filter (fun e => w ∈ e)).card : ℝ) + ((W.card : ℝ) - 1)) := by
      refine sum_le_sum fun w hw => ?_
      have h9 := (hdeg w (hWS hw)).le
      have h10 : ((H.filter (fun e => w ∈ e)).card : ℝ)
          ≤ (E.filter (fun e => w ∈ e)).card + ((W.card - 1 : ℕ) : ℝ) := by
        exact_mod_cast hd w hw
      rw [Nat.cast_sub (by omega)] at h10
      push_cast at h10
      linarith
    rw [sum_const, sum_add_distrib, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      ← Nat.cast_sum, hsum] at h8
    exact h8
  have hW1 : (W.card : ℝ) ≤ k + 1 := by exact_mod_cast (by omega : W.card ≤ k + 1)
  have hW6 : (6 : ℝ) ≤ W.card := by exact_mod_cast h6
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h11 : 13 / 144 * (S.card : ℝ) ≤ a * S.card :=
    mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
  have h13 : 6 * (2 * a * S.card - k) ≤ W.card * (2 * a * S.card - k) :=
    mul_le_mul_of_nonneg_right hW6 (by linarith)
  have h14 : (W.card : ℝ) * ((W.card : ℝ) - 1) ≤ W.card * k :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hbig : S.card + k ≤ E.card := by
    have : (S.card : ℝ) + k ≤ E.card := by linarith
    exact_mod_cast this
  have hES : (E.biUnion (fun g => g \ W)).card ≤ S.card :=
    card_le_card (biUnion_subset.2 fun e he =>
      sdiff_subset.trans (hS e (mem_filter.1 he).1))
  obtain ⟨A, hAE, hAc, hA⟩ := few_edges (fun g => g \ W) (k - F.card) E (by
    intro e he
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    have a1 := card_sdiff_add_card_inter e W
    have a2 := hH.1 e h1
    omega) (by omega)
  have hdis : Disjoint F A := by
    rw [disjoint_left]
    intro e he he'
    have a1 := (mem_filter.1 (hAE he')).2
    rw [inter_eq_left.2 (hsub e he), hH.1 e (hF he)] at a1
    omega
  refine hfree ⟨F ∪ A, union_subset hF (hAE.trans (filter_subset _ _)), ?_, ?_⟩
  · rw [card_union_of_disjoint hdis]
    omega
  · have hun : (F ∪ A).biUnion id ⊆ W ∪ A.biUnion (fun g => g \ W) := by
      intro t ht
      obtain ⟨e, he, hte⟩ := mem_biUnion.1 ht
      by_cases htW : t ∈ W
      · exact mem_union_left _ htW
      · rcases mem_union.1 he with he | he
        · exact absurd (hsub e he hte) htW
        · exact mem_union_right _
            (mem_biUnion.2 ⟨e, he, mem_sdiff.2 ⟨hte, htW⟩⟩)
    have a1 := (card_le_card hun).trans (card_union_le _ _)
    omega

lemma dg_le {H : Finset (Finset V)} (hH : IsLinearTripleSystem H)
    {K : Finset (Finset V × Finset V)} (hK : Crossing H K) {A : Finset (Finset V)} (hA : A ⊆ H)
    {e : Finset V} {t : V} (ht : t ∉ e) :
    dg K A e t ≤ (e ∩ (A.filter (fun g => t ∈ g)).biUnion id).card := by
  refine card_le_card_of_forall_subsingleton (fun g p => p ∈ g) ?_ ?_
  · intro g hg
    simp only [nb, mem_filter] at hg
    obtain ⟨-, -, -, p, hpe, hpg⟩ := hK _ _ hg.1.2
    exact ⟨p, mem_inter.2 ⟨hpe, mem_biUnion.2
      ⟨g, mem_filter.2 ⟨hg.1.1, hg.2⟩, hpg⟩⟩, hpg⟩
  · intro p hp g hg h hh
    simp only [nb, Set.mem_ofPred_eq, mem_filter] at hg hh
    have hpt : t ≠ p := fun h => ht (h ▸ (mem_inter.1 hp).1)
    exact lin_eq hH (hA hg.1.1.1) (hA hh.1.1.1) hpt hg.1.2 hg.2 hh.1.2 hh.2

lemma step [Fintype V] {H : Finset (Finset V)} (hH : IsLinearTripleSystem H)
    {K : Finset (Finset V × Finset V)} (hK : Crossing H K) (hc : TriClosed H K)
    {A : Finset (Finset V)} (hA : A ⊆ H) {x : Finset V} (hx : x ∈ H) (hxA : x ∉ A)
    {v : V} (hvx : v ∈ x) (hvA : ∀ g ∈ A, v ∉ g) :
    linkScore K A + 5 * (nb K A x).card ≤ linkScore K (insert x A) ∧
      pairTotal K (insert x A) = pairTotal K A + 2 * (nb K A x).card := by
  have hxx : (x, x) ∉ K := fun h => (hK _ _ h).2.2.1 rfl
  have hnx : nb K (insert x A) x = nb K A x := by simp [nb, filter_insert, hxx]
  have hng : ∀ g, nb K (insert x A) g
      = if (g, x) ∈ K then insert x (nb K A g) else nb K A g := by
    intro g
    simp [nb, filter_insert]
  have hsym : ∀ g, (x, g) ∈ K ↔ (g, x) ∈ K :=
    fun g => ⟨fun h => (hc _ _ h).1, fun h => (hc _ _ h).1⟩
  have hxn : ∀ g, x ∉ nb K A g := fun g h => hxA (mem_filter.1 h).1
  have hL : nb K A x = A.filter (fun g => (g, x) ∈ K) := by simp only [nb, hsym]
  have star : ∀ g ∈ A, (g, x) ∈ K →
      ∑ t ∈ gᶜ, wt (dg K A g t) + ∑ t ∈ g ∩ xᶜ, dg K A x t
        ≤ ∑ t ∈ gᶜ, wt (dg K (insert x A) g t) + 1 := by
    intro g hg hgx
    have hxg := (hsym g).2 hgx
    have hgn := hng g
    rw [ite_eq_left hgx] at hgn
    obtain ⟨-, -, hne, p, hpg, hpx⟩ := hK _ _ hgx
    have hvg := hvA g hg
    obtain ⟨b, hb, hbv⟩ : ∃ b ∈ x \ g, b ≠ v := by
      apply exists_mem_ne
      have a1 := card_sdiff_add_card_inter x g
      have a2 := hH.2 x hx g (hA hg) hne.symm
      have a3 := hH.1 x hx
      omega
    rw [mem_sdiff] at hb
    have hxeq : ({v, b, p} : Finset V) = x := by
      apply eq_of_subset_of_card_le
      · intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        exacts [hvx, hb.1, hpx]
      · rw [hH.1 x hx, card_eq_three.2 ⟨v, b, p, hbv.symm, fun h => hvg (h ▸ hpg),
          fun h => hb.2 (h ▸ hpg), rfl⟩]
    have hdb : ∀ t, dg K (insert x A) g t = dg K A g t + if t ∈ x then 1 else 0 := by
      intro t
      unfold dg
      rw [hgn, filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (fun h => hxn g (mem_filter.1 h).1)]
      · rfl
    have h3 : dg K A g b + 1 ≤ 3 := by
      have h := dg_le hH hK (insert_subset hx hA) hb.2
      rw [hdb, ite_eq_left hb.1] at h
      exact h.trans ((card_le_card inter_subset_left).trans (hH.1 g (hA hg)).le)
    have h0 : dg K A g v = 0 := by
      rw [dg, card_eq_zero, filter_eq_empty_iff]
      exact fun h hh => hvA h (mem_filter.1 hh).1
    have hinc : ∑ t ∈ gᶜ, (wt (dg K A g t) + ((if t = v then 2 else 0)
        + if t = b then dg K A g b - 1 else 0)) ≤ ∑ t ∈ gᶜ, wt (dg K (insert x A) g t) := by
      refine sum_le_sum fun t _ => ?_
      rw [hdb]
      by_cases h1 : t = v
      · subst h1
        rw [h0, ite_eq_left rfl, ite_eq_right hbv.symm, ite_eq_left hvx]
        simp [wt]
      · by_cases h2 : t = b
        · subst h2
          rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left hb.1]
          unfold wt
          split_ifs <;> omega
        · rw [ite_eq_right h1, ite_eq_right h2]
          unfold wt
          split_ifs <;> omega
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq',
      ite_eq_left (mem_compl.2 hvg), ite_eq_left (mem_compl.2 hb.2)] at hinc
    have hQ : ∑ t ∈ g ∩ xᶜ, dg K A x t ≤ 2 + dg K A g b := by
      have h := dc (nb K A x) (g ∩ xᶜ)
      change ∑ t ∈ g ∩ xᶜ, dg K A x t = _ at h
      have hgL : g ∈ nb K A x := mem_filter.2 ⟨hg, hxg⟩
      rw [h, ← add_sum_erase _ _ hgL]
      refine add_le_add ?_ ?_
      · have a1 : g ∩ (g ∩ xᶜ) ⊆ g.erase p := by
          intro y hy
          simp only [mem_inter, mem_compl] at hy
          exact mem_erase.2 ⟨fun h => hy.2.2 (h ▸ hpx), hy.1⟩
        have a2 := card_le_card a1
        rw [card_erase_of_mem hpg, hH.1 g (hA hg)] at a2
        exact a2
      · have a1 : ∀ h ∈ (nb K A x).erase g, (h ∩ (g ∩ xᶜ)).card
            ≤ if (g, h) ∈ K ∧ b ∈ h then 1 else 0 := by
          intro h hh
          rw [mem_erase, nb, mem_filter] at hh
          obtain ⟨hhg, hhA, hxh⟩ := hh
          rcases eq_empty_or_nonempty (h ∩ (g ∩ xᶜ)) with he | ⟨r, hr⟩
          · rw [he]
            simp
          · simp only [mem_inter, mem_compl] at hr
            obtain ⟨hrh, hrg, hrx⟩ := hr
            obtain ⟨-, -, -, q, hqx, hqh⟩ := hK _ _ hxh
            have hqg : q ∉ g := fun hqg => hhg (lin_eq hH (hA hhA) (hA hg)
              (fun h : q = r => hrx (h ▸ hqx)) hqh hrh hqg hrg)
            have hph : p ∉ h := fun hph => hhg (lin_eq hH (hA hhA) (hA hg)
              (fun h : p = r => hrx (h ▸ hpx)) hph hrh hpg hrg)
            have hqb : q = b := by
              rw [← hxeq] at hqx
              simp only [mem_insert, mem_singleton] at hqx
              rcases hqx with h1 | h1 | h1
              · exact absurd (h1 ▸ hqh) (hvA h hhA)
              · exact h1
              · exact absurd (h1 ▸ hpg) hqg
            have hgh : (g, h) ∈ K := (hc _ _ hgx).2 h (hA hhA)
              ⟨⟨p, hpg, hpx, hph⟩, ⟨r, hrg, hrh, hrx⟩, ⟨q, hqx, hqh, hqg⟩⟩
            rw [ite_eq_left ⟨hgh, hqb ▸ hqh⟩]
            refine (card_le_card ?_).trans (hH.2 h (hA hhA) g (hA hg) hhg)
            exact inter_subset_inter_left inter_subset_left
        refine (sum_le_sum a1).trans ?_
        rw [← card_filter]
        refine card_le_card fun h hh => ?_
        simp only [nb, mem_filter, mem_erase] at hh ⊢
        exact ⟨⟨hh.1.2.1, hh.2.1⟩, hh.2.2⟩
    omega
  have hrest : linkScore K A + ∑ g ∈ nb K A x, ∑ t ∈ g ∩ xᶜ, dg K A x t
      ≤ ∑ g ∈ A, ∑ t ∈ gᶜ, wt (dg K (insert x A) g t) + (nb K A x).card := by
    rw [hL, card_filter, sum_filter, linkScore, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun g hg => ?_
    by_cases hgx : (g, x) ∈ K
    · rw [ite_eq_left hgx, ite_eq_left hgx]
      exact star g hg hgx
    · rw [ite_eq_right hgx, ite_eq_right hgx]
      have h := hng g
      rw [ite_eq_right hgx] at h
      simp only [dg, h, le_refl]
  have hsq : ∑ t ∈ xᶜ, dg K A x t * dg K A x t = ∑ g ∈ nb K A x, ∑ t ∈ g ∩ xᶜ, dg K A x t :=
    dcw (nb K A x) xᶜ (dg K A x)
  have hlin : ∑ t ∈ xᶜ, dg K A x t = 2 * (nb K A x).card := by
    have h := dc (nb K A x) xᶜ
    change ∑ t ∈ xᶜ, dg K A x t = _ at h
    rw [h, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun g hg => ?_
    rw [nb, mem_filter] at hg
    obtain ⟨-, -, hne, p, hpx, hpg⟩ := hK _ _ hg.2
    have a1 := card_sdiff_add_card_inter g x
    have a2 := hH.2 g (hA hg.1) x hx hne.symm
    have a3 := hH.1 g (hA hg.1)
    have a4 : 0 < (g ∩ x).card := card_pos.2 ⟨p, mem_inter.2 ⟨hpg, hpx⟩⟩
    rw [← sdiff_eq_inter_compl]
    omega
  have hpt : ∑ t ∈ xᶜ, 3 * dg K A x t
      ≤ ∑ t ∈ xᶜ, (wt (dg K A x t) + dg K A x t * dg K A x t) := by
    refine sum_le_sum fun t _ => ?_
    generalize dg K A x t = d
    unfold wt
    split_ifs with h1 h2 h2
    · nlinarith
    · have : d = 1 ∨ d = 2 := by omega
      rcases this with rfl | rfl <;> norm_num
    · omega
    · have : d = 0 := by omega
      subst this
      norm_num
  rw [← mul_sum, sum_add_distrib, hsq, hlin] at hpt
  have hdx : ∀ t, dg K (insert x A) x t = dg K A x t := fun t => by rw [dg, hnx, dg]
  constructor
  · rw [linkScore, linkScore, sum_insert hxA]
    rw [linkScore] at hrest
    simp only [hdx]
    omega
  · rw [pairTotal, pairTotal, sum_insert hxA, hnx]
    have h : ∑ g ∈ A, (nb K (insert x A) g).card
        = ∑ g ∈ A, ((nb K A g).card + if (g, x) ∈ K then 1 else 0) := by
      refine sum_congr rfl fun g _ => ?_
      rw [hng]
      split_ifs with h
      · rw [card_insert_of_notMem (hxn g)]
      · rfl
    rw [h, sum_add_distrib, ← card_filter, ← hL]
    omega

lemma three_le [Fintype V] {H : Finset (Finset V)} (hH : IsLinearTripleSystem H) {k : ℕ}
    (hs : SparseBelow H k) {K : Finset (Finset V × Finset V)} (hK : Crossing H K)
    {A : Finset (Finset V)} (hA : A ⊆ H) (hAk : A.card < k)
    (hU : (A.biUnion id).card = A.card + 3) :
    ∑ e ∈ A, (eᶜ.filter (fun t => 3 ≤ dg K A e t)).card + (A.card + 3)
      + ((A.biUnion id).filter (fun t => 2 ≤ (A.filter (fun e => t ∈ e)).card)).card
      ≤ 3 * A.card := by
  set U := A.biUnion id with hUdef
  have h1 : ∑ e ∈ A, (eᶜ.filter (fun t => 3 ≤ dg K A e t)).card
      ≤ ∑ t ∈ U, (A.filter (fun e => t ∉ e ∧ 3 ≤ dg K A e t)).card := by
    have h : ∀ e ∈ A, (eᶜ.filter (fun t => 3 ≤ dg K A e t)).card
        ≤ (U.filter (fun t => t ∉ e ∧ 3 ≤ dg K A e t)).card := by
      intro e _
      refine card_le_card fun t ht => ?_
      rw [mem_filter, mem_compl] at ht
      refine mem_filter.2 ⟨?_, ht⟩
      obtain ⟨g, hg⟩ := card_pos.1 (show 0 < dg K A e t by omega)
      simp only [nb, mem_filter] at hg
      exact mem_biUnion.2 ⟨g, hg.1.1, hg.2⟩
    refine (sum_le_sum h).trans (le_of_eq ?_)
    simp_rw [card_filter]
    exact sum_comm
  have h2 : ∑ t ∈ U, (A.filter (fun e => t ∈ e)).card = 3 * A.card := by
    rw [dc, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he => ?_
    rw [inter_eq_left.2 (show e ⊆ U from subset_biUnion_of_mem id he), hH.1 e (hA he)]
  have h3 : ∑ t ∈ U, ((A.filter (fun e => t ∉ e ∧ 3 ≤ dg K A e t)).card + 1
      + if 2 ≤ (A.filter (fun e => t ∈ e)).card then 1 else 0)
      ≤ ∑ t ∈ U, (A.filter (fun e => t ∈ e)).card := by
    refine sum_le_sum fun t ht => ?_
    obtain ⟨g, hg, htg⟩ := mem_biUnion.1 ht
    have hpos : 0 < (A.filter (fun e => t ∈ e)).card :=
      card_pos.2 ⟨g, mem_filter.2 ⟨hg, htg⟩⟩
    rcases eq_empty_or_nonempty (A.filter (fun e => t ∉ e ∧ 3 ≤ dg K A e t)) with he | hne
    · rw [he, card_empty]
      split_ifs <;> omega
    · set St := A.filter (fun e => t ∈ e) with hSt
      set B := A.filter (fun e => t ∉ e ∧ 3 ≤ dg K A e t) with hB
      have hfull : ∀ e ∈ B, 3 ≤ (e ∩ St.biUnion id).card := fun e he =>
        (mem_filter.1 he).2.2.trans (dg_le hH hK hA (mem_filter.1 he).2.1)
      have hdis : Disjoint St B := by
        rw [disjoint_left]
        exact fun e h1 h2 => (mem_filter.1 h2).2.1 (mem_filter.1 h1).2
      have hsubA : St ∪ B ⊆ A :=
        union_subset (filter_subset _ _) (filter_subset _ _)
      have hcardA := card_le_card hsubA
      rw [card_union_of_disjoint hdis] at hcardA
      have hBpos := hne.card_pos
      have hsp := hs (St ∪ B) (hsubA.trans hA)
        (by rw [card_union_of_disjoint hdis]; omega)
        (by rw [card_union_of_disjoint hdis]; omega)
      rw [card_union_of_disjoint hdis] at hsp
      have hsubU : (St ∪ B).biUnion id ⊆ insert t (St.biUnion (fun e => e.erase t)) := by
        have hst : St.biUnion id ⊆ insert t (St.biUnion (fun e => e.erase t)) := by
          intro y hy
          obtain ⟨e, he, hye⟩ := mem_biUnion.1 hy
          by_cases hyt : y = t
          · exact mem_insert.2 (Or.inl hyt)
          · exact mem_insert_of_mem
              (mem_biUnion.2 ⟨e, he, mem_erase.2 ⟨hyt, hye⟩⟩)
        refine biUnion_subset.2 fun e he => ?_
        rcases mem_union.1 he with he | he
        · exact (subset_biUnion_of_mem id he).trans hst
        · have h := eq_of_subset_of_card_le (inter_subset_left (s₁ := e)
            (s₂ := St.biUnion id)) (by
              rw [hH.1 e (hA (mem_filter.1 he).1)]; exact hfull e he)
          exact (inter_eq_left.1 h).trans hst
      have a1 := (card_le_card hsubU).trans (card_insert_le _ _)
      have a2 : (St.biUnion (fun e => e.erase t)).card ≤ St.card * 2 := by
        refine card_biUnion_le_card_mul _ _ _ fun e he => ?_
        rw [card_erase_of_mem (mem_filter.1 he).2,
          hH.1 e (hA (mem_filter.1 he).1)]
      split_ifs <;> omega
  rw [sum_add_distrib, sum_add_distrib, ← card_filter,
    ← card_eq_sum_ones, h2, hU] at h3
  omega

lemma leave {H : Finset (Finset V)} {K : Finset (Finset V × Finset V)} (hc : TriClosed H K)
    (hmin : ∀ K₁ ⊆ K, K₁.Nonempty → TriClosed H K₁ → K₁ = K) (A : Finset (Finset V))
    (h0 : ∃ e ∈ A, ∃ g ∈ A, (e, g) ∈ K) (h1 : ∃ e g, (e, g) ∈ K ∧ ¬ (e ∈ A ∧ g ∈ A)) :
    ∃ e ∈ A, ∃ g ∈ A, ∃ h ∈ H, h ∉ A ∧ (e, g) ∈ K ∧ Tri e g h := by
  by_contra hno
  obtain ⟨e, he, g, hg, heg⟩ := h0
  obtain ⟨e', g', h', hn⟩ := h1
  have h := hmin (K.filter fun p => p.1 ∈ A ∧ p.2 ∈ A) (filter_subset _ _)
    ⟨(e, g), mem_filter.2 ⟨heg, he, hg⟩⟩ (by
      intro e g h
      simp only [mem_filter] at h ⊢
      obtain ⟨h, h1, h2⟩ := h
      refine ⟨⟨(hc _ _ h).1, h2, h1⟩, fun x hx ht => ⟨(hc _ _ h).2 x hx ht, h1, ?_⟩⟩
      by_contra hxA
      exact hno ⟨e, h1, g, h2, x, hx, hxA, h, ht⟩)
  rw [← h] at h'
  exact hn (mem_filter.1 h').2

lemma half [Fintype V] {H : Finset (Finset V)} (hH : IsLinearTripleSystem H)
    {K : Finset (Finset V × Finset V)} (hK : Crossing H K) {A : Finset (Finset V)}
    {e g : Finset V} (hg : g ∈ A) (heg : (e, g) ∈ K) : 4 ≤ ∑ t ∈ eᶜ, wt (dg K A e t) := by
  obtain ⟨he, hg', hne, -⟩ := hK _ _ heg
  have a1 := card_sdiff_add_card_inter g e
  have a2 := hH.2 g hg' e he hne.symm
  have a3 := hH.1 g hg'
  have h1 : ∑ t ∈ g \ e, 2 ≤ ∑ t ∈ g \ e, wt (dg K A e t) := by
    refine sum_le_sum fun t ht => ?_
    have : 1 ≤ dg K A e t := card_pos.2 ⟨g, mem_filter.2
      ⟨mem_filter.2 ⟨hg, heg⟩, (mem_sdiff.1 ht).1⟩⟩
    rw [wt, ite_eq_left this]
    omega
  have h2 : ∑ t ∈ g \ e, wt (dg K A e t) ≤ ∑ t ∈ eᶜ, wt (dg K A e t) :=
    sum_le_sum_of_subset fun t ht => mem_compl.2 (mem_sdiff.1 ht).2
  rw [sum_const, smul_eq_mul] at h1
  omega

lemma grow [Fintype V] {H : Finset (Finset V)} (hH : IsLinearTripleSystem H) {k : ℕ}
    (hk : 7 ≤ k) (hfree : ¬ HasConfiguration H k) (hs : SparseBelow H k)
    {K : Finset (Finset V × Finset V)} (hK : Crossing H K) (hc : TriClosed H K) (hne : K.Nonempty)
    (hmin : ∀ K₁ ⊆ K, K₁.Nonempty → TriClosed H K₁ → K₁ = K) :
    ∃ A ⊆ H, 2 ≤ A.card ∧ A.card < k ∧ (A.biUnion id).card = A.card + 3 ∧
      (∀ e ∈ A, ∃ g, (e, g) ∈ K) ∧ (∀ e g, (e, g) ∈ K → e ∈ A ∧ g ∈ A) ∧
      5 * pairTotal K A + 6 ≤ 2 * linkScore K A := by
  classical
  let P : Finset (Finset V) → Prop := fun A => 2 ≤ A.card ∧ A.card < k ∧
    (A.biUnion id).card ≤ A.card + 3 ∧ (∀ e ∈ A, ∃ g, (e, g) ∈ K) ∧
    (∃ e ∈ A, ∃ g ∈ A, (e, g) ∈ K) ∧ 5 * pairTotal K A + 6 ≤ 2 * linkScore K A
  have base : ∃ A ⊆ H, P A := by
    obtain ⟨⟨e, g⟩, heg⟩ := hne
    have hge := (hc _ _ heg).1
    obtain ⟨he, hg, hne', p, hpe, hpg⟩ := hK _ _ heg
    have hcard := card_pair hne'
    refine ⟨{e, g}, insert_subset he (singleton_subset_iff.2 hg), by omega, by omega,
      ?_, ?_, ⟨e, by simp, g, by simp, heg⟩, ?_⟩
    · have a1 := card_union_add_card_inter e g
      have a2 : 0 < (e ∩ g).card := card_pos.2 ⟨p, mem_inter.2 ⟨hpe, hpg⟩⟩
      have a3 := hH.1 e he
      have a4 := hH.1 g hg
      have a5 : ({e, g} : Finset (Finset V)).biUnion id = e ∪ g := by
        simp [biUnion_insert]
      rw [a5]
      omega
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [⟨g, heg⟩, ⟨e, hge⟩]
    · have b1 := half hH hK (A := {e, g}) (by simp) heg
      have b2 := half hH hK (A := {e, g}) (by simp) hge
      have c1 : (nb K {e, g} e).card ≤ 1 := by
        rw [← card_singleton g]
        refine card_le_card fun x hx => ?_
        simp only [nb, mem_filter, mem_insert, mem_singleton] at hx ⊢
        exact hx.1.resolve_left fun h => (hK _ _ hx.2).2.2.1 h.symm
      have c2 : (nb K {e, g} g).card ≤ 1 := by
        rw [← card_singleton e]
        refine card_le_card fun x hx => ?_
        simp only [nb, mem_filter, mem_insert, mem_singleton] at hx ⊢
        exact hx.1.resolve_right fun h => (hK _ _ hx.2).2.2.1 h.symm
      rw [pairTotal, linkScore, sum_pair hne', sum_pair hne']
      omega
  obtain ⟨A₀, hA₀, hP₀⟩ := base
  obtain ⟨A, hAP, hmax⟩ := exists_max_image (H.powerset.filter P) card
    ⟨A₀, mem_filter.2 ⟨mem_powerset.2 hA₀, hP₀⟩⟩
  rw [mem_filter, mem_powerset] at hAP
  obtain ⟨hAH, h2, hAk, hU, hAK, h0, hsc⟩ := hAP
  refine ⟨A, hAH, h2, hAk, le_antisymm hU (hs A hAH h2 hAk), hAK, ?_, hsc⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨e₁, g₁, h₁, h₁'⟩ := hcon
  obtain ⟨e, he, g, hg, x, hx, hxA, heg, htri⟩ :=
    leave hc hmin A h0 ⟨e₁, g₁, h₁, fun h => h₁' h.1 h.2⟩
  have hex := (hc _ _ heg).2 x hx htri
  obtain ⟨-, ⟨q, hqe, hqx, hqg⟩, ⟨r, hrg, hrx, hre⟩⟩ := htri
  have hcard := card_insert_of_notMem hxA
  have hunion := card_union_add_card_inter x (A.biUnion id)
  have hx3 := hH.1 x hx
  have hins : (insert x A).biUnion id = x ∪ A.biUnion id := by simp [biUnion_insert]
  have h2' : 1 < (x ∩ A.biUnion id).card := by
    refine one_lt_card.2 ⟨q, ?_, r, ?_, fun h => hqg (h ▸ hrg)⟩
    · exact mem_inter.2 ⟨hqx, mem_biUnion.2 ⟨e, he, hqe⟩⟩
    · exact mem_inter.2 ⟨hrx, mem_biUnion.2 ⟨g, hg, hrg⟩⟩
  have hinsH := insert_subset hx hAH
  have hlt : A.card + 1 < k := by
    by_contra h
    exact hfree ⟨insert x A, hinsH, by omega, by rw [hins]; omega⟩
  have hsp := hs (insert x A) hinsH (by omega) (by omega)
  rw [hins] at hsp
  obtain ⟨v, hv⟩ : (x \ A.biUnion id).Nonempty := by
    have := card_sdiff_add_card_inter x (A.biUnion id)
    exact card_pos.1 (by omega)
  rw [mem_sdiff] at hv
  obtain ⟨s1, s2⟩ := step hH hK hc hAH hx hxA hv.1
    (fun g hg h => hv.2 (mem_biUnion.2 ⟨g, hg, h⟩))
  have hPx : P (insert x A) := by
    refine ⟨by omega, by omega, by rw [hins]; omega, ?_,
      ⟨e, mem_insert_of_mem he, g, mem_insert_of_mem hg, heg⟩, by omega⟩
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact ⟨e, (hc _ _ hex).1⟩
    · exact hAK y hy
  have := hmax _ (mem_filter.2 ⟨mem_powerset.2 hinsH, hPx⟩)
  omega

lemma two_deg {H : Finset (Finset V)} (hH : IsLinearTripleSystem H)
    {K : Finset (Finset V × Finset V)} (hK : Crossing H K) (hc : TriClosed H K)
    (hmin : ∀ K₁ ⊆ K, K₁.Nonempty → TriClosed H K₁ → K₁ = K)
    {A : Finset (Finset V)} (hA : A ⊆ H) (hU : (A.biUnion id).card = A.card + 3)
    (hAK : ∀ e ∈ A, ∃ g, (e, g) ∈ K) (hKA : ∀ e g, (e, g) ∈ K → e ∈ A ∧ g ∈ A)
    (h3 : 3 ≤ A.card) {q : ℕ}
    (hq : ((A.biUnion id).filter (fun t => 2 ≤ (A.filter (fun e => t ∈ e)).card)).card = q) :
    3 ≤ q ∧ (5 ≤ A.card → 5 ≤ q) := by
  set U := A.biUnion id with hUdef
  set Q := U.filter (fun t => 2 ≤ (A.filter (fun e => t ∈ e)).card) with hQ
  have hmem : ∀ t, ∀ e ∈ A, ∀ g ∈ A, e ≠ g → t ∈ e → t ∈ g → t ∈ Q := by
    intro t e he g hg hne hte htg
    refine mem_filter.2 ⟨mem_biUnion.2 ⟨e, he, hte⟩, ?_⟩
    exact one_lt_card.2 ⟨e, mem_filter.2 ⟨he, hte⟩, g,
      mem_filter.2 ⟨hg, htg⟩, hne⟩
  have hc2 : ∀ e ∈ A, 2 ≤ (e ∩ Q).card := by
    intro e he
    obtain ⟨g, heg⟩ := hAK e he
    have hg := (hKA _ _ heg).2
    have hne := (hK _ _ heg).2.2.1
    obtain ⟨e₁, he₁, g₁, hg₁, h, hh, hhn, h₁, htri⟩ := leave hc hmin {e, g}
      ⟨e, by simp, g, by simp, heg⟩ (by
        by_contra hno
        push Not at hno
        have : A ⊆ {e, g} := fun y hy => by
          obtain ⟨z, hz⟩ := hAK y hy
          exact (hno y z hz).1
        have a1 := card_le_card this
        rw [card_pair hne] at a1
        omega)
    have hhA := (hKA _ _ ((hc _ _ h₁).2 h hh htri)).2
    have hne₁ := (hK _ _ h₁).2.2.1
    simp only [mem_insert, mem_singleton, not_or] at he₁ hg₁ hhn
    have key : ∃ p q, p ∈ e ∧ p ∈ g ∧ p ∉ h ∧ q ∈ e ∧ q ∈ h := by
      obtain ⟨⟨p, p1, p2, p3⟩, ⟨q, q1, q2, q3⟩, ⟨r, r1, r2, r3⟩⟩ := htri
      rcases he₁ with rfl | rfl
      · rcases hg₁ with rfl | rfl
        · exact absurd rfl hne₁
        · exact ⟨p, q, p1, p2, p3, q1, q2⟩
      · rcases hg₁ with rfl | rfl
        · exact ⟨p, r, p2, p1, p3, r1, r2⟩
        · exact absurd rfl hne₁
    obtain ⟨p, q, p1, p2, p3, q1, q2⟩ := key
    refine one_lt_card.2 ⟨p, mem_inter.2 ⟨p1, hmem p e he g hg hne p1 p2⟩, q,
      mem_inter.2 ⟨q1, hmem q e he h hhA (Ne.symm hhn.1) q1 q2⟩, fun h => p3 (h ▸ q2)⟩
  have s1 : ∑ e ∈ A, (e ∩ Q).card + 3 = 2 * A.card + q := by
    have a1 : ∑ t ∈ U, (A.filter (fun e => t ∈ e)).card = 3 * A.card := by
      rw [dc, mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun e he => ?_
      rw [inter_eq_left.2 (show e ⊆ U from subset_biUnion_of_mem id he), hH.1 e (hA he)]
    have a2 := sum_filter_add_sum_filter_not U
      (fun t => 2 ≤ (A.filter (fun e => t ∈ e)).card) (fun t => (A.filter (fun e => t ∈ e)).card)
    have a3 := card_filter_add_card_filter_not (s := U)
      (fun t => 2 ≤ (A.filter (fun e => t ∈ e)).card)
    have a4 : ∑ t ∈ U.filter (fun t => ¬ 2 ≤ (A.filter (fun e => t ∈ e)).card),
        (A.filter (fun e => t ∈ e)).card
        = (U.filter (fun t => ¬ 2 ≤ (A.filter (fun e => t ∈ e)).card)).card := by
      rw [card_eq_sum_ones (U.filter _)]
      refine sum_congr rfl fun t ht => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      obtain ⟨e, he, hte⟩ := mem_biUnion.1 h1
      have : 0 < (A.filter (fun e => t ∈ e)).card :=
        card_pos.2 ⟨e, mem_filter.2 ⟨he, hte⟩⟩
      omega
    have a5 := dc A Q
    rw [← hQ] at a2 a3
    omega
  have s2 := pairs_le hH hA Q
  have s3 : ∑ e ∈ A, ((e ∩ Q).card * (e ∩ Q).card - (e ∩ Q).card) + 6 * A.card
      = 4 * ∑ e ∈ A, (e ∩ Q).card := by
    rw [mul_comm 6, ← smul_eq_mul, ← sum_const, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun e he => ?_
    have b1 := hc2 e he
    have b2 := (card_le_card (inter_subset_left (s₁ := e) (s₂ := Q))).trans
      (hH.1 e (hA he)).le
    have : (e ∩ Q).card = 2 ∨ (e ∩ Q).card = 3 := by omega
    rcases this with h | h <;> simp [h]
  have s4 : ∑ e ∈ A, 2 ≤ ∑ e ∈ A, (e ∩ Q).card := sum_le_sum hc2
  rw [sum_const, smul_eq_mul] at s4
  rw [hq] at s2
  refine ⟨by omega, fun h5 => ?_⟩
  by_contra hlt
  have : q = 3 ∨ q = 4 := by omega
  rcases this with rfl | rfl <;> omega

lemma block [Fintype V] {H : Finset (Finset V)} (hH : IsLinearTripleSystem H) {s : ℕ}
    (hfree : ¬ HasConfiguration H (7 + s)) (hs : SparseBelow H (7 + s))
    {K : Finset (Finset V × Finset V)} (hK : Crossing H K) (hc : TriClosed H K) (hne : K.Nonempty)
    (hmin : ∀ K₁ ⊆ K, K₁.Nonempty → TriClosed H K₁ → K₁ = K) :
    (9 * s + 32) * K.card ≤ (8 * s + 26) * reach H K := by
  obtain ⟨A, hA, h2, hAk, hU, hAK, hKA, hsc⟩ := grow hH (by omega) hfree hs hK hc hne hmin
  have hN := three_le hH hs hK hA hAk hU
  have hn2 := fun h3 => two_deg hH hK hc hmin hA hU hAK hKA h3 rfl
  set q := ((A.biUnion id).filter (fun t => 2 ≤ (A.filter (fun e => t ∈ e)).card)).card
  set N := ∑ e ∈ A, (eᶜ.filter (fun t => 3 ≤ dg K A e t)).card
  have hscore : linkScore K A = 2 * ∑ e ∈ A, (eᶜ.filter (fun t => 1 ≤ dg K A e t)).card + N := by
    rw [linkScore, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [wt]
    rw [sum_add_distrib, ← mul_sum, ← card_filter, ← card_filter]
  set Y := ∑ e ∈ A, (eᶜ.filter (fun t => 1 ≤ dg K A e t)).card with hY
  have hkap : pairTotal K A + A.card ≤ Y := by
    rw [pairTotal, card_eq_sum_ones, ← sum_add_distrib]
    refine sum_le_sum fun e he => ?_
    obtain ⟨g, heg⟩ := hAK e he
    have hen : e ∉ nb K A e := fun h => (hK _ _ (mem_filter.1 h).2).2.2.1 rfl
    have hsub : insert e (nb K A e) ⊆ A := insert_subset he (filter_subset _ _)
    have hpos : 0 < (nb K A e).card :=
      card_pos.2 ⟨g, mem_filter.2 ⟨(hKA _ _ heg).2, heg⟩⟩
    have hci := card_insert_of_notMem hen
    have hle := card_le_card hsub
    have hsp := hs _ (hsub.trans hA) (by omega) (by omega)
    have hun : (insert e (nb K A e)).biUnion id ⊆ e ∪ eᶜ.filter (fun t => 1 ≤ dg K A e t) := by
      intro t ht
      obtain ⟨g, hg, htg⟩ := mem_biUnion.1 ht
      by_cases hte : t ∈ e
      · exact mem_union_left _ hte
      · rcases mem_insert.1 hg with rfl | hg
        · exact absurd htg hte
        · exact mem_union_right _ (mem_filter.2 ⟨mem_compl.2 hte,
            card_pos.2 ⟨g, mem_filter.2 ⟨hg, htg⟩⟩⟩)
    have a1 := (card_le_card hun).trans (card_union_le _ _)
    rw [hH.1 e (hA he)] at a1
    omega
  have hKc : K.card = pairTotal K A := by
    have h : K = (A ×ˢ A).filter (fun p => p ∈ K) := by
      ext ⟨e, g⟩
      simp only [mem_filter, mem_product]
      exact ⟨fun h => ⟨hKA e g h, h⟩, fun h => h.2⟩
    rw [h, card_filter, sum_product, pairTotal]
    refine sum_congr rfl fun e _ => ?_
    rw [nb, card_filter]
    refine sum_congr rfl fun g hg => ?_
    rw [← h]
  have hYr : Y ≤ reach H K := by
    refine le_trans (sum_le_sum fun e _ => card_le_card fun t ht => ?_)
      (sum_le_sum_of_subset hA)
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    obtain ⟨g, hg⟩ := card_pos.1 h2
    simp only [nb, mem_filter] at hg
    exact mem_filter.2 ⟨h1, g, hg.1.2, hg.2⟩
  rw [hKc]
  refine le_trans ?_ (Nat.mul_le_mul_left _ hYr)
  obtain ⟨κ, hκ⟩ := Nat.exists_eq_add_of_le (show pairTotal K A ≤ Y by omega)
  have hbr : 22 * A.card ≤ (12 + 2 * q) * (6 + s) := by
    rcases Nat.lt_or_ge A.card 5 with h5 | h5
    · rcases Nat.lt_or_ge A.card 3 with h3 | h3
      · nlinarith
      · have := (hn2 h3).1
        nlinarith
    · have := (hn2 (by omega)).2 h5
      nlinarith
  have hP : pairTotal K A + 12 + 2 * q ≤ 4 * κ + 4 * A.card := by omega
  have hfκ : A.card ≤ κ := by omega
  have e1 := Nat.mul_le_mul_right (6 + s) hP
  have e2 := Nat.mul_le_mul_right (4 * s + 2) hfκ
  rw [hκ]
  nlinarith

lemma all_blocks [Fintype V] {H : Finset (Finset V)} (hH : IsLinearTripleSystem H) {s : ℕ}
    (hfree : ¬ HasConfiguration H (7 + s)) (hs : SparseBelow H (7 + s))
    (K : Finset (Finset V × Finset V)) : Crossing H K → TriClosed H K →
    (9 * s + 32) * K.card ≤ (8 * s + 26) * reach H K := by
  induction K using strongInduction with
  | H K ih =>
    intro hK hc
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    by_cases hmin : ∀ K₁ ⊆ K, K₁.Nonempty → TriClosed H K₁ → K₁ = K
    · exact block hH hfree hs hK hc hne hmin
    · push Not at hmin
      obtain ⟨K₁, h1, hn1, hc1, hne1⟩ := hmin
      have hK1 : Crossing H K₁ := fun e g h => hK e g (h1 h)
      have hK2 : Crossing H (K \ K₁) := fun e g h => hK e g (mem_sdiff.1 h).1
      have hc2 : TriClosed H (K \ K₁) := by
        intro e g h
        rw [mem_sdiff] at h
        refine ⟨mem_sdiff.2 ⟨(hc _ _ h.1).1, fun h' => h.2 (hc1 _ _ h').1⟩,
          fun x hx ht => mem_sdiff.2 ⟨(hc _ _ h.1).2 x hx ht, fun h' => h.2 ?_⟩⟩
        obtain ⟨t1, t2, r, r1, r2, r3⟩ := ht
        exact (hc1 _ _ h').2 g (hK _ _ h.1).2.1 ⟨t2, t1, r, r2, r1, r3⟩
      have i1 := ih K₁ (h1.ssubset_of_ne hne1) hK1 hc1
      have i2 := ih (K \ K₁) (sdiff_ssubset h1 hn1) hK2 hc2
      have hcard := card_sdiff_add_card_eq_card h1
      have hr : reach H K₁ + reach H (K \ K₁) ≤ reach H K := by
        unfold reach
        rw [← sum_add_distrib]
        refine sum_le_sum fun e he => ?_
        rw [← card_union_of_disjoint]
        · refine card_le_card (union_subset ?_ ?_)
          · exact fun t ht => by
              obtain ⟨h, g, hg, htg⟩ := mem_filter.1 ht
              exact mem_filter.2 ⟨h, g, h1 hg, htg⟩
          · exact fun t ht => by
              obtain ⟨h, g, hg, htg⟩ := mem_filter.1 ht
              exact mem_filter.2 ⟨h, g, (mem_sdiff.1 hg).1, htg⟩
        · rw [disjoint_left]
          intro t ht ht'
          obtain ⟨h, g, hg, htg⟩ := mem_filter.1 ht
          obtain ⟨-, g', hg', htg'⟩ := mem_filter.1 ht'
          rw [mem_compl] at h
          rw [mem_sdiff] at hg'
          obtain ⟨-, hgH, -, p, hpe, hpg⟩ := hK1 _ _ hg
          obtain ⟨-, hgH', -, r, hre, hrg⟩ := hK _ _ hg'.1
          have hgg : g ≠ g' := fun h => hg'.2 (h ▸ hg)
          refine hg'.2 ((hc1 _ _ hg).2 g' hgH' ⟨⟨p, hpe, hpg, fun h' => hgg ?_⟩,
            ⟨r, hre, hrg, fun h' => hgg ?_⟩, ⟨t, htg, htg', h⟩⟩)
          · exact lin_eq hH hgH hgH' (fun h'' : p = t => h (h'' ▸ hpe)) hpg htg h' htg'
          · exact lin_eq hH hgH hgH' (fun h'' : r = t => h (h'' ▸ hre)) h' htg hrg htg'
      calc (9 * s + 32) * K.card
          = (9 * s + 32) * (K \ K₁).card + (9 * s + 32) * K₁.card := by rw [← hcard]; ring
        _ ≤ (8 * s + 26) * reach H (K \ K₁) + (8 * s + 26) * reach H K₁ := add_le_add i2 i1
        _ = (8 * s + 26) * (reach H K₁ + reach H (K \ K₁)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hr

lemma finish [Fintype V] {H : Finset (Finset V)} (hH : IsLinearTripleSystem H) {S : Finset V}
    (hS : ∀ e ∈ H, e ⊆ S) {s : ℕ} (hfree : ¬ HasConfiguration H (7 + s))
    (hs : SparseBelow H (7 + s)) :
    9 * (9 * s + 32) * H.card ≤ (8 * s + 26) * S.card ^ 2 + 3 * (9 * s + 32) * S.card := by
  classical
  set K := (H ×ˢ H).filter (fun p => p.1 ≠ p.2 ∧ ∃ q, q ∈ p.1 ∧ q ∈ p.2) with hKdef
  have hmem : ∀ e g, (e, g) ∈ K ↔ (e ∈ H ∧ g ∈ H) ∧ e ≠ g ∧ ∃ q, q ∈ e ∧ q ∈ g := by
    intro e g
    simp only [hKdef, mem_filter, mem_product]
  have hK : Crossing H K := fun e g h => by
    rw [hmem] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hc : TriClosed H K := by
    intro e g h
    rw [hmem] at h
    obtain ⟨⟨he, hg⟩, hne, q, hq1, hq2⟩ := h
    refine ⟨(hmem _ _).2 ⟨⟨hg, he⟩, hne.symm, q, hq2, hq1⟩, fun x hx ht => ?_⟩
    obtain ⟨⟨p, p1, p2, p3⟩, ⟨r, r1, r2, r3⟩, -⟩ := ht
    exact (hmem _ _).2 ⟨⟨he, hx⟩, fun h => p3 (h ▸ p1), r, r1, r2⟩
  have h1 := all_blocks hH hfree hs K hK hc
  have h2 : reach H K + 3 * H.card ≤ H.card * S.card := by
    rw [reach, mul_comm 3, ← smul_eq_mul, ← smul_eq_mul, ← sum_const, ← sum_const,
      ← sum_add_distrib]
    refine sum_le_sum fun e he => ?_
    have a1 := card_sdiff_add_card_eq_card (hS e he)
    rw [hH.1 e he] at a1
    rw [← a1]
    refine Nat.add_le_add_right (card_le_card fun t ht => ?_) 3
    obtain ⟨h, g, hg, htg⟩ := mem_filter.1 ht
    exact mem_sdiff.2 ⟨hS g (hK _ _ hg).2.1 htg, mem_compl.1 h⟩
  have h3 : ∑ v ∈ S, (H.filter (fun e => v ∈ e)).card = 3 * H.card := by
    rw [dc, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun e he => by rw [inter_eq_left.2 (hS e he), hH.1 e he]
  have h4 : ∑ v ∈ S, (H.filter (fun e => v ∈ e)).card ^ 2 ≤ 3 * H.card + K.card := by
    simp_rw [sq]
    rw [dcw, hKdef, card_filter, sum_product, mul_comm, ← smul_eq_mul,
      ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun e he => ?_
    rw [inter_eq_left.2 (hS e he), dc, ← add_sum_erase _ _ he, inter_self,
      hH.1 e he]
    refine Nat.add_le_add_left ((sum_le_sum (g := fun g =>
      if e ≠ g ∧ ∃ q, q ∈ e ∧ q ∈ g then 1 else 0) fun g hg => ?_).trans
      (sum_le_sum_of_subset (erase_subset _ _))) 3
    obtain ⟨hne, hg⟩ := mem_erase.1 hg
    rcases eq_empty_or_nonempty (g ∩ e) with h | ⟨q, hq⟩
    · rw [h]
      simp
    · rw [mem_inter] at hq
      rw [ite_eq_left ⟨hne.symm, q, hq.2, hq.1⟩]
      exact hH.2 g hg e he hne
  have h5 := sq_sum_le_card_mul_sum_sq (s := S) (f := fun v => (H.filter (fun e => v ∈ e)).card)
  rw [h3] at h5
  rcases Nat.eq_zero_or_pos H.card with h0 | h0
  · rw [h0]
    simp
  refine Nat.le_of_mul_le_mul_left ?_ h0
  set m := H.card
  set n := S.card
  have h6 : (3 * m) ^ 2 ≤ n * (3 * m + K.card) := h5.trans (Nat.mul_le_mul_left _ h4)
  have h7 := Nat.mul_le_mul_left (9 * s + 32) h6
  have h8 := Nat.mul_le_mul_left n h1
  have h9 := Nat.mul_le_mul_left (n * (8 * s + 26)) (show reach H K ≤ m * n by omega)
  nlinarith

end

theorem card_le_of_not_hasConfiguration {V : Type*} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (k : ℕ) (hk : 7 ≤ k) (hH : IsLinearTripleSystem H)
    (hfree : ¬ HasConfiguration H k) :
    (H.card : ℝ) ≤ (8 * (k : ℝ) - 30) / (9 * (9 * (k : ℝ) - 31)) * (Fintype.card V : ℝ) ^ 2
      + 7 * (k : ℝ) * (Fintype.card V : ℝ) := by
  have hk' : (7 : ℝ) ≤ k := by exact_mod_cast hk
  set a : ℝ := (8 * (k : ℝ) - 30) / (9 * (9 * (k : ℝ) - 31)) with ha
  have hpos : (0 : ℝ) < 9 * (9 * (k : ℝ) - 31) := by linarith
  have ha1 : 13 / 144 ≤ a := by
    rw [ha, le_div_iff₀ hpos]
    linarith
  have ha2 : a * (9 * (9 * (k : ℝ) - 31)) = 8 * k - 30 := div_mul_cancel₀ _ hpos.ne'
  have key : ∀ S : Finset V, ((H.filter (fun e => e ⊆ S)).card : ℝ)
      ≤ a * (S.card : ℝ) ^ 2 + 7 * k * S.card := by
    intro S
    induction S using strongInduction with
    | H S ih =>
      by_contra hlt
      push Not at hlt
      set H' := H.filter (fun e => e ⊆ S) with hH'def
      have hsub : H' ⊆ H := filter_subset _ _
      have hH' : IsLinearTripleSystem H' :=
        ⟨fun e he => hH.1 e (hsub he), fun e he g hg => hH.2 e (hsub he) g (hsub hg)⟩
      have hfree' : ¬ HasConfiguration H' k := fun ⟨F, hF, h⟩ => hfree ⟨F, hF.trans hsub, h⟩
      have hS : ∀ e ∈ H', e ⊆ S := fun e he => (mem_filter.1 he).2
      have hn0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      have hdeg : ∀ v ∈ S, 2 * a * S.card < ((H'.filter (fun e => v ∈ e)).card : ℝ) := by
        intro v hv
        have h1 := ih (S.erase v) (erase_ssubset hv)
        have h2 : (H'.filter (fun e => v ∈ e)).card
            + (H.filter (fun e => e ⊆ S.erase v)).card = H'.card := by
          rw [← card_filter_add_card_filter_not (s := H') (fun e => v ∈ e)]
          congr 2
          ext e
          simp only [hH'def, mem_filter, subset_erase, and_assoc]
        have h3 : ((H'.filter (fun e => v ∈ e)).card : ℝ)
            + (H.filter (fun e => e ⊆ S.erase v)).card = H'.card := by exact_mod_cast h2
        rw [card_erase_of_mem hv, Nat.cast_sub (card_pos.2 ⟨v, hv⟩)] at h1
        have ha3 : a ≤ 1 := by
          rw [ha, div_le_one hpos]
          linarith
        push_cast at h1
        nlinarith
      have hpairs := pairs_le hH' (Subset.refl _) S
      have h6 : 6 * H'.card ≤ S.card * S.card := by
        have : ∑ e ∈ H', ((e ∩ S).card * (e ∩ S).card - (e ∩ S).card) = 6 * H'.card := by
          rw [mul_comm, ← smul_eq_mul, ← sum_const]
          exact sum_congr rfl fun e he => by
            rw [inter_eq_left.2 (hS e he), hH'.1 e he]
        omega
      have h6' : 6 * (H'.card : ℝ) ≤ S.card * S.card := by exact_mod_cast h6
      have hn : 84 * (k : ℝ) < S.card := by
        by_contra hle
        push Not at hle
        nlinarith [mul_le_mul_of_nonneg_right ha1 (sq_nonneg (S.card : ℝ)),
          mul_le_mul_of_nonneg_left hle hn0]
      have hs := sparse hH' hS ha1 hn hdeg hfree'
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hfin := finish hH' hS hfree' hs
      have hfin' : 9 * (9 * (s : ℝ) + 32) * H'.card
          ≤ (8 * s + 26) * (S.card : ℝ) ^ 2 + 3 * (9 * s + 32) * S.card := by
        exact_mod_cast hfin
      push_cast at ha2 hlt hk'
      have h8 : (8 * (s : ℝ) + 26) = a * (9 * (9 * s + 32)) := by linarith
      rw [h8] at hfin'
      have hs0 : (0 : ℝ) < 9 * (9 * s + 32) := by positivity
      have h9 : (H'.card : ℝ) ≤ a * (S.card : ℝ) ^ 2 + S.card / 3 := by
        refine le_of_mul_le_mul_left ?_ hs0
        linarith
      nlinarith
  have h := key univ
  simpa using h

end Erdos1178.UniformDensityThreshold
