import Mathlib

universe u

namespace Erdos21.TwoIntersectingCovers

open Finset

section Definitions

variable {α : Type u} [DecidableEq α]

def IsUniform (r : ℕ) (E : Finset (Finset α)) : Prop :=
  ∀ e ∈ E, e.card = r

def TwoIntersecting (E : Finset (Finset α)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → 2 ≤ (e ∩ f).card

def IsCover (E : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ e ∈ E, (T ∩ e).Nonempty

noncomputable def coverNumber (E : Finset (Finset α)) : ℕ :=
  sInf {n | ∃ T : Finset α, IsCover E T ∧ T.card = n}

def IsCompleteCopy (r : ℕ) (E : Finset (Finset α)) : Prop :=
  ∃ S : Finset α, S.card = 2 * r - 2 ∧ E = S.powersetCard r

def IsBiplane (E : Finset (Finset α)) : Prop :=
  (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card = 2) ∧
  (∀ x ∈ E.biUnion id, ∀ y ∈ E.biUnion id, x ≠ y →
    (E.filter fun e => x ∈ e ∧ y ∈ e).card = 2) ∧
  (E.biUnion id).card = E.card

end Definitions

section Lower

variable {α : Type u} [DecidableEq α] {E : Finset (Finset α)} {r : ℕ}

lemma exists_missing (h : coverNumber E = r - 1) {T : Finset α} (hT : T.card < r - 1) :
    ∃ e ∈ E, ∀ x ∈ T, x ∉ e := by
  by_contra hcon
  push Not at hcon
  have hc : IsCover E T := fun e he => by
    obtain ⟨x, hx, hxe⟩ := hcon e he
    exact ⟨x, mem_inter.2 ⟨hx, hxe⟩⟩
  have : coverNumber E ≤ T.card := Nat.sInf_le ⟨T, hc, rfl⟩
  omega

lemma pair_member (hr : 3 ≤ r) (hu : IsUniform r E) (hi : TwoIntersecting E)
    (h : coverNumber E = r - 1) {e : Finset α} (he : e ∈ E) {A : Finset α}
    (hA : A ∈ e.powersetCard 2) : ∃ f ∈ E.erase e, f ∩ e = A := by
  obtain ⟨hAe, hA2⟩ := mem_powersetCard.1 hA
  have hc : (e \ A).card = r - 2 := by rw [card_sdiff_of_subset hAe, hu e he, hA2]
  obtain ⟨f, hf, hfe⟩ := exists_missing (T := e \ A) h (by omega)
  have hne : f ≠ e := by
    rintro rfl
    obtain ⟨x, hx⟩ : (f \ A).Nonempty := card_pos.1 (by omega)
    exact hfe x hx (mem_sdiff.1 hx).1
  refine ⟨f, mem_erase.2 ⟨hne, hf⟩, eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨hxf, hxe⟩ := mem_inter.1 hx
    by_contra hxA
    exact hfe x (mem_sdiff.2 ⟨hxe, hxA⟩) hxf
  · rw [hA2]
    exact hi f hf e he hne

lemma traces (hr : 3 ≤ r) (hu : IsUniform r E) (hi : TwoIntersecting E)
    (h : coverNumber E = r - 1) {e : Finset α} (he : e ∈ E) :
    e.powersetCard 2 ⊆ (E.erase e).image (· ∩ e) := by
  intro A hA
  obtain ⟨f, hf, hfA⟩ := pair_member hr hu hi h he hA
  exact mem_image.2 ⟨f, hf, hfA⟩

omit [DecidableEq α] in
lemma card_pairs (hu : IsUniform r E) {e : Finset α} (he : e ∈ E) :
    (e.powersetCard 2).card = r * (r - 1) / 2 := by
  rw [card_powersetCard, hu e he, Nat.choose_two_right]

theorem lower_bound (hr : 3 ≤ r) (hu : IsUniform r E) (hi : TwoIntersecting E)
    (h : coverNumber E = r - 1) : r * (r - 1) / 2 + 1 ≤ E.card := by
  obtain ⟨e, he, -⟩ := exists_missing (T := ∅) h (by rw [card_empty]; omega)
  have h1 := card_le_card (traces hr hu hi h he)
  have h2 := card_image_le (s := E.erase e) (f := (· ∩ e))
  rw [card_pairs hu he] at h1
  rw [card_erase_of_mem he] at h2
  have := card_pos.2 ⟨e, he⟩
  omega

lemma double_count (A : Finset α) (F : Finset (Finset α)) :
    ∑ x ∈ A, (F.filter fun f => x ∈ f).card = ∑ f ∈ F, (A ∩ f).card := by
  simp_rw [← filter_mem_eq_inter]
  exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x f => x ∈ f)

structure Tight (r : ℕ) (E : Finset (Finset α)) : Prop where
  three : 3 ≤ r
  unif : IsUniform r E
  card : E.card = r * (r - 1) / 2 + 1
  two : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card = 2
  inj : ∀ e ∈ E, ∀ f ∈ E, ∀ g ∈ E, f ≠ e → g ≠ e → f ∩ e = g ∩ e → f = g
  ex : ∀ e ∈ E, ∀ A ∈ e.powersetCard 2, ∃ f ∈ E, f ≠ e ∧ f ∩ e = A

lemma tight_of_eq (hr : 3 ≤ r) (hu : IsUniform r E) (hi : TwoIntersecting E)
    (h : coverNumber E = r - 1) (hE : E.card = r * (r - 1) / 2 + 1) : Tight r E := by
  have key : ∀ e ∈ E, (E.erase e).image (· ∩ e) = e.powersetCard 2 ∧
      Set.InjOn (· ∩ e) (E.erase e : Set (Finset α)) := by
    intro e he
    have h1 := traces hr hu hi h he
    have h2 := card_image_le (s := E.erase e) (f := (· ∩ e))
    have h3 := card_pairs hu he
    have h4 : (E.erase e).card = r * (r - 1) / 2 := by rw [card_erase_of_mem he, hE]; rfl
    have h5 := card_le_card h1
    refine ⟨(eq_of_subset_of_card_le h1 (by omega)).symm, ?_⟩
    exact card_image_iff.1 (by omega)
  refine ⟨hr, hu, hE, ?_, ?_, ?_⟩
  · intro e he f hf hef
    have : f ∩ e ∈ (E.erase e).image (· ∩ e) :=
      mem_image.2 ⟨f, mem_erase.2 ⟨hef.symm, hf⟩, rfl⟩
    rw [(key e he).1] at this
    rw [inter_comm]
    exact (mem_powersetCard.1 this).2
  · intro e he f hf g hg hfe hge hfg
    exact (key e he).2 (mem_coe.2 (mem_erase.2 ⟨hfe, hf⟩)) (mem_coe.2 (mem_erase.2 ⟨hge, hg⟩)) hfg
  · intro e he A hA
    obtain ⟨f, hf, hfA⟩ := pair_member hr hu hi h he hA
    exact ⟨f, (mem_erase.1 hf).2, (mem_erase.1 hf).1, hfA⟩

lemma Tight.pair (t : Tight r E) {e : Finset α} (he : e ∈ E) {x y : α} (hx : x ∈ e) (hy : y ∈ e)
    (hxy : x ≠ y) : ((E.erase e).filter fun f => x ∈ f ∧ y ∈ f).card = 1 := by
  have hs : ({x, y} : Finset α) ⊆ e := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact hx
    · rwa [mem_singleton.1 hz]
  obtain ⟨f, hf, hfe, hfA⟩ := t.ex e he {x, y} (mem_powersetCard.2 ⟨hs, card_pair hxy⟩)
  refine card_eq_one.2 ⟨f, ?_⟩
  ext g
  simp only [mem_filter, mem_erase, mem_singleton]
  constructor
  · rintro ⟨⟨hge, hg⟩, hxg, hyg⟩
    refine t.inj e he g hg f hf hge hfe ?_
    rw [hfA]
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      refine mem_inter.2 ⟨?_, hs hz⟩
      rcases mem_insert.1 hz with rfl | hz
      · exact hxg
      · rwa [mem_singleton.1 hz]
    · rw [t.two g hg e he hge, card_pair hxy]
  · rintro rfl
    have hx' : x ∈ g ∩ e := by rw [hfA]; simp
    have hy' : y ∈ g ∩ e := by rw [hfA]; simp
    exact ⟨⟨hfe, hf⟩, (mem_inter.1 hx').1, (mem_inter.1 hy').1⟩

lemma Tight.pair_two (t : Tight r E) {e : Finset α} (he : e ∈ E) {x y : α} (hx : x ∈ e)
    (hy : y ∈ e) (hxy : x ≠ y) : (E.filter fun f => x ∈ f ∧ y ∈ f).card = 2 := by
  have h1 := t.pair he hx hy hxy
  rw [filter_erase, card_erase_of_mem (mem_filter.2 ⟨he, hx, hy⟩)] at h1
  omega

lemma Tight.degree (t : Tight r E) {e : Finset α} (he : e ∈ E) {v : α} (hv : v ∈ e) :
    (E.filter fun f => v ∈ f).card = r := by
  have hr := t.three
  have h1 := double_count (e.erase v) ((E.erase e).filter fun f => v ∈ f)
  have h2 : ∀ x ∈ e.erase v,
      (((E.erase e).filter fun f => v ∈ f).filter fun f => x ∈ f).card = 1 := by
    intro x hx
    rw [filter_filter]
    exact t.pair he hv (mem_erase.1 hx).2 (mem_erase.1 hx).1.symm
  have h3 : ∀ f ∈ (E.erase e).filter (fun f => v ∈ f), (e.erase v ∩ f).card = 1 := by
    intro f hf
    obtain ⟨hf, hvf⟩ := mem_filter.1 hf
    obtain ⟨hfe, hf⟩ := mem_erase.1 hf
    rw [erase_inter, card_erase_of_mem (mem_inter.2 ⟨hv, hvf⟩), t.two e he f hf hfe.symm]
  rw [sum_congr rfl h2, sum_congr rfl h3, sum_const, sum_const, card_erase_of_mem hv, t.unif e he,
    filter_erase, card_erase_of_mem (mem_filter.2 ⟨he, hv⟩)] at h1
  have : 0 < (E.filter fun f => v ∈ f).card := card_pos.2 ⟨e, mem_filter.2 ⟨he, hv⟩⟩
  simp only [smul_eq_mul, mul_one] at h1
  omega

lemma Tight.points (t : Tight r E) : (E.biUnion id).card = E.card := by
  have hr := t.three
  have h1 := double_count (E.biUnion id) E
  have h2 : ∀ x ∈ E.biUnion id, (E.filter fun f => x ∈ f).card = r := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_biUnion.1 hx
    exact t.degree he hxe
  have h3 : ∀ f ∈ E, (E.biUnion id ∩ f).card = r := by
    intro f hf
    have hs : f ⊆ E.biUnion id := subset_biUnion_of_mem id hf
    rw [inter_eq_right.2 hs]
    exact t.unif f hf
  rw [sum_congr rfl h2, sum_congr rfl h3, sum_const, sum_const] at h1
  exact Nat.eq_of_mul_eq_mul_right (by omega) h1

lemma Tight.cover (t : Tight r E) : ∀ x ∈ E.biUnion id, ∀ y ∈ E.biUnion id, x ≠ y →
    (E.filter fun e => x ∈ e ∧ y ∈ e).card = 2 := by
  intro v hv
  obtain ⟨e, he, hve⟩ := mem_biUnion.1 hv
  have h1 := double_count ((E.biUnion id).erase v) (E.filter fun f => v ∈ f)
  have h3 : ∀ f ∈ E.filter (fun f => v ∈ f), ((E.biUnion id).erase v ∩ f).card = r - 1 := by
    intro f hf
    obtain ⟨hf, hvf⟩ := mem_filter.1 hf
    have hs : f ⊆ E.biUnion id := subset_biUnion_of_mem id hf
    rw [erase_inter, inter_eq_right.2 hs, card_erase_of_mem hvf, t.unif f hf]
  rw [sum_congr rfl h3, sum_const, t.degree he hve, smul_eq_mul] at h1
  have h4 : ∀ y ∈ (E.biUnion id).erase v,
      ((E.filter fun f => v ∈ f).filter fun f => y ∈ f).card ≤ 2 := by
    intro y hy
    rw [filter_filter]
    rcases (E.filter fun f => v ∈ f ∧ y ∈ f).eq_empty_or_nonempty with h0 | ⟨f, hf⟩
    · rw [h0]; simp
    · obtain ⟨hf, hvf, hyf⟩ := mem_filter.1 hf
      exact (t.pair_two hf hvf hyf (mem_erase.1 hy).1.symm).le
  have h5 : ∑ y ∈ (E.biUnion id).erase v, 2 = r * (r - 1) := by
    rw [sum_const, card_erase_of_mem hv, t.points, t.card, smul_eq_mul, Nat.add_sub_cancel]
    exact Nat.div_mul_cancel (even_iff_two_dvd.1 (Nat.even_mul_pred_self r))
  have h6 := (sum_eq_sum_iff_of_le h4).1 (h1.trans h5.symm)
  intro y hy hvy
  have h7 := h6 y (mem_erase.2 ⟨hvy.symm, hy⟩)
  rwa [filter_filter] at h7

theorem biplane_of_eq (hr : 3 ≤ r) (hu : IsUniform r E) (hi : TwoIntersecting E)
    (h : coverNumber E = r - 1) (hE : E.card = r * (r - 1) / 2 + 1) : IsBiplane E :=
  have t := tight_of_eq hr hu hi h hE
  ⟨t.two, t.cover, t.points⟩

end Lower

section Transversals

variable {m : ℕ} {P : Type}

abbrev Point (m : ℕ) (P : Type) := (Fin m × ZMod 2) ⊕ P

def tr (f : Fin m → ZMod 2) (T : Finset P) : Finset (Point m P) :=
  (univ.image fun i => (i, f i)).disjSum T

def col (phi : Finset P → ZMod 2) (f : Fin m → ZMod 2) (T : Finset P) : ZMod 2 :=
  ∑ i, f i + phi T

lemma inl_mem_tr {f : Fin m → ZMod 2} {T : Finset P} {i : Fin m} {b : ZMod 2} :
    (Sum.inl (i, b) : Point m P) ∈ tr f T ↔ b = f i := by
  simp [tr, eq_comm]

lemma inr_mem_tr {f : Fin m → ZMod 2} {T : Finset P} {y : P} :
    (Sum.inr y : Point m P) ∈ tr f T ↔ y ∈ T := by
  simp [tr]

lemma card_tr (f : Fin m → ZMod 2) (T : Finset P) : (tr f T).card = m + T.card := by
  rw [tr, card_disjSum, card_image_of_injective _ fun i j h => (Prod.mk.inj h).1]
  simp

lemma tr_inj {f g : Fin m → ZMod 2} {T U : Finset P} (h : tr f T = tr g U) : f = g ∧ T = U := by
  constructor
  · funext i
    have : (Sum.inl (i, f i) : Point m P) ∈ tr g U := h ▸ inl_mem_tr.2 rfl
    exact inl_mem_tr.1 this
  · ext y
    rw [← inr_mem_tr (f := f), h, inr_mem_tr]

lemma two_vals : ∀ a b : ZMod 2, ¬ a = b ↔ a = b + 1 := by decide

lemma tr_compl [Fintype P] [DecidableEq P] (f : Fin m → ZMod 2) (T : Finset P) : (tr f T)ᶜ = tr (f + 1) Tᶜ := by
  ext x
  rcases x with ⟨i, b⟩ | y
  · rw [mem_compl, inl_mem_tr, inl_mem_tr]
    exact two_vals b (f i)
  · rw [mem_compl, inr_mem_tr, inr_mem_tr, mem_compl]

lemma col_flip (phi : Finset P → ZMod 2) (f : Fin m → ZMod 2) (T : Finset P) (i : Fin m) :
    col phi (f + Pi.single i 1) T = col phi f T + 1 := by
  simp only [col, Pi.add_apply, sum_add_distrib, Finset.sum_pi_single', mem_univ, ite_true]
  ring

lemma card_point [Fintype P] {p : ℕ} (hP : Fintype.card P = 2 * p) :
    Fintype.card (Point m P) = 2 * (m + p) := by
  simp [Point, hP]
  ring

end Transversals

structure Coloring (m p : ℕ) (P : Type) [Fintype P] [DecidableEq P]
    (phi : Finset P → ZMod 2) : Prop where
  odd : Odd m
  three : 3 ≤ m
  size : Fintype.card P = 2 * p
  compl : ∀ T : Finset P, T.card = p → phi Tᶜ = phi T
  swap : ∀ T : Finset P, T.card = p → ∀ y ∉ T,
    ∃ U ⊆ insert y T, U.card = p ∧ phi U = phi T + 1

section Construction

variable {m p : ℕ} {P : Type} [Fintype P] [DecidableEq P] {phi : Finset P → ZMod 2}

def Bad (p : ℕ) (phi : Finset P → ZMod 2) (X : Finset (Point m P)) : Prop :=
  ∃ (f : Fin m → ZMod 2) (T : Finset P), T.card = p ∧ col phi f T = 0 ∧ tr f T ⊆ X

namespace Coloring

lemma col_compl (c : Coloring m p P phi) (f : Fin m → ZMod 2) {T : Finset P} (hT : T.card = p) :
    col phi (f + 1) Tᶜ = col phi f T + 1 := by
  have hm : (m : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.2 c.odd
  simp only [col, Pi.add_apply, Pi.one_apply, sum_add_distrib, c.compl T hT, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, hm]
  ring

lemma card_compl' (c : Coloring m p P phi) {T : Finset P} (hT : T.card = p) : Tᶜ.card = p := by
  rw [card_compl, c.size, hT]
  omega

lemma meet (c : Coloring m p P phi) {f g : Fin m → ZMod 2} {T U : Finset P} (hT : T.card = p)
    (hU : U.card = p) (hf : col phi f T = 1) (hg : col phi g U = 1) :
    ∃ x, x ∈ tr f T ∧ x ∈ tr g U := by
  by_contra hcon
  push Not at hcon
  have hs : tr g U ⊆ (tr f T)ᶜ := fun x hx => mem_compl.2 fun h => hcon x h hx
  have he : tr g U = (tr f T)ᶜ := by
    refine eq_of_subset_of_card_le hs ?_
    rw [tr_compl, card_tr, card_tr, c.card_compl' hT, hU]
  rw [tr_compl] at he
  obtain ⟨rfl, rfl⟩ := tr_inj he
  rw [c.col_compl f hT, hf] at hg
  exact absurd hg (by decide)

lemma meet_two (c : Coloring m p P phi) {f : Fin m → ZMod 2} {T : Finset P} (hT : T.card = p)
    (hf : col phi f T = 1) {X : Finset (Point m P)} (hX : X.card = m + p + 1)
    (hb : ¬ Bad p phi X) : 2 ≤ (tr f T ∩ X).card := by
  by_contra hcon
  have h1 := card_union_add_card_inter (tr f T) X
  have h2 := card_le_univ (tr f T ∪ X)
  rw [card_point c.size] at h2
  rw [card_tr, hT, hX] at h1
  have h3 : tr f T ∪ X = univ := by
    rw [← card_eq_iff_eq_univ, card_point c.size]
    omega
  refine hb ⟨f + 1, Tᶜ, c.card_compl' hT, ?_, ?_⟩
  · rw [c.col_compl f hT, hf]
    decide
  · rw [← tr_compl]
    intro x hx
    have := h3 ▸ mem_univ x
    exact (mem_union.1 this).resolve_left (mem_compl.1 hx)

lemma avoid_one (c : Coloring m p P phi) {Q : Finset (Point m P)} (hQ : Q.card ≤ m + p - 1) :
    (∃ f T, T.card = p ∧ col phi f T = 1 ∧ ∀ x ∈ Q, x ∉ tr f T) ∨
    (∃ X : Finset (Point m P), X.card = m + p + 1 ∧ ¬ Bad p phi X ∧ ∀ x ∈ Q, x ∉ X) := by
  have hm := c.three
  obtain ⟨X, hXQ, hX⟩ : ∃ X ⊆ Qᶜ, X.card = m + p + 1 := by
    refine exists_subset_card_eq ?_
    rw [card_compl, card_point c.size]
    omega
  have hd : ∀ x ∈ Q, x ∉ X := fun x hx h => mem_compl.1 (hXQ h) hx
  by_cases hb : Bad p phi X
  swap
  · exact Or.inr ⟨X, hX, hb, hd⟩
  left
  obtain ⟨f, T, hT, h0, hfX⟩ := hb
  obtain ⟨x, hxX, hx⟩ : ∃ x ∈ X, x ∉ tr f T := by
    refine exists_mem_notMem_of_card_lt_card ?_
    rw [card_tr, hX, hT]
    omega
  rcases x with ⟨i, b⟩ | y
  · rw [inl_mem_tr, two_vals] at hx
    refine ⟨f + Pi.single i 1, T, hT, by rw [col_flip, h0, zero_add], fun z hz hzt => hd z hz ?_⟩
    rcases z with ⟨j, d⟩ | y
    · rw [inl_mem_tr] at hzt
      by_cases hj : j = i
      · subst hj
        rw [Pi.add_apply, Pi.single_eq_same, ← hx] at hzt
        rwa [hzt]
      · rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero] at hzt
        exact hfX (inl_mem_tr.2 hzt)
    · exact hfX (inr_mem_tr.2 (inr_mem_tr.1 hzt))
  · rw [inr_mem_tr] at hx
    obtain ⟨U, hUT, hU, hUp⟩ := c.swap T hT y hx
    refine ⟨f, U, hU, ?_, fun z hz hzt => hd z hz ?_⟩
    · rw [col] at h0 ⊢
      rw [hUp, ← add_assoc, h0, zero_add]
    · rcases z with ⟨j, d⟩ | w
      · exact hfX (inl_mem_tr.2 (inl_mem_tr.1 hzt))
      · rcases mem_insert.1 (hUT (inr_mem_tr.1 hzt)) with rfl | hw
        · exact hxX
        · exact hfX (inr_mem_tr.2 hw)

lemma avoid_two (c : Coloring m p P phi) {Q : Finset (Point m P)} (hQ : Q.card ≤ m + p - 2) :
    ∃ X : Finset (Point m P), X.card = m + p + 1 ∧ ¬ Bad p phi X ∧ ∀ x ∈ Q, x ∉ X := by
  have hm := c.three
  obtain ⟨R, hQR, hR⟩ := exists_superset_card_eq (α := Point m P) (n := m + p - 2) hQ
    (by rw [card_point c.size]; omega)
  suffices h : ∃ X : Finset (Point m P), X.card = m + p + 1 ∧ ¬ Bad p phi X ∧ ∀ x ∈ R, x ∉ X by
    obtain ⟨X, h1, h2, h3⟩ := h
    exact ⟨X, h1, h2, fun x hx => h3 x (hQR hx)⟩
  by_cases h : ∃ i b, Sum.inl (i, b) ∈ R
  · obtain ⟨i, b, hib⟩ := h
    obtain ⟨X, hXR, hX⟩ : ∃ X ⊆ (insert (Sum.inl (i, b + 1)) R)ᶜ, X.card = m + p + 1 := by
      refine exists_subset_card_eq ?_
      have := card_insert_le (Sum.inl (i, b + 1)) R
      rw [card_compl, card_point c.size]
      omega
    refine ⟨X, hX, ?_, fun x hx h => mem_compl.1 (hXR h) (mem_insert_of_mem hx)⟩
    rintro ⟨f, T, -, -, hf⟩
    have h1 := mem_compl.1 (hXR (hf (inl_mem_tr (i := i).2 rfl)))
    by_cases hb : f i = b
    · exact h1 (mem_insert_of_mem (hb ▸ hib))
    · exact h1 (mem_insert.2 (Or.inl (by rw [(two_vals _ _).1 hb])))
  · push Not at h
    obtain ⟨X, hXR, hX⟩ : ∃ X ⊆ Rᶜ, X.card = m + p + 1 := by
      refine exists_subset_card_eq ?_
      rw [card_compl, card_point c.size]
      omega
    refine ⟨X, hX, ?_, fun x hx h => mem_compl.1 (hXR h) hx⟩
    rintro ⟨f, T, hT, -, hf⟩
    have h1 : R ⊆ Tᶜ.map Function.Embedding.inr := by
      intro x hx
      rcases x with ⟨i, b⟩ | y
      · exact absurd hx (h i b)
      · refine mem_map_of_mem _ (mem_compl.2 fun hy => ?_)
        exact mem_compl.1 (hXR (hf (inr_mem_tr.2 hy))) hx
    have h2 := card_le_card h1
    rw [card_map, c.card_compl' hT, hR] at h2
    omega

lemma exists_good (c : Coloring m p P phi) :
    ∃ (f : Fin m → ZMod 2) (T : Finset P), T.card = p ∧ col phi f T = 1 := by
  have hm := c.three
  obtain ⟨T, -, hT⟩ : ∃ T ⊆ (univ : Finset P), T.card = p := by
    refine exists_subset_card_eq ?_
    rw [card_univ, c.size]
    omega
  by_cases h : col phi (0 : Fin m → ZMod 2) T = 1
  · exact ⟨0, T, hT, h⟩
  · have h0 : col phi (0 : Fin m → ZMod 2) T = 0 := by
      rw [(two_vals _ _).1 h]
      decide
    exact ⟨0 + Pi.single ⟨0, by omega⟩ 1, T, hT, by rw [col_flip, h0, zero_add]⟩

def grow (i : Fin m) (q : (Fin m → ZMod 2) × Finset P) : Finset (Point m P) :=
  insert (Sum.inl (i, q.1 i + 1)) (tr q.1 q.2)

omit [Fintype P] in
lemma card_grow (i : Fin m) (q : (Fin m → ZMod 2) × Finset P) :
    (grow i q).card = m + q.2.card + 1 := by
  rw [grow, card_insert_of_notMem, card_tr]
  rw [inl_mem_tr]
  exact (two_vals _ _).2 rfl

omit [Fintype P] in
lemma bad_grow {i : Fin m} {q : (Fin m → ZMod 2) × Finset P} (hT : q.2.card = p)
    (h : col phi q.1 q.2 = 1) : Bad p phi (grow i q) := by
  refine ⟨q.1 + Pi.single i 1, q.2, hT, by rw [col_flip, h]; decide, ?_⟩
  rintro (⟨j, d⟩ | y) hx
  · rw [inl_mem_tr] at hx
    by_cases hj : j = i
    · subst hj
      rw [Pi.add_apply, Pi.single_eq_same] at hx
      rw [hx]
      exact mem_insert_self _ _
    · rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero] at hx
      exact mem_insert_of_mem (inl_mem_tr.2 hx)
  · exact mem_insert_of_mem (inr_mem_tr.2 (inr_mem_tr.1 hx))

omit [Fintype P] in
lemma mem_grow_ne {i j : Fin m} (hj : j ≠ i) {q : (Fin m → ZMod 2) × Finset P} {b : ZMod 2} :
    Sum.inl (j, b) ∈ grow i q ↔ b = q.1 j := by
  rw [grow, mem_insert, inl_mem_tr]
  constructor
  · rintro (h | h)
    · exact absurd (Prod.mk.inj (Sum.inl.inj h)).1 hj
    · exact h
  · exact Or.inr

omit [Fintype P] in
lemma grow_inj {i : Fin m} {q s : (Fin m → ZMod 2) × Finset P} (hq : col phi q.1 q.2 = 1)
    (hs : col phi s.1 s.2 = 1) (h : grow i q = grow i s) : q = s := by
  have h2 : q.2 = s.2 := by
    ext y
    have : Sum.inr y ∈ grow i q ↔ Sum.inr y ∈ grow i s := by rw [h]
    simpa [grow, inr_mem_tr] using this
  have h1 : ∀ j, j ≠ i → q.1 j = s.1 j := by
    intro j hj
    have : Sum.inl (j, q.1 j) ∈ grow i s := h ▸ (mem_grow_ne hj).2 rfl
    exact (mem_grow_ne hj).1 this
  refine Prod.ext (funext fun j => ?_) h2
  by_cases hj : j = i
  · subst hj
    rw [col, h2, ← hs, col, add_left_inj, ← add_sum_erase _ _ (mem_univ j),
      ← add_sum_erase _ _ (mem_univ j), sum_congr rfl fun k hk => h1 k (mem_erase.1 hk).1] at hq
    exact add_right_cancel hq
  · exact h1 j hj

lemma count (c : Coloring m p P phi) {I : Finset ((Fin m → ZMod 2) × Finset P)}
    (hI : ∀ q, q ∈ I ↔ q.2.card = p ∧ col phi q.1 q.2 = 1) {B : Finset (Finset (Point m P))}
    (hB : ∀ X, X.card = m + p + 1 → Bad p phi X → X ∈ B) : I.card < B.card := by
  have hm := c.three
  obtain ⟨f, T, hT, hf⟩ := c.exists_good
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hin : ∀ k : Fin m, ∀ q ∈ I, grow k q ∈ B := by
    intro k q hq
    obtain ⟨h1, h2⟩ := (hI q).1 hq
    exact hB _ (by rw [card_grow, h1]) (bad_grow h1 h2)
  have hc : (I.image (grow i)).card = I.card :=
    card_image_of_injOn fun q hq s hs h => grow_inj ((hI q).1 hq).2 ((hI s).1 hs).2 h
  rw [← hc]
  refine card_lt_card ((ssubset_iff_of_subset ?_).2 ⟨grow j (f, T), ?_, ?_⟩)
  · intro X hX
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hX
    exact hin i q hq
  · exact hin j _ ((hI _).2 ⟨hT, hf⟩)
  · intro hX
    obtain ⟨q, -, hq⟩ := mem_image.1 hX
    have h1 : Sum.inl (i, q.1 i + 1) ∈ grow j (f, T) := hq ▸ mem_insert_self _ _
    have h2 : Sum.inl (i, q.1 i) ∈ grow j (f, T) :=
      hq ▸ mem_insert_of_mem (inl_mem_tr.2 rfl)
    rw [mem_grow_ne hij] at h1 h2
    exact (two_vals _ _).2 rfl (h1.trans h2.symm)

theorem family (c : Coloring m p P phi) : ∃ E : Finset (Finset (Option (Point m P))),
    IsUniform (m + p + 1) E ∧ (∀ e ∈ E, ∀ f ∈ E, 2 ≤ (e ∩ f).card) ∧
    (∀ S : Finset (Option (Point m P)), S.card ≤ m + p - 1 → ∃ e ∈ E, ∀ x ∈ S, x ∉ e) ∧
    E.card < (2 * (m + p)).choose (m + p + 1) := by
  classical
  let I : Finset ((Fin m → ZMod 2) × Finset P) :=
    univ.filter fun q => q.2.card = p ∧ col phi q.1 q.2 = 1
  let K : Finset (Finset (Point m P)) := univ.powersetCard (m + p + 1)
  let A := I.image fun q => insertNone (tr q.1 q.2)
  let B := (K.filter fun X => ¬ Bad p phi X).image fun X => X.map Function.Embedding.some
  have hE : ∀ e ∈ A ∪ B, (∃ f T, T.card = p ∧ col phi f T = 1 ∧ e = insertNone (tr f T)) ∨
      (∃ X : Finset (Point m P), X.card = m + p + 1 ∧ ¬ Bad p phi X ∧
        e = X.map Function.Embedding.some) := by
    intro e he
    rcases mem_union.1 he with he | he
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 he
      exact Or.inl ⟨q.1, q.2, (mem_filter.1 hq).2.1, (mem_filter.1 hq).2.2, rfl⟩
    · obtain ⟨X, hX, rfl⟩ := mem_image.1 he
      exact Or.inr ⟨X, (mem_powersetCard.1 (mem_filter.1 hX).1).2, (mem_filter.1 hX).2, rfl⟩
  have hA : ∀ f T, T.card = p → col phi f T = 1 → insertNone (tr f T) ∈ A ∪ B := fun f T h1 h2 =>
    mem_union_left _ (mem_image.2 ⟨(f, T), mem_filter.2 ⟨mem_univ _, h1, h2⟩, rfl⟩)
  have hB : ∀ X : Finset (Point m P), X.card = m + p + 1 → ¬ Bad p phi X →
      X.map Function.Embedding.some ∈ A ∪ B := fun X h1 h2 =>
    mem_union_right _ (mem_image.2
      ⟨X, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, h1⟩, h2⟩, rfl⟩)
  have hAB : ∀ (f : Fin m → ZMod 2) (T : Finset P) (X : Finset (Point m P)),
      T.card = p → col phi f T = 1 → X.card = m + p + 1 → ¬ Bad p phi X →
      2 ≤ (insertNone (tr f T) ∩ X.map Function.Embedding.some).card := by
    intro f T X h1 h2 h3 h4
    refine (c.meet_two h1 h2 h3 h4).trans ?_
    rw [← card_map Function.Embedding.some]
    refine card_le_card fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
    exact mem_inter.2 ⟨some_mem_insertNone.2 hy1, mem_map_of_mem _ hy2⟩
  refine ⟨A ∪ B, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases hE e he with ⟨f, T, hT, -, rfl⟩ | ⟨X, hX, -, rfl⟩
    · rw [card_insertNone, card_tr, hT]
    · rw [card_map, hX]
  · intro e he e' he'
    rcases hE e he with ⟨f, T, hT, hf, rfl⟩ | ⟨X, hX, hXb, rfl⟩ <;>
      rcases hE e' he' with ⟨g, U, hU, hg, rfl⟩ | ⟨Y, hY, hYb, rfl⟩
    · obtain ⟨x, hx1, hx2⟩ := c.meet hT hU hf hg
      refine one_lt_card.2 ⟨none, ?_, some x, ?_, by simp⟩
      · exact mem_inter.2 ⟨none_mem_insertNone, none_mem_insertNone⟩
      · exact mem_inter.2 ⟨some_mem_insertNone.2 hx1, some_mem_insertNone.2 hx2⟩
    · exact hAB f T Y hT hf hY hYb
    · rw [inter_comm]
      exact hAB g U X hU hg hX hXb
    · rw [← map_inter, card_map]
      have h1 := card_union_add_card_inter X Y
      have h2 := card_le_univ (X ∪ Y)
      rw [card_point c.size] at h2
      omega
  · intro S hS
    have hm := c.three
    by_cases h0 : none ∈ S
    · obtain ⟨X, h1, h2, h3⟩ := c.avoid_two (Q := eraseNone S)
        (by rw [card_eraseNone_of_mem h0]; omega)
      refine ⟨_, hB X h1 h2, fun x hx hxe => ?_⟩
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hxe
      exact h3 y (mem_eraseNone.2 hx) hy
    · rcases c.avoid_one (Q := eraseNone S) (by rw [card_eraseNone_of_notMem h0]; omega) with
        ⟨f, T, h1, h2, h3⟩ | ⟨X, h1, h2, h3⟩
      · refine ⟨_, hA f T h1 h2, fun x hx hxe => ?_⟩
        cases x with
        | none => exact h0 hx
        | some y => exact h3 y (mem_eraseNone.2 hx) (some_mem_insertNone.1 hxe)
      · refine ⟨_, hB X h1 h2, fun x hx hxe => ?_⟩
        obtain ⟨y, hy, rfl⟩ := mem_map.1 hxe
        exact h3 y (mem_eraseNone.2 hx) hy
  · have h1 : I.card < (K.filter fun X => Bad p phi X).card :=
      c.count (fun q => by simp [I]) fun X hX hb =>
        mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hX⟩, hb⟩
    have h2 := card_filter_add_card_filter_not (s := K) (fun X => Bad p phi X)
    have h3 : K.card = (2 * (m + p)).choose (m + p + 1) := by
      rw [card_powersetCard, card_univ, card_point c.size]
    have h4 := card_union_le A B
    have h5 : A.card ≤ I.card := card_image_le
    have h6 : B.card ≤ (K.filter fun X => ¬ Bad p phi X).card := card_image_le
    omega

end Coloring

end Construction

def Answer (r : ℕ) : Prop :=
  ∃ (n : ℕ) (E : Finset (Finset (Fin n))), IsUniform r E ∧ TwoIntersecting E ∧
    coverNumber E = r - 1 ∧ E.card < (2 * r - 2).choose r ∧ ¬ IsCompleteCopy r E

lemma finish {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 4 ≤ r) {E : Finset (Finset V)}
    (hu : IsUniform r E) (hi : ∀ e ∈ E, ∀ f ∈ E, 2 ≤ (e ∩ f).card)
    (hc : ∀ S : Finset V, S.card ≤ r - 2 → ∃ e ∈ E, ∀ x ∈ S, x ∉ e)
    (hn : E.card < (2 * r - 2).choose r) : Answer r := by
  let φ : V ↪ Fin (Fintype.card V) := (Fintype.equivFin V).toEmbedding
  have hn' : (E.image fun e => e.map φ).card < (2 * r - 2).choose r := card_image_le.trans_lt hn
  refine ⟨Fintype.card V, E.image fun e => e.map φ, ?_, ?_, ?_, hn', ?_⟩
  · intro e' he'
    obtain ⟨e, he, rfl⟩ := mem_image.1 he'
    rw [card_map, hu e he]
  · intro e' he' f' hf' _
    obtain ⟨e, he, rfl⟩ := mem_image.1 he'
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hf'
    rw [← map_inter, card_map]
    exact hi e he f hf
  · obtain ⟨e, he, -⟩ := hc ∅ (by simp)
    obtain ⟨x, hx⟩ : e.Nonempty := card_pos.1 (by rw [hu e he]; omega)
    have hcov : IsCover (E.image fun e => e.map φ) ((e.erase x).map φ) := by
      intro f' hf'
      obtain ⟨f, hf, rfl⟩ := mem_image.1 hf'
      obtain ⟨y, hy, hyx⟩ := exists_mem_ne (hi e he f hf) x
      obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
      exact ⟨φ y, mem_inter.2 ⟨mem_map_of_mem _ (mem_erase.2 ⟨hyx, hy1⟩), mem_map_of_mem _ hy2⟩⟩
    have hcard : ((e.erase x).map φ).card = r - 1 := by
      rw [card_map, card_erase_of_mem hx, hu e he]
    refine le_antisymm (Nat.sInf_le ⟨_, hcov, hcard⟩) (le_csInf ⟨_, _, hcov, hcard⟩ ?_)
    rintro n ⟨T, hT, rfl⟩
    by_contra hlt
    have hle : (univ.filter fun v => φ v ∈ T).card ≤ T.card :=
      card_le_card_of_injOn φ (fun v hv => (mem_filter.1 hv).2) φ.injective.injOn
    obtain ⟨f, hf, hfT⟩ := hc (univ.filter fun v => φ v ∈ T) (by omega)
    obtain ⟨y, hy⟩ := hT _ (mem_image_of_mem _ hf)
    obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
    obtain ⟨v, hv, rfl⟩ := mem_map.1 hy2
    exact hfT v (mem_filter.2 ⟨mem_univ _, hy1⟩) hv
  · rintro ⟨S, hS, hES⟩
    rw [hES, card_powersetCard, hS] at hn'
    exact lt_irrefl _ hn'

lemma of_coloring {m p r : ℕ} {P : Type} [Fintype P] [DecidableEq P] {phi : Finset P → ZMod 2}
    (c : Coloring m p P phi) (h : r = m + p + 1) : Answer r := by
  have hm := c.three
  obtain ⟨E, h1, h2, h3, h4⟩ := c.family
  subst h
  refine finish (by omega) h1 h2 (fun S hS => h3 S (by omega)) ?_
  rwa [show 2 * (m + p + 1) - 2 = 2 * (m + p) by omega]

lemma coloring_empty {m : ℕ} (hm : Odd m) (h3 : 3 ≤ m) : Coloring m 0 (Fin 0) fun _ => 0 where
  odd := hm
  three := h3
  size := rfl
  compl := fun _ _ => rfl
  swap := fun _ _ y => y.elim0

def ones : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {3, 4, 0}, {4, 0, 1},
    {5, 0, 1}, {5, 1, 2}, {5, 2, 3}, {5, 3, 4}, {5, 4, 0}}

def hexColor (T : Finset (Fin 6)) : ZMod 2 := if T ∈ ones then 1 else 0

lemma hex_compl : ∀ T ∈ (univ : Finset (Fin 6)).powersetCard 3, hexColor Tᶜ = hexColor T := by
  decide

lemma hex_swap : ∀ T ∈ (univ : Finset (Fin 6)).powersetCard 3, ∀ y ∉ T,
    ∃ U ∈ (insert y T).powersetCard 3, hexColor U = hexColor T + 1 := by
  decide

lemma coloring_hex {m : ℕ} (hm : Odd m) (h3 : 3 ≤ m) : Coloring m 3 (Fin 6) hexColor where
  odd := hm
  three := h3
  size := rfl
  compl := fun T hT => hex_compl T (mem_powersetCard.2 ⟨subset_univ _, hT⟩)
  swap := fun T hT y hy => by
    obtain ⟨U, hU, h⟩ := hex_swap T (mem_powersetCard.2 ⟨subset_univ _, hT⟩) y hy
    exact ⟨U, (mem_powersetCard.1 hU).1, (mem_powersetCard.1 hU).2, h⟩

def block (i : Fin 11) : Finset (Fin 11) := {i + 1, i + 3, i + 4, i + 5, i + 9}

lemma block_card : ∀ i, (block i).card = 5 := by decide

lemma block_inter : ∀ i j, 2 ≤ (block i ∩ block j).card := by decide

lemma block_avoid : ∀ a b c, ∃ i, a ∉ block i ∧ b ∉ block i ∧ c ∉ block i := by decide

lemma five : Answer 5 := by
  have hE : ∀ e ∈ univ.image block, ∃ i, block i = e := fun e he => by
    obtain ⟨i, -, h⟩ := mem_image.1 he
    exact ⟨i, h⟩
  refine finish (E := univ.image block) (by norm_num) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨i, rfl⟩ := hE e he
    exact block_card i
  · intro e he f hf
    obtain ⟨i, rfl⟩ := hE e he
    obtain ⟨j, rfl⟩ := hE f hf
    exact block_inter i j
  · intro S hS
    obtain ⟨R, hSR, hR⟩ := exists_superset_card_eq (α := Fin 11) (n := 3) hS (by simp)
    obtain ⟨a, b, c, -, -, -, rfl⟩ := card_eq_three.1 hR
    obtain ⟨i, ha, hb, hc⟩ := block_avoid a b c
    refine ⟨block i, mem_image_of_mem _ (mem_univ i), fun x hx => ?_⟩
    have := hSR hx
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> assumption
  · refine card_image_le.trans_lt ?_
    rw [card_univ, Fintype.card_fin]
    decide

theorem answer {r : ℕ} (hr : 4 ≤ r) : Answer r := by
  rcases Nat.even_or_odd r with h | h
  · exact of_coloring (coloring_empty (m := r - 1) (Nat.Even.sub_odd (by omega) h odd_one)
      (by omega)) (by omega)
  · by_cases h5 : r = 5
    · exact h5 ▸ five
    · obtain ⟨k, hk⟩ := h
      exact of_coloring (coloring_hex (m := r - 4) ⟨k - 2, by omega⟩ (by omega)) (by omega)

theorem two_intersecting_covers :
    (∀ r : ℕ, 4 ≤ r → ∃ (n : ℕ) (E : Finset (Finset (Fin n))),
      IsUniform r E ∧ TwoIntersecting E ∧ coverNumber E = r - 1 ∧
      E.card < (2 * r - 2).choose r ∧ ¬ IsCompleteCopy r E) ∧
    (∀ r : ℕ, 3 ≤ r → ∀ (α : Type u) [DecidableEq α] (E : Finset (Finset α)),
      IsUniform r E → TwoIntersecting E → coverNumber E = r - 1 →
      r * (r - 1) / 2 + 1 ≤ E.card ∧ (E.card = r * (r - 1) / 2 + 1 → IsBiplane E)) :=
  ⟨fun _ hr => answer hr, fun _ hr _ _ _ hu hi h =>
    ⟨lower_bound hr hu hi h, biplane_of_eq hr hu hi h⟩⟩

end Erdos21.TwoIntersectingCovers
