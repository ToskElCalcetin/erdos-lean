import Mathlib

universe u

namespace Erdos751.BoundedDegreeLinear

def HasCloseCycles {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (u v : V) (p : G.Walk u u) (q : G.Walk v v), p.IsCycle ∧ q.IsCycle ∧
    (q.length = p.length + 1 ∨ q.length = p.length + 2)

def Cyc {V : Type u} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = n

def res {V : Type u} (G : SimpleGraph V) (A : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ A ∧ v ∈ A
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

section

open scoped Classical
open Finset SimpleGraph

variable {V : Type u}

lemma close {G : SimpleGraph V} {m n : ℕ} (hm : Cyc G m) (hn : Cyc G n) (h : m < n)
    (h' : n ≤ m + 2) : HasCloseCycles G := by
  obtain ⟨u, p, hp, rfl⟩ := hm; obtain ⟨v, q, hq, rfl⟩ := hn; exact ⟨u, v, p, q, hp, hq, by omega⟩

lemma loop {G : SimpleGraph V} {u v x y : V} (P : G.Walk u v) (Q : G.Walk x y) (hP : P.IsPath)
    (hQ : Q.IsPath) (hd : ∀ a ∈ P.support, a ∉ Q.support) (h1 : G.Adj u x) (h2 : G.Adj v y)
    (hl : 1 ≤ P.length + Q.length) : Cyc G (P.length + Q.length + 2) := by
  refine ⟨x, .cons h1.symm (P.append (.cons h2 Q.reverse)), ?_, ?_⟩
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · have : (P.append (.cons h2 Q.reverse)).IsPath := by
        rw [Walk.isPath_append]; refine ⟨hP, by simpa using hQ, ?_⟩; intro a ha hb
        exact hd a ha (by simpa using hb)
      simpa using this
    · simp; omega
  · simp; omega

lemma res_mono {G H : SimpleGraph V} {A C : Set V} (h : H ≤ G) (h' : A ⊆ C) :
    res H A ≤ res G C :=
  fun _ _ e => ⟨h e.1, h' e.2.1, h' e.2.2⟩

lemma res_le (G : SimpleGraph V) (A : Set V) : res G A ≤ G := fun _ _ e => e.1

lemma res_support {G : SimpleGraph V} {A : Set V} {u v : V} (p : (res G A).Walk u v)
    (hu : u ∈ A) : ∀ x ∈ p.support, x ∈ A := by
  induction p with
  | nil => simpa using hu
  | cons h p ih =>
    intro x hx; rcases List.mem_cons.1 (by simpa using hx) with rfl | hx
    · exact hu
    · exact ih h.2.2 x hx

lemma res_mem {G : SimpleGraph V} {A : Set V} {u v : V} (h : (res G A).Reachable u v)
    (hu : u ∈ A) : v ∈ A := by
  obtain ⟨p⟩ := h; exact res_support p hu v p.end_mem_support

lemma res_path {G : SimpleGraph V} {A : Set V} {u v : V} (h : (res G A).Reachable u v)
    (hu : u ∈ A) : ∃ p : G.Walk u v, p.IsPath ∧ ∀ x ∈ p.support, x ∈ A := by
  obtain ⟨p, hp⟩ := h.exists_isPath
  exact ⟨p.mapLe (res_le G A), (Walk.isPath_mapLe _).2 hp, by
    simpa using res_support p hu⟩

lemma res_walk {G : SimpleGraph V} {A : Set V} {u v : V} (p : G.Walk u v)
    (h : ∀ x ∈ p.support, x ∈ A) :
    ∃ q : (res G A).Walk u v, q.support = p.support := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons a b c e p ih =>
    obtain ⟨q, hq⟩ := ih fun x hx => h x (by simp [hx])
    have hb : b ∈ (Walk.cons e p).support := by
      rw [Walk.support_cons]; exact List.mem_cons_of_mem _ p.start_mem_support
    have h1 : (res G A).Adj a b := ⟨e, h a (Walk.start_mem_support _), h b hb⟩
    refine ⟨.cons h1 q, ?_⟩; rw [Walk.support_cons, Walk.support_cons, hq]

lemma res_reach {G : SimpleGraph V} {A : Set V} {u v : V} (p : G.Walk u v)
    (h : ∀ x ∈ p.support, x ∈ A) : ∀ x ∈ p.support, (res G A).Reachable u x := by
  obtain ⟨q, hq⟩ := res_walk p h; intro x hx; exact ⟨q.takeUntil x (hq ▸ hx)⟩

lemma take_sub {G : SimpleGraph V} {u v x : V} {p : G.Walk u v} {n : ℕ}
    (h : x ∈ (p.take n).support) : x ∈ p.support := by
  rw [Walk.support_take] at h; exact List.mem_of_mem_take h

lemma drop_sub {G : SimpleGraph V} {u v x : V} {p : G.Walk u v} {n : ℕ}
    (h : x ∈ (p.drop n).support) : x ∈ p.support := by
  rw [Walk.drop_support_eq_support_drop_min] at h; exact List.mem_of_mem_drop h

lemma escape {H : SimpleGraph V} {A : Set V} {Z : V → Prop}
    (hZ : ∀ a ∈ A, ∀ v ∉ A, H.Adj a v → Z v) {u a : V} (hu : u ∉ A) (ha : a ∈ A)
    (h : H.Reachable u a) : ∃ z, Z z ∧ z ∉ A ∧ (res H Aᶜ).Reachable u z := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact absurd ha hu
  | @cons a b c e p ih =>
    by_cases hb : b ∈ A
    · exact ⟨a, hZ b hb a hu e.symm, hu, .refl _⟩
    · obtain ⟨z, h1, h2, h3⟩ := ih hb ha
      exact ⟨z, h1, h2, (Adj.reachable (G := res H Aᶜ) ⟨e, hu, hb⟩).trans h3⟩

noncomputable def nb (G : SimpleGraph V) (A : Finset V) (v : V) : Finset V :=
  A.filter fun w => G.Adj v w

lemma mem_nb {G : SimpleGraph V} {A : Finset V} {v w : V} : w ∈ nb G A v ↔ w ∈ A ∧ G.Adj v w := by
  simp [nb]

lemma nb_mono {G H : SimpleGraph V} {A C : Finset V} {v : V}
    (h : ∀ w ∈ A, G.Adj v w → w ∈ C ∧ H.Adj v w) : (nb G A v).card ≤ (nb H C v).card :=
  card_le_card fun w hw => mem_nb.2 (h w (mem_nb.1 hw).1 (mem_nb.1 hw).2)

lemma nb_swap (G : SimpleGraph V) (P Q : Finset V) :
    ∑ v ∈ P, (nb G Q v).card = ∑ w ∈ Q, (nb G P w).card := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := P) (t := Q) G.Adj
  simpa [nb, bipartiteAbove, bipartiteBelow, G.adj_comm] using this

lemma degree_induce (G : SimpleGraph V) (A : Finset V) (v : A) :
    (G.induce (A : Set V)).degree v = (nb G A v).card := by
  rw [← card_neighborFinset_eq_degree]; refine card_bij (fun w _ => (w : V)) ?_ ?_ ?_
  · intro w hw; exact mem_nb.2 ⟨w.2, by simpa using hw⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro w hw; exact ⟨⟨w, (mem_nb.1 hw).1⟩, by simpa using (mem_nb.1 hw).2, rfl⟩

lemma acyc_sum {H : SimpleGraph V} (h : H.IsAcyclic) (A : Finset V) :
    ∑ v ∈ A, (nb H A v).card ≤ 2 * A.card := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have : Nonempty A := hA.to_subtype
  obtain ⟨T, h1, -, h2⟩ := Connected.exists_isTree_le_of_le_of_isAcyclic
    (connected_top (V := A)) le_top (h.induce (A : Set V))
  have h3 := h2.card_edgeFinset
  have h4 : (H.induce (A : Set V)).edgeFinset.card ≤ T.edgeFinset.card :=
    card_le_card (edgeFinset_mono h1)
  have h5 := (H.induce (A : Set V)).sum_degrees_eq_twice_card_edges; simp only [degree_induce] at h5
  have h7 := (sum_coe_sort A (fun v => (nb H A v).card)).symm.trans (by convert h5)
  have h6 : Fintype.card A = A.card := Fintype.card_coe A; omega

lemma acyc_part {H : SimpleGraph V} (h : H.IsAcyclic) {W A : Finset V} (hA : A ⊆ W)
    (hd : ∀ v ∈ W, v ∉ A → 2 ≤ (nb H W v).card) : ∑ v ∈ A, (nb H W v).card ≤ 2 * A.card := by
  have h1 := acyc_sum h W; rw [← sum_sdiff hA] at h1
  have h2 : ∑ v ∈ W \ A, 2 ≤ ∑ v ∈ W \ A, (nb H W v).card :=
    sum_le_sum fun v hv => hd v (mem_sdiff.1 hv).1 (mem_sdiff.1 hv).2
  rw [sum_const, smul_eq_mul] at h2; have := card_sdiff_add_card_eq_card hA; omega

noncomputable def grow (H : SimpleGraph V) (W A : Finset V) : Finset V :=
  A ∪ W.filter fun v => ∃ a ∈ A, H.Adj a v

lemma grow_three {H : SimpleGraph V} (h : H.IsAcyclic) {W A : Finset V} (hA : A ⊆ W)
    (hd : ∀ v ∈ W, v ∉ A → 2 ≤ (nb H W v).card) : (grow H W A).card ≤ 3 * A.card := by
  have h1 := acyc_part h hA hd
  have h2 : W.filter (fun v => ∃ a ∈ A, H.Adj a v) ⊆ A.biUnion (nb H W) := by
    intro v hv; obtain ⟨h1, a, h2, h3⟩ := mem_filter.1 hv
    exact mem_biUnion.2 ⟨a, h2, mem_nb.2 ⟨h1, h3⟩⟩
  have h3 := (card_le_card h2).trans card_biUnion_le
  have h4 := card_union_le A (W.filter fun v => ∃ a ∈ A, H.Adj a v); unfold grow; omega

lemma grow_line {S : SimpleGraph V} {J A : Finset V} (hA : A ⊆ J)
    (hd : ∀ v ∈ J, v ∉ A → (nb S J v).card ≤ 2) :
    (grow S J A).card ≤ A.card + ∑ v ∈ J \ A, (nb S A v).card ∧
    ∑ v ∈ J \ grow S J A, (nb S (grow S J A) v).card ≤ ∑ v ∈ J \ A, (nb S A v).card := by
  set C := grow S J A with hC; have hCJ : C ⊆ J := union_subset hA (filter_subset _ _)
  have hAC : A ⊆ C := subset_union_left
  have h1 : ∀ v ∈ C \ A, 1 ≤ (nb S A v).card := by
    intro v hv; obtain ⟨h1, h2⟩ := mem_sdiff.1 hv; rcases mem_union.1 h1 with h | h
    · exact absurd h h2
    · obtain ⟨-, a, h3, h4⟩ := mem_filter.1 h; exact card_pos.2 ⟨a, mem_nb.2 ⟨h3, h4.symm⟩⟩
  have h2 : ∑ v ∈ C \ A, (nb S A v).card ≤ ∑ v ∈ J \ A, (nb S A v).card :=
    sum_le_sum_of_subset (sdiff_subset_sdiff hCJ le_rfl)
  constructor
  · have h3 : ∑ v ∈ C \ A, 1 ≤ ∑ v ∈ C \ A, (nb S A v).card := sum_le_sum h1
    rw [sum_const, smul_eq_mul, mul_one] at h3; have := card_sdiff_add_card_eq_card hAC; omega
  · refine le_trans ?_ h2
    have h3 : ∑ v ∈ J \ C, (nb S C v).card ≤ ∑ v ∈ J \ C, (nb S (C \ A) v).card := by
      refine sum_le_sum fun v hv => nb_mono fun w hw e => ⟨mem_sdiff.2 ⟨hw, fun hwA => ?_⟩, e⟩
      obtain ⟨h3, h4⟩ := mem_sdiff.1 hv
      exact h4 (mem_union_right _ (mem_filter.2 ⟨h3, w, hwA, e.symm⟩))
    rw [nb_swap S (J \ C) (C \ A)] at h3; refine h3.trans (sum_le_sum fun w hw => ?_)
    have h4 := h1 w hw; obtain ⟨h5, h6⟩ := mem_sdiff.1 hw; have h7 := hd w (hCJ h5) h6
    have h8 : (nb S (J \ C) w).card + (nb S A w).card ≤ (nb S J w).card := by
      rw [← card_union_of_disjoint]
      · refine card_le_card (union_subset ?_ ?_)
        · exact filter_subset_filter _ sdiff_subset
        · exact filter_subset_filter _ hA
      · refine disjoint_left.2 fun v h8 h9 => ?_
        exact (mem_sdiff.1 (mem_nb.1 h8).1).2 (hAC (mem_nb.1 h9).1)
    omega

lemma grow_reach {S : SimpleGraph V} {J : Finset V} (hJ : ∀ a b, S.Adj a b → a ∈ J) (n : ℕ) :
    ∀ (A : Finset V) {x y : V} (p : S.Walk x y), p.length ≤ n → y ∈ A →
      x ∈ (grow S J)^[n] A := by
  induction n with
  | zero =>
    intro A x y p hp hy; have := Walk.eq_of_length_eq_zero (Nat.le_zero.1 hp); subst this
    exact hy
  | succ n ih =>
    intro A x y p hp hy; rw [Function.iterate_succ_apply']
    cases p with
    | nil => exact mem_union_left _ (ih A .nil (by simp) hy)
    | cons e p =>
      have := ih A p (by simpa using hp) hy
      exact mem_union_right _ (mem_filter.2 ⟨hJ _ _ e, _, this, e.symm⟩)

def BV : Prop :=
  ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
    3 ≤ Fintype.card W → (univ.filter fun w => H.degree w < 3).card ≤ 2 → HasCloseCycles H

lemma bv_on (bv : BV.{u}) {G : SimpleGraph V} (U A : Finset V) (h3 : 3 ≤ U.card) (hA : A.card ≤ 2)
    (h : ∀ v ∈ U, v ∉ A → 3 ≤ (nb G U v).card) : HasCloseCycles G := by
  obtain ⟨u, v, p, q, hp, hq, hl⟩ := bv U (G.induce (U : Set V)) (by simpa using h3) (by
    refine le_trans (card_le_card_of_injOn (fun w => (w : V)) ?_ ?_) hA
    · intro w hw; by_contra hc; have h1 := h w w.2 hc
      rw [← degree_induce] at h1; have h2 := (mem_filter.1 hw).2; omega
    · intro a _ b _ hab; exact Subtype.ext hab)
  let f := (Embedding.induce (G := G) (U : Set V)).toHom
  have hf : Function.Injective f := Subtype.val_injective
  exact ⟨f u, f v, p.map f, q.map f, hp.map hf, hq.map hf, by simpa using hl⟩

lemma acyc_avoid {G : SimpleGraph V} {X Y : Set V} {v : V} {C : (res G X).Walk v v}
    (hC : C.IsCycle) (h : ∀ x ∈ C.support, x ∈ Y) : ¬ (res G Y).IsAcyclic := by
  intro hY
  have h1 : ∀ e ∈ C.edges, e ∈ (res G Y).edgeSet := by
    intro e he
    induction e with
    | _ a b =>
      exact ⟨(C.adj_of_mem_edges he).1, h a (C.fst_mem_support_of_mem_edges he),
        h b (C.snd_mem_support_of_mem_edges he)⟩
  exact hY _ (hC.transfer h1)

lemma cycle_card {G : SimpleGraph V} {v : V} {C : G.Walk v v} (hC : C.IsCycle) {U : Finset V}
    (h : ∀ x ∈ C.support, x ∈ U) : 3 ≤ U.card := by
  have h1 := List.toFinset_card_of_nodup hC.support_nodup
  have h2 : C.support.tail.toFinset ⊆ U := fun x hx =>
    h x (List.mem_of_mem_tail (List.mem_toFinset.1 hx))
  have h3 := card_le_card h2; have h4 := hC.three_le_length; have h5 := C.length_support
  rw [h1, List.length_tail] at h3; omega

lemma forest [Fintype V] (bv : BV.{u}) {G : SimpleGraph V} (ng : ¬ HasCloseCycles G)
    {J : Finset V} (low : ∀ v ∉ J, 3 ≤ (nb G univ v).card) (ne : J.Nonempty)
    (conn : ∀ u ∈ J, ∀ v ∈ J, (res G (J : Set V)).Reachable u v) :
    (res G (J : Set V)ᶜ).IsAcyclic := by
  by_contra hcon
  let P : Finset V → Prop := fun M => J ⊆ M ∧
    (∀ u ∈ M, ∀ v ∈ M, (res G (M : Set V)).Reachable u v) ∧ ¬ (res G (M : Set V)ᶜ).IsAcyclic
  obtain ⟨M, hM, hmax⟩ := exists_max_image (univ.filter P) card
    ⟨J, mem_filter.2 ⟨mem_univ _, le_rfl, conn, hcon⟩⟩
  obtain ⟨-, hJM, hMc, hMa⟩ := mem_filter.1 hM
  have hstep : ∀ a ∉ M, ∀ m ∈ M, G.Adj a m →
      (res G ((insert a M : Finset V) : Set V)ᶜ).IsAcyclic := by
    intro a ha m hm e; by_contra hc; have h1 : M ⊆ insert a M := subset_insert _ _
    have h2 : ∀ u ∈ insert a M, (res G ((insert a M : Finset V) : Set V)).Reachable u m := by
      intro u hu; rcases mem_insert.1 hu with rfl | hu
      · exact Adj.reachable ⟨e, by simp, by simp [hm]⟩
      · exact (hMc u hu m hm).mono (res_mono le_rfl (coe_subset.2 h1))
    have h3 := hmax (insert a M) (mem_filter.2 ⟨mem_univ _, hJM.trans h1,
      fun u hu v hv => (h2 u hu).trans (h2 v hv).symm, hc⟩)
    rw [card_insert_of_notMem ha] at h3; omega
  unfold SimpleGraph.IsAcyclic at hMa; push Not at hMa; obtain ⟨v0, C0, hC0⟩ := hMa
  have hC0M : ∀ x ∈ C0.support, x ∉ M := by
    have h1 : v0 ∈ (M : Set V)ᶜ := by
      cases C0 with
      | nil => exact absurd rfl hC0.ne_nil
      | cons e p => exact e.2.1
    intro x hx; simpa using res_support C0 h1 x hx
  let A := univ.filter fun a => a ∉ M ∧ ∃ m ∈ M, G.Adj a m
  have hAM : ∀ v ∉ M, v ∉ A → ∀ w, G.Adj v w → w ∉ M := fun v hv hvA w e hw =>
    hvA (mem_filter.2 ⟨mem_univ _, hv, w, hw, e⟩)
  have hAon : ∀ a ∈ A, a ∈ C0.support := by
    intro a ha; obtain ⟨-, h1, m, h2, h3⟩ := mem_filter.1 ha; by_contra h4
    refine acyc_avoid hC0 (fun x hx => ?_) (hstep a h1 m h2 h3); have := hC0M x hx
    simp only [coe_insert, Set.mem_compl_iff, Set.mem_insert_iff, mem_coe, not_or]
    exact ⟨fun h => h4 (h ▸ hx), this⟩
  have hn := hC0.three_le_length; by_cases hA2 : A.card ≤ 2
  · refine ng (bv_on bv Mᶜ A (cycle_card hC0 fun x hx => mem_compl.2 (hC0M x hx)) hA2 ?_)
    intro v hv hvA; have hv := mem_compl.1 hv
    exact (low v fun h => hv (hJM h)).trans
      (nb_mono fun w _ e => ⟨mem_compl.2 (hAM v hv hvA w e), e⟩)
  by_cases hall : ∀ x ∈ C0.support, x ∈ A
  · set s := C0.length / 2 + 1 with hs
    obtain ⟨-, -, m0, hm0, e0⟩ := mem_filter.1 (hall _ C0.start_mem_support)
    obtain ⟨-, -, m1, hm1, e1⟩ := mem_filter.1 (hall _ (C0.getVert_mem_support s))
    obtain ⟨Q, hQ, hQM⟩ := res_path (hMc m0 hm0 m1 hm1) (by simpa using hm0)
    have hle := res_le G (M : Set V)ᶜ
    have l1 := loop ((C0.take s).mapLe hle) Q ((hC0.isPath_take (by omega)).mapLe hle) hQ
      (fun a ha hq => hC0M a (take_sub (n := s) (by simpa using ha))
        (by simpa using hQM a hq)) e0 e1 (by simp [Walk.take_length]; omega)
    have l2 := loop ((C0.drop s).mapLe hle).reverse Q
      ((hC0.isPath_drop (by omega)).mapLe hle).reverse hQ
      (fun a ha hq => hC0M a (drop_sub (n := s) (by simpa using ha))
        (by simpa using hQM a hq)) e0 e1 (by simp [Walk.drop_length]; omega)
    simp only [Walk.length_mapLe, Walk.length_reverse,
      Walk.take_length, Walk.drop_length] at l1 l2
    exact ng (close l2 l1 (by omega) (by omega))
  push Not at hall; obtain ⟨c, hc, hcA⟩ := hall; set C := C0.rotate c hc with hCdef
  have hC : C.IsCycle := hC0.rotate hc; have hlen : C.length = C0.length := C0.length_rotate c hc
  have hCM : ∀ x ∈ C.support, x ∉ M := fun x hx =>
    hC0M x ((C0.mem_support_rotate_iff c hc).1 hx)
  have hinj := hC.getVert_injOn'
  have hidx : ∀ a ∈ A, ∃ k, k < C.length ∧ C.getVert k = a := by
    intro a ha
    obtain ⟨k, hk, hk'⟩ := Walk.mem_support_iff_exists_getVert.1
      ((C0.mem_support_rotate_iff c hc).2 (hAon a ha))
    rcases hk'.lt_or_eq with h | h
    · exact ⟨k, h, hk⟩
    · rw [h, Walk.getVert_length] at hk; exact absurd (hk ▸ ha) hcA
  let I := (range C.length).filter fun k => C.getVert k ∈ A
  have hI : I.Nonempty := by
    obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < A.card); obtain ⟨k, h1, h2⟩ := hidx a ha
    exact ⟨k, mem_filter.2 ⟨mem_range.2 h1, h2 ▸ ha⟩⟩
  obtain ⟨hi1, hi2⟩ := mem_filter.1 (I.min'_mem hI)
  obtain ⟨hj1, hj2⟩ := mem_filter.1 (I.max'_mem hI); set i := I.min' hI; set j := I.max' hI
  have hij : ∀ k < C.length, C.getVert k ∈ A → i ≤ k ∧ k ≤ j := fun k hk h =>
    ⟨I.min'_le _ (mem_filter.2 ⟨mem_range.2 hk, h⟩), I.le_max' _ (mem_filter.2 ⟨mem_range.2 hk, h⟩)⟩
  rw [mem_range] at hi1 hj1; let K : Set V := {x | x ∉ M ∧ x ≠ C.getVert i ∧ x ≠ C.getVert j}
  have hcK : c ∈ K := ⟨hCM c C.start_mem_support, fun h => hcA (h ▸ hi2), fun h => hcA (h ▸ hj2)⟩
  let X := univ.filter fun x => (res G K).Reachable c x
  have hXA : ∀ x ∈ X, x ∉ A := by
    intro x hx hxA; have hx := (mem_filter.1 hx).2; obtain ⟨-, hxi, hxj⟩ := res_mem hx hcK
    obtain ⟨k, hk, rfl⟩ := hidx x hxA; obtain ⟨h1, h2⟩ := hij k hk hxA
    have h3 : i ≠ k := fun h => hxi (h ▸ rfl); have h4 : k ≠ j := fun h => hxj (h ▸ rfl)
    obtain ⟨-, h5, m, h6, h7⟩ := mem_filter.1 hj2; have hac := hstep _ h5 m h6 h7
    have h8 : ∀ y ∈ (C.take k).support, y ∈
        ((insert (C.getVert j) M : Finset V) : Set V)ᶜ := by
      intro y hy; obtain ⟨l, hl, hl'⟩ := Walk.mem_support_iff_exists_getVert.1 hy
      rw [Walk.take_getVert] at hl
      simp only [coe_insert, Set.mem_compl_iff, Set.mem_insert_iff, mem_coe, not_or]
      refine ⟨fun h => ?_, hCM y (take_sub hy)⟩
      have := hinj (show k ⊓ l ≤ C.length - 1 by omega) (show j ≤ C.length - 1 by omega)
        (hl.trans h)
      omega
    have hle := res_le G (M : Set V)ᶜ
    obtain ⟨q1, hq1⟩ := res_walk ((C.take k).mapLe hle) fun y hy => h8 y (by simpa using hy)
    have hp1 : q1.IsPath := by
      rw [Walk.isPath_def, hq1, ← Walk.isPath_def]; exact (hC.isPath_take hk).mapLe hle
    obtain ⟨q2, hp2⟩ := hx.exists_isPath
    have hKK : res G K ≤ res G ((insert (C.getVert j) M : Finset V) : Set V)ᶜ :=
      res_mono le_rfl fun y hy => by simpa using ⟨hy.2.2, hy.1⟩
    have h9 := congrArg (fun p => (p : (res G _).Walk _ _).support)
      (congrArg Subtype.val ((hac.subsingleton_path _ _).elim ⟨q1, hp1⟩ ⟨q2.mapLe hKK, hp2.mapLe hKK⟩))
    simp [hq1] at h9
    have h10 : C.getVert i ∈ (C.take k).support := by
      have := (C.take k).getVert_mem_support i; rwa [Walk.take_getVert, min_eq_right h1] at this
    rw [h9] at h10; exact (res_support q2 hcK _ h10).2.1 rfl
  refine ng (bv_on bv (X ∪ {C.getVert i, C.getVert j}) {C.getVert i, C.getVert j} ?_
    card_le_two ?_)
  · have h1 : C.getVert i ≠ C.getVert j := by
      intro h; refine hA2 ((card_le_card (t := {C.getVert i}) fun a ha => ?_).trans (by simp))
      obtain ⟨k, hk, rfl⟩ := hidx a ha
      have h2 := hinj (show i ≤ C.length - 1 by omega) (show j ≤ C.length - 1 by omega) h
      have h3 := hij k hk ha; rw [mem_singleton, show k = i by omega]
    have h2 : ({c, C.getVert i, C.getVert j} : Finset V).card = 3 :=
      card_eq_three.2 ⟨_, _, _, hcK.2.1, hcK.2.2, h1, rfl⟩
    rw [← h2]; refine card_le_card fun x hx => ?_; rcases mem_insert.1 hx with rfl | hx
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, .refl _⟩)
    · exact mem_union_right _ hx
  · intro v hv hv2; have hvX : v ∈ X := (mem_union.1 hv).resolve_right hv2
    have hvr := (mem_filter.1 hvX).2; have hvK := res_mem hvr hcK
    refine (low v fun h => hvK.1 (hJM h)).trans (nb_mono fun w _ e => ⟨?_, e⟩)
    by_cases hw : w = C.getVert i ∨ w = C.getVert j
    · exact mem_union_right _ (by simpa using hw)
    · have hwK : w ∈ K := ⟨hAM v hvK.1 (hXA v hvX) w e, fun h => hw (.inl h), fun h => hw (.inr h)⟩
      exact mem_union_left _ (mem_filter.2 ⟨mem_univ _,
        hvr.trans (Adj.reachable ⟨e, hvK, hwK⟩)⟩)

variable [Fintype V] {G S : SimpleGraph V} {J : Finset V} {g : ℕ → V}

structure Ctx (G : SimpleGraph V) (J : Finset V) (S : SimpleGraph V) : Prop where
  ng : ¬ HasCloseCycles G
  low : ∀ v ∉ J, 3 ≤ (nb G univ v).card
  sub : ∀ u v, S.Adj u v → G.Adj u v ∧ u ∈ J ∧ v ∈ J
  conn : ∀ u ∈ J, ∀ v ∈ J, S.Reachable u v
  acyc : S.IsAcyclic
  mini : ∀ J' : Finset V, (∀ v ∉ J', 3 ≤ (nb G univ v).card) → J'.Nonempty →
    (∀ u ∈ J', ∀ v ∈ J', (res G (J' : Set V)).Reachable u v) → J.card ≤ J'.card

structure Line (G S : SimpleGraph V) (g : ℕ → V) : Prop where
  inj : ∀ i j, i ≤ 10 → j ≤ 10 → g i = g j → i = j
  nbr : ∀ i, 1 ≤ i → i ≤ 9 → ∀ v, S.Adj (g i) v → v = g (i - 1) ∨ v = g (i + 1)
  adj : ∀ i, i ≤ 9 → S.Adj (g i) (g (i + 1))
  free : ∀ i, 1 ≤ i → i ≤ 9 → 3 ≤ (nb G univ (g i)).card

lemma Line.rev (h : Line G S g) :
    Line G S fun i => g (10 - i) where
  inj i j hi hj e := by
    have := h.inj _ _ (by omega) (by omega) e; omega
  nbr i hi hi' v e := by
    have := h.nbr (10 - i) (by omega) (by omega) v e
    rw [show 10 - i - 1 = 10 - (i + 1) by omega, show 10 - i + 1 = 10 - (i - 1) by omega] at this
    exact this.symm
  adj i hi := by
    have := h.adj (10 - (i + 1)) (by omega); rw [show 10 - (i + 1) + 1 = 10 - i by omega] at this
    exact this.symm
  free i hi hi' := h.free (10 - i) (by omega) (by omega)

lemma Line.mem (h : Line G S g)
    (c : Ctx G J S) {i : ℕ} (hi : i ≤ 10) : g i ∈ J := by
  rcases Nat.lt_or_ge i 10 with h1 | h1
  · exact (c.sub _ _ (h.adj i (by omega))).2.1
  · have := (c.sub _ _ (h.adj 9 le_rfl)).2.2; rwa [show i = 9 + 1 by omega]

noncomputable def seg (g : ℕ → V) (a b : ℕ) : Finset V := (Icc a b).image g

lemma mem_seg {g : ℕ → V} {a b : ℕ} {x : V} : x ∈ seg g a b ↔ ∃ i, a ≤ i ∧ i ≤ b ∧ g i = x := by
  simp [seg, and_assoc]

lemma Line.exit (h : Line G S g)
    (c : Ctx G J S) {a b : ℕ} (hab : a ≤ b) (hb : b + 1 ≤ 9) {u : V} (hu : u ∈ J)
    (hu' : u ∉ seg g (a + 1) (b + 1)) :
    ∃ z, (z = g a ∨ z = g (b + 2)) ∧ (res S (seg g (a + 1) (b + 1) : Set V)ᶜ).Reachable u z := by
  obtain ⟨z, h1, -, h2⟩ := escape (H := S) (A := (seg g (a + 1) (b + 1) : Set V))
    (Z := fun z => z = g a ∨ z = g (b + 2)) (a := g (a + 1)) (u := u) (by
      intro x hx v hv e; obtain ⟨i, h1, h2, rfl⟩ := mem_seg.1 (mem_coe.1 hx)
      have hv : ∀ k, a + 1 ≤ k → k ≤ b + 1 → g k ≠ v := fun k h3 h4 h5 =>
        hv (mem_coe.2 (mem_seg.2 ⟨k, h3, h4, h5⟩))
      rcases h.nbr i (by omega) (by omega) v e with rfl | rfl
      · by_cases h3 : i = a + 1
        · exact .inl (by rw [h3]; rfl)
        · exact absurd rfl (hv (i - 1) (by omega) (by omega))
      · by_cases h3 : i = b + 1
        · exact .inr (by rw [h3])
        · exact absurd rfl (hv (i + 1) (by omega) (by omega)))
    (by simpa using hu') (mem_coe.2 (mem_seg.2 ⟨a + 1, le_rfl, by omega, rfl⟩))
    (c.conn u hu _ (h.mem c (by omega)))
  exact ⟨z, h1, h2⟩

lemma exch (c : Ctx G J S)
    (h : Line G S g) {a l : ℕ} (ha : a + l + 1 ≤ 9) {u : V} (hu : u ∈ J) (hne : u ≠ g a)
    (hu' : u ∉ seg g (a + 1) (a + l + 1)) (Q : G.Walk (g a) u) (hQ : Q.length = l + 1)
    (hJ : ∀ x ∈ Q.support, x = g a ∨ x = u ∨ x ∉ J)
    (hr : (res S (seg g (a + 1) (a + l + 1) : Set V)ᶜ).Reachable u (g (a + l + 2))) : False := by
  set A := seg g (a + 1) (a + l + 1) with hA
  have hAJ : A ⊆ J := by
    intro x hx; obtain ⟨i, h1, h2, rfl⟩ := mem_seg.1 hx; exact h.mem c (by omega)
  have hAc : A.card = l + 1 := by
    rw [hA, seg, card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro i hi j hj e; have hi := mem_Icc.1 (mem_coe.1 hi); have hj := mem_Icc.1 (mem_coe.1 hj)
      exact h.inj i j (by omega) (by omega) e
  have hgA : g a ∉ A := by
    intro hx; obtain ⟨i, h1, h2, h3⟩ := mem_seg.1 hx; have := h.inj _ _ (by omega) (by omega) h3
    omega
  have hgJ : g a ∈ J := h.mem c (by omega); let D := (Q.support.toFinset.erase (g a)).erase u
  have hD : D.card ≤ l := by
    have h1 : Q.support.toFinset.card ≤ l + 2 := by
      have := Q.support.toFinset_card_le; rwa [Q.length_support, hQ] at this
    have h2 : g a ∈ Q.support.toFinset := by simp
    have h3 : u ∈ Q.support.toFinset.erase (g a) := mem_erase.2 ⟨hne, by simp⟩
    have h4 := card_erase_of_mem h3; rw [card_erase_of_mem h2] at h4; change D.card = _ at h4
    omega
  let J' := (J \ A) ∪ D
  have hQJ : ∀ x ∈ Q.support, x ∈ (J' : Set V) := by
    intro x hx; by_cases h1 : x = g a
    · exact mem_union_left _ (mem_sdiff.2 ⟨h1 ▸ hgJ, h1 ▸ hgA⟩)
    by_cases h2 : x = u
    · exact mem_union_left _ (mem_sdiff.2 ⟨h2 ▸ hu, h2 ▸ hu'⟩)
    · exact mem_union_right _ (mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, List.mem_toFinset.2 hx⟩⟩)
  have hSJ : res S (A : Set V)ᶜ ≤ res G (J' : Set V) := by
    intro x y e; obtain ⟨h1, h2, h3⟩ := c.sub x y e.1
    exact ⟨h1, mem_union_left _ (mem_sdiff.2 ⟨h2, e.2.1⟩),
      mem_union_left _ (mem_sdiff.2 ⟨h3, e.2.2⟩)⟩
  have hQr := res_reach Q hQJ
  have hall : ∀ w ∈ J', (res G (J' : Set V)).Reachable (g a) w := by
    intro w hw; rcases mem_union.1 hw with hw | hw
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 hw
      obtain ⟨z, rfl | rfl, h3⟩ := h.exit c (a := a) (b := a + l) (by omega) ha h1 h2
      · exact (h3.mono hSJ).symm
      · exact ((hQr u Q.end_mem_support).trans (hr.mono hSJ)).trans (h3.mono hSJ).symm
    · exact hQr w (List.mem_toFinset.1 (mem_of_mem_erase (mem_of_mem_erase hw)))
  have h1 := c.mini J' (by
      intro v hv; by_cases h1 : v ∈ J
      · by_cases h2 : v ∈ A
        · obtain ⟨i, h3, h4, rfl⟩ := mem_seg.1 h2; exact h.free i (by omega) (by omega)
        · exact absurd (mem_union_left _ (mem_sdiff.2 ⟨h1, h2⟩)) hv
      · exact c.low v h1)
    ⟨g a, hQJ _ Q.start_mem_support⟩ fun x hx y hy => (hall x hx).symm.trans (hall y hy)
  have h2 := card_union_le (J \ A) D; have h3 := card_sdiff_add_card_eq_card hAJ
  have h4 : J'.card = ((J \ A) ∪ D).card := rfl; omega

lemma seg_mono (g : ℕ → V) {a b a' b' : ℕ} (h : a' ≤ a) (h' : b ≤ b') :
    seg g a b ⊆ seg g a' b' := by
  intro x hx; obtain ⟨i, h1, h2, h3⟩ := mem_seg.1 hx; exact mem_seg.2 ⟨i, by omega, by omega, h3⟩

lemma near (c : Ctx G J S)
    (h : Line G S g) {l : ℕ} (hl : l ≤ 3) {u : V} (hu : u ∈ J) (Q : G.Walk (g 5) u)
    (hQ : Q.length = l + 1) (hJ : ∀ x ∈ Q.support, x = g 5 ∨ x = u ∨ x ∉ J) :
    ∃ i, 4 ≤ i + l ∧ i ≤ 6 + l ∧ g i = u := by
  by_contra hcon
  have hu' : u ∉ seg g (3 - l + 1) (5 + l + 1) := by
    intro hx; obtain ⟨i, h1, h2, h3⟩ := mem_seg.1 hx; exact hcon ⟨i, by omega, by omega, h3⟩
  have hne : u ≠ g 5 := fun e => hcon ⟨5, by omega, by omega, e.symm⟩
  obtain ⟨z, hz, hr⟩ := h.exit c (by omega) (by omega) hu hu'; rcases hz with rfl | rfl
  · have hsub : seg (fun i => g (10 - i)) (5 + 1) (5 + l + 1) ⊆ seg g (3 - l + 1) (5 + l + 1) := by
      intro x hx; obtain ⟨i, h1, h2, h3⟩ := mem_seg.1 hx
      exact mem_seg.2 ⟨10 - i, by omega, by omega, h3⟩
    refine exch c h.rev (a := 5) (l := l) (by omega) hu hne (fun hx => hu' (hsub hx)) Q hQ hJ ?_
    have := hr.mono (res_mono le_rfl (Set.compl_subset_compl.2 (coe_subset.2 hsub)))
    simpa only [show 10 - (5 + l + 2) = 3 - l by omega] using this
  · have hsub := seg_mono g (show 3 - l + 1 ≤ 5 + 1 by omega) (le_refl (5 + l + 1))
    exact exch c h (a := 5) (by omega) hu hne (fun hx => hu' (hsub hx)) Q hQ hJ
      (hr.mono (res_mono le_rfl (Set.compl_subset_compl.2 (coe_subset.2 hsub))))

lemma Line.path (h : Line G S g) (a d : ℕ)
    (hd : a + d ≤ 10) : ∃ P : S.Walk (g a) (g (a + d)), P.IsPath ∧ P.length = d ∧
      ∀ x ∈ P.support, ∃ i, a ≤ i ∧ i ≤ a + d ∧ g i = x := by
  induction d with
  | zero => exact ⟨.nil, by simp, rfl, fun x hx =>
    ⟨a, le_rfl, le_rfl, (Walk.mem_support_nil_iff.1 hx).symm⟩⟩
  | succ d ih =>
    obtain ⟨P, h1, h2, h3⟩ := ih (by omega)
    refine ⟨P.concat (h.adj (a + d) (by omega)), h1.concat (fun hx => ?_) _, by simp [h2], ?_⟩
    · obtain ⟨i, h4, h5, h6⟩ := h3 _ hx; have := h.inj _ _ (by omega) (by omega) h6; omega
    · intro x hx; rw [Walk.support_concat, List.mem_append] at hx; rcases hx with hx | hx
      · obtain ⟨i, h4, h5, h6⟩ := h3 _ hx; exact ⟨i, h4, by omega, h6⟩
      · exact ⟨a + (d + 1), by omega, le_rfl, (List.mem_singleton.1 hx).symm⟩

lemma far (c : Ctx G J S)
    (h : Line G S g) {a b l : ℕ} (hab : a + l + 2 ≤ b) (hb : b ≤ 9) (Q : G.Walk (g a) (g b))
    (hQ : Q.length = l + 1) (hJ : ∀ x ∈ Q.support, x = g a ∨ x = g b ∨ x ∉ J) : False := by
  have h1 : ∀ i, a + l + 2 ≤ i → i ≤ b → g i ∉ seg g (a + 1) (a + l + 1) := by
    intro i h1 h2 hx; obtain ⟨j, h3, h4, h5⟩ := mem_seg.1 hx
    have := h.inj _ _ (by omega) (by omega) h5; omega
  refine exch c h (by omega) (h.mem c (by omega)) (fun e => ?_) (h1 b hab le_rfl) Q hQ hJ ?_
  · have := h.inj _ _ (by omega) (by omega) e; omega
  · have h2 := h.path (a + l + 2) (b - (a + l + 2)) (by omega)
    rw [show a + l + 2 + (b - (a + l + 2)) = b by omega] at h2; obtain ⟨P, -, -, h2⟩ := h2
    refine (res_reach P (fun x hx => ?_) _ P.end_mem_support).symm
    obtain ⟨i, h3, h4, rfl⟩ := h2 x hx; exact h1 i h3 h4

lemma lcyc (c : Ctx G J S)
    (h : Line G S g) {s t : V} (P : G.Walk s t) (hP : P.IsPath) {a b : ℕ} (ha : a ≤ 10)
    (hb : b ≤ 10) (hd : ∀ x ∈ P.support, ∀ i, (a ≤ i ∨ b ≤ i) → (i ≤ a ∨ i ≤ b) → g i ≠ x)
    (h1 : G.Adj s (g a)) (h2 : G.Adj t (g b)) (hl : 1 ≤ P.length) :
    Cyc G (P.length + ((a - b) + (b - a)) + 2) := by
  have hle : S ≤ G := fun x y e => (c.sub x y e).1; rcases le_total a b with hab | hab
  · obtain ⟨R, h3, h4, h5⟩ := h.path a (b - a) (by omega)
    have h6 := loop P ((R.mapLe hle).copy rfl (by rw [show a + (b - a) = b by omega])) hP
      (by simpa using h3) (fun x hx hx' => ?_) h1 h2 (by omega)
    · simpa [h4, show a - b = 0 by omega] using h6
    · obtain ⟨i, h7, h8, h9⟩ := h5 x (by simpa using hx'); exact hd x hx i (by omega) (by omega) h9
  · obtain ⟨R, h3, h4, h5⟩ := h.path b (a - b) (by omega)
    have h6 := loop P ((R.mapLe hle).reverse.copy (by rw [show b + (a - b) = a by omega]) rfl) hP
      (by simpa using h3) (fun x hx hx' => ?_) h1 h2 (by omega)
    · simpa [h4, show b - a = 0 by omega] using h6
    · obtain ⟨i, h7, h8, h9⟩ := h5 x (by simpa using hx'); exact hd x hx i (by omega) (by omega) h9

lemma heavyR (bv : BV.{u})
    (c : Ctx G J S) (h : Line G S g) {d : ℕ} (hd : d = 1 ∨ d = 2) {t : V} (ht : t ∉ J)
    (h1 : G.Adj t (g 5)) (h2 : G.Adj t (g (5 + d))) (h3 : d = 2 → ¬ G.Adj t (g 6)) : False := by
  have core : ∀ w u, w ∉ J → (res G (J : Set V)ᶜ).Reachable t w → u ∈ J → G.Adj w u →
      (d = 2 → u ≠ g 6) → ¬ (w = t ∧ (u = g 5 ∨ u = g (5 + d))) → False := by
    intro w u hw hr hu e h4 h5
    have hsJ : seg g (4 + 1) (4 + d + 1) ⊆ J := by
      intro x hx; obtain ⟨i, -, h6, rfl⟩ := mem_seg.1 hx; exact h.mem c (by omega)
    have hJK : (J : Set V)ᶜ ⊆ (seg g (4 + 1) (4 + d + 1) : Set V)ᶜ :=
      Set.compl_subset_compl.2 (coe_subset.2 hsJ)
    have hr1 := hr.mono (res_mono (le_refl G) hJK)
    obtain ⟨z, hzt, hz, hzg⟩ : ∃ z, z ≠ t ∧
        (res G (seg g (4 + 1) (4 + d + 1) : Set V)ᶜ).Reachable t z ∧
        (G.Adj z (g 5) ∨ G.Adj z (g (5 + d))) := by
      by_cases h6 : u = g 5 ∨ u = g (5 + d)
      · exact ⟨w, fun e' => h5 ⟨e', h6⟩, hr1, by
          rcases h6 with rfl | rfl; exacts [.inl e, .inr e]⟩
      · have hu' : u ∉ seg g (4 + 1) (4 + d + 1) := by
          intro hx; obtain ⟨i, h7, h8, h9⟩ := mem_seg.1 hx
          obtain h' | h' | h' : i = 5 ∨ i = 5 + d ∨ (d = 2 ∧ i = 6) := by omega
          · exact h6 (.inl (h' ▸ h9.symm))
          · exact h6 (.inr (h' ▸ h9.symm))
          · exact h4 h'.1 (h'.2 ▸ h9.symm)
        obtain ⟨z, hz, hr2⟩ := h.exit c (a := 4) (b := 4 + d) (by omega) (by omega) hu hu'
        have hzJ : z ∈ J := by rcases hz with rfl | rfl <;> exact h.mem c (by omega)
        refine ⟨z, fun e' => ht (e' ▸ hzJ), (hr1.trans (Adj.reachable
          ⟨e, hJK (by simpa using hw), by simpa using hu'⟩)).trans
          (hr2.mono (res_mono (fun x y e => (c.sub x y e).1) le_rfl)), ?_⟩
        rcases hz with rfl | rfl
        · exact .inl (c.sub _ _ (h.adj 4 (by omega))).1
        · have := (c.sub _ _ (h.adj (5 + d) (by omega))).1.symm
          rw [show 5 + d + 1 = 4 + d + 2 by omega] at this; exact .inr this
    obtain ⟨P, hP, hPK⟩ := res_path hz (hJK (by simpa using ht))
    have hl : 1 ≤ P.length := Nat.one_le_iff_ne_zero.2 fun h0 =>
      hzt (Walk.eq_of_length_eq_zero h0).symm
    have hav : ∀ x ∈ P.support, ∀ i, 5 ≤ i → i ≤ 5 + d → g i ≠ x := fun x hx i h6 h7 h8 =>
      hPK x hx (mem_coe.2 (mem_seg.2 ⟨i, by omega, by omega, h8⟩))
    have L : ∀ {a b : ℕ}, 5 ≤ a → a ≤ 5 + d → 5 ≤ b → b ≤ 5 + d → G.Adj t (g a) → G.Adj z (g b) →
        Cyc G (P.length + ((a - b) + (b - a)) + 2) := fun _ _ _ _ e1 e2 => lcyc c h P hP (by omega)
      (by omega) (fun x hx i _ _ => hav x hx i (by omega) (by omega)) e1 e2 hl
    have hd5 : 5 ≤ 5 + d := by omega
    rcases hzg with hz | hz
    · exact c.ng (close (L le_rfl hd5 le_rfl hd5 h1 hz) (L hd5 le_rfl le_rfl hd5 h2 hz)
        (by omega) (by omega))
    · exact c.ng (close (L hd5 le_rfl hd5 le_rfl h2 hz) (L le_rfl hd5 hd5 le_rfl h1 hz)
        (by omega) (by omega))
  let T := univ.filter fun w => (res G (J : Set V)ᶜ).Reachable t w
  have hTJ : ∀ v ∈ T, v ∉ J := fun v hv => by
    simpa using res_mem (mem_filter.1 hv).2 (show t ∈ (J : Set V)ᶜ by simpa using ht)
  have hTadj : ∀ v ∈ T, ∀ w ∉ J, G.Adj v w → w ∈ T := fun v hv w hw e =>
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2.trans (Adj.reachable
      ⟨e, by simpa using hTJ v hv, by simpa using hw⟩)⟩
  have htT : t ∈ T := mem_filter.2 ⟨mem_univ _, .refl _⟩
  have hU : ∀ v ∈ T, v ≠ t → 3 ≤ (nb G (T ∪ {g 6}) v).card := by
    intro v hv hvt; refine (c.low v (hTJ v hv)).trans (nb_mono fun w _ e => ⟨?_, e⟩)
    by_cases hw : w ∈ J
    · by_contra hwU
      exact core v w (hTJ v hv) (mem_filter.1 hv).2 hw e
        (fun _ h' => hwU (mem_union_right _ (by simp [h']))) (fun h' => hvt h'.1)
    · exact mem_union_left _ (hTadj v hv w hw e)
  obtain ⟨s, hs, e⟩ : ∃ s, s ∉ J ∧ G.Adj t s := by
    by_contra hcon; push Not at hcon
    have h4 : nb G univ t ⊆ {g 5, g (5 + d)} := by
      intro w hw; have e := (mem_nb.1 hw).2; by_contra hw'
      exact core t w ht (.refl _) (by_contra fun hwJ => hcon w hwJ e) e
        (fun h5 h6 => h3 h5 (h6 ▸ e)) (fun h' => hw' (by simpa using h'.2))
    have h5 := (c.low t ht).trans ((card_le_card h4).trans card_le_two); omega
  refine c.ng (bv_on bv (T ∪ {g 6}) {t, g 6}
    ((hU s (hTadj t htT s hs e) e.ne').trans (card_le_card (filter_subset _ _))) card_le_two ?_)
  intro v hv hv'; simp only [mem_insert, mem_singleton, not_or] at hv'
  exact hU v ((mem_union.1 hv).resolve_right fun h => hv'.2 (mem_singleton.1 h)) hv'.1

lemma heavy (bv : BV.{u})
    (c : Ctx G J S) (h : Line G S g) {t u : V} (ht : t ∉ J) (h1 : G.Adj t (g 5)) (hu : u ∈ J)
    (h2 : G.Adj t u) : u = g 5 := by
  have key : ∀ g', Line G S g' → G.Adj t (g' 5) → ¬ G.Adj t (g' 6) ∧ ¬ G.Adj t (g' 7) := by
    intro g' h' h3
    have h4 : ¬ G.Adj t (g' 6) := fun e => heavyR bv c h' (.inl rfl) ht h3 e (by simp)
    exact ⟨h4, fun e => heavyR bv c h' (.inr rfl) ht h3 e fun _ => h4⟩
  obtain ⟨i, h3, h4, rfl⟩ := near c h (l := 1) (by omega) hu (.cons h1.symm (.cons h2 .nil)) rfl
    (by simp [ht])
  have h5 := key g h h1; have h6 := key _ h.rev h1; have h7 : 3 ≤ i := by omega
  have h8 : i ≤ 7 := by omega
  clear h3 h4; interval_cases i
  · exact absurd h2 h6.2
  · exact absurd h2 h6.1
  · rfl
  · exact absurd h2 h5.1
  · exact absurd h2 h5.2

lemma four (c : Ctx G J S)
    (h : Line G S g) {a b s t x y z : V} (ha : a ∉ J) (hb : b ∉ J) (hs : s ∉ J) (ht : t ∉ J)
    (e1 : G.Adj a b) (e2 : G.Adj b s) (e3 : G.Adj s t) (n1 : a ≠ s) (n2 : b ≠ t) (n3 : a ≠ t)
    (hx : x ∈ J) (hy : y ∈ J) (hz : z ∈ J) (h1 : G.Adj a x) (h2 : G.Adj b (g 5))
    (h3 : G.Adj s y) (h4 : G.Adj t z) : False := by
  obtain ⟨i, hi, hi', rfl⟩ := near c h (l := 2) (by omega) hx
    (.cons h2.symm (.cons e1.symm (.cons h1 .nil))) rfl (by simp [ha, hb])
  obtain ⟨j, hj, hj', rfl⟩ := near c h (l := 2) (by omega) hy
    (.cons h2.symm (.cons e2 (.cons h3 .nil))) rfl (by simp [hs, hb])
  obtain ⟨k, hk, hk', rfl⟩ := near c h (l := 3) (by omega) hz
    (.cons h2.symm (.cons e2 (.cons e3 (.cons h4 .nil)))) rfl (by simp [hs, hb, ht])
  have f1 : ¬ i + 6 ≤ k := fun h5 => far c h (l := 4) h5 (by omega)
    (.cons h1.symm (.cons e1 (.cons e2 (.cons e3 (.cons h4 .nil))))) rfl
    (by simp [ha, hs, hb, ht])
  have f2 : ¬ k + 6 ≤ i := fun h5 => far c h (l := 4) h5 (by omega)
    (.cons h4.symm (.cons e3.symm (.cons e2.symm (.cons e1.symm (.cons h1 .nil))))) rfl
    (by simp [ha, hs, hb, ht])
  have L : ∀ {p q : V} (P : G.Walk p q) (_ : P.IsPath) (_ : ∀ x ∈ P.support, x ∉ J) {m n : ℕ}
      (_ : m ≤ 9) (_ : n ≤ 9) (_ : G.Adj p (g m)) (_ : G.Adj q (g n)) (_ : 1 ≤ P.length),
      Cyc G (P.length + ((m - n) + (n - m)) + 2) := fun P hP hPJ m n hm hn e e' hl =>
    lcyc c h P hP (by omega) (by omega)
      (fun x hx i _ _ h' => hPJ x hx (h' ▸ h.mem c (by omega))) e e' hl
  have N : ∀ {m n : ℕ}, Cyc G m → Cyc G n → ¬ (m < n ∧ n ≤ m + 2) := fun hm hn h' =>
    c.ng (close hm hn h'.1 h'.2)
  have l1 := L (.cons e1 .nil) (by simp [e1.ne]) (by simp [ha, hb]) (by omega) (by omega) h1 h2
    (by simp)
  have l2 := L (.cons e2 .nil) (by simp [e2.ne]) (by simp [hs, hb]) (by omega) (by omega) h2 h3
    (by simp)
  have l3 := L (.cons e3 .nil) (by simp [e3.ne]) (by simp [hs, ht]) (by omega) (by omega) h3 h4
    (by simp)
  have l4 := L (.cons e1 (.cons e2 .nil)) (by simp [e1.ne, e2.ne, n1]) (by simp [ha, hb, hs])
    (by omega) (by omega) h1 h3 (by simp)
  have l5 := L (.cons e2 (.cons e3 .nil)) (by simp [e2.ne, e3.ne, n2]) (by simp [ht, hb, hs])
    (by omega) (by omega) h2 h4 (by simp)
  have l6 := L (.cons e1 (.cons e2 (.cons e3 .nil))) (by simp [e1.ne, e2.ne, e3.ne, n1, n2, n3])
    (by simp [ha, ht, hb, hs]) (by omega) (by omega) h1 h4 (by simp)
  simp only [Walk.length_cons, Walk.length_nil] at l1 l2 l3 l4 l5 l6
  have a1 := N l1 l2; have a2 := N l2 l1; have a3 := N l1 l4
  have a4 := N l4 l1; have a5 := N l2 l4; have a6 := N l4 l2
  have h5 : (i = 4 ∧ j = 4) ∨ (i = 6 ∧ j = 6) ∨ (i + j = 10 ∧ (i = 2 ∨ i = 3 ∨ i = 7 ∨ i = 8)) := by
    have h6 : 2 ≤ i := by omega
    have h7 : 2 ≤ j := by omega
    clear f1 f2 l1 l2 l3 l4 l5 l6 hi hj; interval_cases i <;> interval_cases j <;> omega
  have b1 := N l1 l3; have b2 := N l3 l1; have b3 := N l1 l5
  have b4 := N l5 l1; have b5 := N l1 l6; have b6 := N l6 l1
  have b7 := N l3 l5; have b8 := N l5 l3; have b9 := N l3 l6; have h7 : 1 ≤ k := by omega
  clear a1 a2 a3 a4 a5 a6 l1 l2 l3 l4 l5 l6 hk
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h6, rfl | rfl | rfl | rfl⟩ := h5 <;> interval_cases k <;> omega

lemma chain {S : SimpleGraph V} {g : ℕ → V} {n : ℕ} (h : ∀ i < n, S.Adj (g i) (g (i + 1)))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) : ∃ p : S.Walk (g a) (g b), p.length = b - a := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨.nil, by simp⟩
  | succ b hab ih =>
    obtain ⟨p, hp⟩ := ih (by omega)
    exact ⟨p.concat (h b (by omega)), by rw [Walk.length_concat]; omega⟩

lemma longer {S : SimpleGraph V} (hS : S.IsAcyclic) {J : Finset V} {a b : V} (W : S.Walk a b)
    (hW : W.IsPath) (h : 2 ≤ (nb S J b).card) : ∃ (c : V) (W' : S.Walk a c), W'.IsPath ∧
      W'.length = W.length + 1 ∧ ∀ i ≤ W.length, W'.getVert i = W.getVert i := by
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.1 h
  obtain ⟨c, e, hc⟩ : ∃ c, S.Adj b c ∧ c ∉ W.support := by
    by_cases h1 : x ∈ W.support
    · refine ⟨y, (mem_nb.1 hy).2, fun h2 => hne ?_⟩
      rw [hS.eq_penultimate_of_adj_end hW (mem_nb.1 hx).2 h1,
        hS.eq_penultimate_of_adj_end hW (mem_nb.1 hy).2 h2]
    · exact ⟨x, (mem_nb.1 hx).2, h1⟩
  refine ⟨c, W.concat e, hW.concat hc e, by simp, fun i hi => ?_⟩
  rw [Walk.concat_eq_append, Walk.getVert_append]; split_ifs with h1
  · rfl
  · rw [show i = W.length by omega]; simp

lemma exists_line {Y : Finset V} (c : Ctx G J S)
    (hY : ∀ v ∈ J, v ∉ Y → (nb S J v).card = 2 ∧ 3 ≤ (nb G univ v).card) {x : V} (hx : x ∈ J)
    (hxY : x ∉ (grow S J)^[4] Y) : ∃ g, Line G S g ∧ g 5 = x := by
  have hfar : ∀ y, (∃ p : S.Walk x y, p.length ≤ 4) →
      (nb S J y).card = 2 ∧ 3 ≤ (nb G univ y).card := by
    rintro y ⟨p, hp⟩
    refine hY y ?_ fun h => hxY (grow_reach (fun a b e => (c.sub a b e).2.1) 4 Y p hp h)
    exact p.rec (motive := fun a b _ => a ∈ J → b ∈ J) (fun h => h)
      (fun e _ ih _ => ih (c.sub _ _ e).2.2) hx
  have hP : ∀ k ≤ 5, ∃ (a b : V) (W : S.Walk a b), W.IsPath ∧ W.length = 2 * k ∧
      W.getVert k = x := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨x, x, .nil, by simp, rfl, rfl⟩
    | succ k ih =>
      intro hk; obtain ⟨a, b, W, h1, h2, h3⟩ := ih (by omega)
      have hW : ∀ i < W.length, S.Adj (W.getVert i) (W.getVert (i + 1)) := fun i hi =>
        W.adj_getVert_succ hi
      have ha := chain hW (Nat.zero_le k) (by omega)
      have hb := chain hW (show k ≤ W.length by omega) le_rfl; rw [h3, W.getVert_zero] at ha
      rw [h3, W.getVert_length] at hb; obtain ⟨p, hp⟩ := ha; obtain ⟨q, hq⟩ := hb
      obtain ⟨b', W1, p1, l1, g1⟩ := longer c.acyc W h1 (hfar b ⟨q, by omega⟩).1.ge
      obtain ⟨a', W2, p2, l2, g2⟩ := longer c.acyc W1.reverse p1.reverse
        (hfar a ⟨p.reverse, by rw [Walk.length_reverse]; omega⟩).1.ge
      rw [Walk.length_reverse] at l2 g2; refine ⟨b', a', W2, p2, by omega, ?_⟩
      rw [g2 (k + 1) (by omega), Walk.getVert_reverse, l1,
        show W.length + 1 - (k + 1) = k by omega, g1 k (by omega), h3]
  obtain ⟨a, b, W, h1, h2, h3⟩ := hP 5 le_rfl
  have hW : ∀ i < W.length, S.Adj (W.getVert i) (W.getVert (i + 1)) := fun i hi =>
    W.adj_getVert_succ hi
  have hinj : ∀ i j, i ≤ 10 → j ≤ 10 → W.getVert i = W.getVert j → i = j := fun i j hi hj e =>
    h1.getVert_injOn (show i ≤ W.length by omega) (show j ≤ W.length by omega) e
  have hcl : ∀ i, 1 ≤ i → i ≤ 9 → (nb S J (W.getVert i)).card = 2 ∧
      3 ≤ (nb G univ (W.getVert i)).card := by
    intro i hi hi'; refine hfar _ ?_; rcases le_total 5 i with h | h
    · obtain ⟨p, hp⟩ := h3 ▸ chain hW h (by omega); exact ⟨p, by omega⟩
    · obtain ⟨p, hp⟩ := h3 ▸ chain hW h (by omega)
      exact ⟨p.reverse, by rw [Walk.length_reverse]; omega⟩
  refine ⟨W.getVert, ⟨hinj, fun i hi hi' v e => ?_, fun i hi => hW i (by omega),
    fun i hi hi' => (hcl i hi hi').2⟩, h3⟩
  have h4 : ({W.getVert (i - 1), W.getVert (i + 1)} : Finset V) ⊆ nb S J (W.getVert i) := by
    have e1 := hW (i - 1) (by omega); have e2 := hW i (by omega)
    rw [show i - 1 + 1 = i by omega] at e1; intro w hw; rcases mem_insert.1 hw with rfl | hw
    · exact mem_nb.2 ⟨(c.sub _ _ e1).2.1, e1.symm⟩
    · exact mem_singleton.1 hw ▸ mem_nb.2 ⟨(c.sub _ _ e2).2.2, e2⟩
  have h5 := eq_of_subset_of_card_le h4 (by
    rw [(hcl i hi hi').1, card_pair fun e => by have := hinj _ _ (by omega) (by omega) e; omega])
  have h6 : v ∈ nb S J (W.getVert i) := mem_nb.2 ⟨(c.sub _ _ e).2.2, e⟩; rw [← h5] at h6
  simpa using h6

lemma tree_part (c : Ctx G J S)
    (hne : ∃ v ∈ J, (nb G univ v).card ≤ 2) : ∃ U ⊆ J,
      U.card ≤ 27 * (univ.filter fun v => (nb G univ v).card ≤ 2).card ∧
      ∀ x ∈ J, x ∉ U → ∃ g, Line G S g ∧ g 5 = x := by
  set B := univ.filter fun v => (nb G univ v).card ≤ 2 with hB
  have h2 : ∀ v ∈ J, v ∉ B → 2 ≤ (nb S J v).card := by
    intro v hv hvB; by_contra hcon
    have hsub : res S ({v} : Set V)ᶜ ≤ res G (J.erase v : Set V) := by
      intro x y e; obtain ⟨h1, h2, h3⟩ := c.sub x y e.1
      exact ⟨h1, mem_erase.2 ⟨e.2.1, h2⟩, mem_erase.2 ⟨e.2.2, h3⟩⟩
    have hex : ∀ x ∈ J.erase v, ∃ z, S.Adj v z ∧
        (res G (J.erase v : Set V)).Reachable x z := by
      intro x hx
      obtain ⟨z, h1, -, h3⟩ := escape (H := S) (A := {v}) (Z := S.Adj v)
        (fun a ha w _ e => Set.mem_singleton_iff.1 ha ▸ e) (by simpa using (mem_erase.1 hx).1)
        rfl (c.conn x (mem_erase.1 hx).2 v hv)
      exact ⟨z, h1, h3.mono hsub⟩
    obtain ⟨b, hb, hb'⟩ := hne
    have := c.mini (J.erase v) (fun w hw => by
        by_cases h : w = v
        · subst h; by_contra h3; exact hvB (mem_filter.2 ⟨mem_univ _, by omega⟩)
        · exact c.low w fun h' => hw (mem_erase.2 ⟨h, h'⟩))
      ⟨b, mem_erase.2 ⟨fun h => hvB (h ▸ mem_filter.2 ⟨mem_univ _, hb'⟩), hb⟩⟩ (fun x hx y hy => by
        obtain ⟨z, h1, h3⟩ := hex x hx; obtain ⟨z', h1', h3'⟩ := hex y hy
        have h4 := card_le_one.1 (show (nb S J v).card ≤ 1 by omega) z
          (mem_nb.2 ⟨(c.sub _ _ h1).2.2, h1⟩) z' (mem_nb.2 ⟨(c.sub _ _ h1').2.2, h1'⟩)
        exact h3.trans (h4 ▸ h3'.symm))
    have h3 := card_erase_lt_of_mem hv; omega
  let Y := J.filter fun v => v ∈ B ∨ 3 ≤ (nb S J v).card; have hYJ : Y ⊆ J := filter_subset _ _
  have hYn : ∀ v ∈ J, v ∉ Y → (nb S J v).card = 2 ∧ 3 ≤ (nb G univ v).card := by
    intro v hv hvY
    have h3 : v ∉ B ∧ ¬ 3 ≤ (nb S J v).card := by
      simpa [Y, hv] using hvY
    have h4 := h2 v hv h3.1
    have h5 : ¬ (nb G univ v).card ≤ 2 := fun h => h3.1 (mem_filter.2 ⟨mem_univ _, h⟩); omega
  have hY : Y.card ≤ 3 * B.card := by
    have h3 : ∑ v ∈ J, (2 + if v ∈ Y then 1 else 0) ≤
        ∑ v ∈ J, ((nb S J v).card + if v ∈ B then 3 else 0) := by
      refine sum_le_sum fun v hv => ?_; by_cases h4 : v ∈ B
      · rw [if_pos h4]; split_ifs <;> omega
      · have h5 := h2 v hv h4; rw [if_neg h4]; split_ifs with h6
        · have := ((mem_filter.1 h6).2).resolve_left h4; omega
        · omega
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, sum_ite_mem, sum_ite_mem,
      sum_const, sum_const, smul_eq_mul, smul_eq_mul, inter_eq_right.2 hYJ] at h3
    have h4 := acyc_sum c.acyc J; have h5 := card_le_card (inter_subset_right (s₁ := J) (s₂ := B))
    omega
  have hD : ∑ v ∈ J \ Y, (nb S Y v).card ≤ 2 * Y.card := by
    rw [nb_swap]
    exact (sum_le_sum fun v _ => card_le_card (filter_subset_filter _ sdiff_subset)).trans
      (acyc_part c.acyc hYJ fun v hv h => (hYn v hv h).1.ge)
  have hit : ∀ n, Y ⊆ (grow S J)^[n] Y ∧ (grow S J)^[n] Y ⊆ J ∧
      ((grow S J)^[n] Y).card ≤ Y.card + n * (2 * Y.card) ∧
      ∑ v ∈ J \ (grow S J)^[n] Y, (nb S ((grow S J)^[n] Y) v).card ≤ 2 * Y.card := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, hYJ, by simp, hD⟩
    | succ n ih =>
      obtain ⟨h3, h4, h5, h6⟩ := ih; rw [Function.iterate_succ_apply']
      obtain ⟨h7, h8⟩ := grow_line h4 fun v hv h => (hYn v hv fun h' => h (h3 h')).1.le
      exact ⟨h3.trans subset_union_left, union_subset h4 (filter_subset _ _),
        by rw [add_mul]; omega, h8.trans h6⟩
  obtain ⟨-, h3, h4, -⟩ := hit 4; exact ⟨_, h3, by omega, fun x hx hxU => exists_line c hYn hx hxU⟩

lemma forest_part (bv : BV.{u}) {U : Finset V}
    (c : Ctx G J S) (hF : (res G (J : Set V)ᶜ).IsAcyclic) (hUJ : U ⊆ J) {D : ℕ}
    (hdeg : ∀ v, (nb G univ v).card ≤ D)
    (hU : ∀ x ∈ J, x ∉ U → ∃ g, Line G S g ∧ g 5 = x) :
    Fintype.card V ≤ U.card + 18 * (D * U.card) := by
  set H := res G (J : Set V)ᶜ with hH
  have H1 : ∀ x ∈ J, x ∉ U → ∀ t ∉ J, G.Adj t x → ∀ u ∈ J, G.Adj t u → u = x := by
    intro x hx hxU t ht e u hu e'; obtain ⟨g, h, rfl⟩ := hU x hx hxU; exact heavy bv c h ht e hu e'
  have H2 : ∀ x ∈ J, x ∉ U → ∃ t ∉ J, G.Adj x t := by
    intro x hx hxU; obtain ⟨g, h, rfl⟩ := hU x hx hxU; by_contra hcon
    push Not at hcon
    have h1 : nb G univ (g 5) ⊆ {g 4, g 6} := by
      intro u hu; have e := (mem_nb.1 hu).2
      obtain ⟨i, h1, h2, rfl⟩ := near c h (l := 0) (by omega)
        (by_contra fun h' => hcon u h' e) (.cons e .nil) rfl (by simp)
      obtain rfl | rfl | rfl : i = 4 ∨ i = 5 ∨ i = 6 := by omega
      · simp
      · exact absurd rfl e.ne
      · simp
    have := (h.free 5 (by omega) (by omega)).trans ((card_le_card h1).trans card_le_two); omega
  set F := univ \ J with hFdef; have hFJ : ∀ v, v ∈ F ↔ v ∉ J := fun v => by simp [hFdef]
  let N := F.filter fun t => nb G J t = ∅ ∨ (nb G U t).Nonempty
  have hNF : N ⊆ F := filter_subset _ _
  have hpt : ∀ t ∈ F, (nb G J t).card + (if t ∈ N then 1 else 0) ≤ 1 + (nb G U t).card := by
    intro t ht; rcases (nb G J t).eq_empty_or_nonempty with h1 | h1
    · rw [h1, card_empty]; split_ifs <;> omega
    · by_cases h2 : (nb G U t).Nonempty
      · obtain ⟨w, hw⟩ := h2; obtain ⟨hwU, e⟩ := mem_nb.1 hw
        have h3 : nb G J t ⊆ nb G U t := by
          intro x hx; obtain ⟨hxJ, e'⟩ := mem_nb.1 hx; by_contra h4
          have h5 : x ∉ U := fun h => h4 (mem_nb.2 ⟨h, e'⟩)
          exact h5 (H1 x hxJ h5 t ((hFJ t).1 ht) e' w (hUJ hwU) e ▸ hwU)
        have := card_le_card h3; split_ifs <;> omega
      · have h3 : t ∉ N := fun h => (mem_filter.1 h).2.elim h1.ne_empty h2
        have h4 : (nb G J t).card ≤ 1 := card_le_one.2 fun x hx y hy => by
          obtain ⟨hyJ, e'⟩ := mem_nb.1 hy
          exact H1 y hyJ (fun h => h2 ⟨y, mem_nb.2 ⟨h, e'⟩⟩) t ((hFJ t).1 ht) e' x
            (mem_nb.1 hx).1 (mem_nb.1 hx).2
        rw [if_neg h3]; omega
  have hsplit : ∀ t ∈ F, 3 ≤ (nb G J t).card + (nb H F t).card := by
    intro t ht
    refine (c.low t ((hFJ t).1 ht)).trans ((card_le_card fun w hw => ?_).trans (card_union_le _ _))
    have e := (mem_nb.1 hw).2; by_cases h1 : w ∈ J
    · exact mem_union_left _ (mem_nb.2 ⟨h1, e⟩)
    · exact mem_union_right _ (mem_nb.2 ⟨(hFJ w).2 h1, e, by simpa using (hFJ t).1 ht,
        by simpa using h1⟩)
  have hN : N.card ≤ D * U.card := by
    have h1 := sum_le_sum hpt; have h2 := sum_le_sum hsplit
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, sum_ite_mem, sum_const,
      smul_eq_mul, inter_eq_right.2 hNF, nb_swap G F U] at h1
    rw [sum_add_distrib, sum_const, smul_eq_mul] at h2; have h3 := acyc_sum hF F
    have h4 : ∑ w ∈ U, (nb G F w).card ≤ ∑ w ∈ U, D := sum_le_sum fun w _ =>
      (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hdeg w)
    rw [sum_const, smul_eq_mul, mul_comm] at h4; omega
  have hgood : ∀ t ∈ F, t ∉ N → 2 ≤ (nb H F t).card ∧ ∃ x ∈ J, x ∉ U ∧ G.Adj t x := by
    intro t ht htN
    have h1 : ¬ (nb G J t = ∅ ∨ (nb G U t).Nonempty) := fun h => htN (mem_filter.2 ⟨ht, h⟩)
    rw [not_or, not_nonempty_iff_eq_empty, ← ne_eq, ← nonempty_iff_ne_empty] at h1
    have h2 := hpt t ht; have h3 := hsplit t ht; rw [h1.2, if_neg htN, card_empty] at h2
    obtain ⟨x, hx⟩ := h1.1; refine ⟨by omega, x, (mem_nb.1 hx).1, fun h => ?_, (mem_nb.1 hx).2⟩
    exact notMem_empty x (h1.2 ▸ mem_nb.2 ⟨h, (mem_nb.1 hx).2⟩)
  have hN1 : N ⊆ grow H F N := subset_union_left
  have hN2 : grow H F N ⊆ F := union_subset hNF (filter_subset _ _)
  have h3 := grow_three hF hNF fun v hv h => (hgood v hv h).1
  have h4 := grow_three hF hN2 fun v hv h => (hgood v hv fun h' => h (hN1 h')).1
  have hstep : ∀ A : Finset V, ∀ v ∈ F, v ∉ grow H F A → ∀ w, H.Adj v w → w ∉ A :=
    fun A v hv h w e hw => h (mem_union_right _ (mem_filter.2 ⟨hv, w, hw, e.symm⟩))
  have hall : F ⊆ grow H F (grow H F N) := by
    intro b hb; by_contra hb2; have hb1 : b ∉ grow H F N := fun h => hb2 (mem_union_left _ h)
    obtain ⟨hb3, x, hx, hxU, ex⟩ := hgood b hb fun h => hb1 (hN1 h)
    obtain ⟨a, ha, s, hs, has⟩ := one_lt_card.1 hb3; obtain ⟨haF, ea⟩ := mem_nb.1 ha
    obtain ⟨hsF, es⟩ := mem_nb.1 hs; have ha1 := hstep _ b hb hb2 a ea
    have hs1 := hstep _ b hb hb2 s es
    obtain ⟨-, xa, hxa, -, exa⟩ := hgood a haF fun h => ha1 (hN1 h)
    obtain ⟨hs3, xs, hxs, -, exs⟩ := hgood s hsF fun h => hs1 (hN1 h)
    obtain ⟨t, ht, htb⟩ := exists_mem_ne hs3 b; obtain ⟨htF, et⟩ := mem_nb.1 ht
    obtain ⟨-, xt, hxt, -, ext⟩ := hgood t htF (hstep _ s hsF hs1 t et)
    have hat : a ≠ t := by
      rintro rfl
      obtain ⟨v, p, hp, -⟩ := loop (G := H) (.cons ea.symm .nil) (.nil : H.Walk s s)
        (by simp [ea.ne']) (by simp) (by simp [has, es.ne]) et.symm es (by simp)
      exact hF p hp
    obtain ⟨g, h, rfl⟩ := hU x hx hxU
    exact four c h ((hFJ a).1 haF) ((hFJ b).1 hb) ((hFJ s).1 hsF) ((hFJ t).1 htF) ea.symm.1 es.1
      et.1 has htb.symm hat hxa hxs hxt exa ex exs ext
  have h5 := card_le_card hall
  have h6 : (J \ U).card ≤ F.card := by
    refine card_le_card_of_forall_subsingleton G.Adj (fun x hx => ?_) fun t ht x hx y hy => ?_
    · obtain ⟨t, h1, h2⟩ := H2 x (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2; exact ⟨t, (hFJ t).2 h1, h2⟩
    · exact H1 y (mem_sdiff.1 hy.1).1 (mem_sdiff.1 hy.1).2 t ((hFJ t).1 ht) hy.2.symm x
        (mem_sdiff.1 hx.1).1 hx.2.symm
  have h7 := card_sdiff_add_card_eq_card hUJ
  have h8 : F.card + J.card = Fintype.card V := card_sdiff_add_card_eq_card (subset_univ J); omega

lemma connected_bound (bv : BV.{u}) (ng : ¬ HasCloseCycles G)
    (hG : G.Connected) {D : ℕ} (hD : 3 ≤ D) (hdeg : ∀ v, (nb G univ v).card ≤ D) :
    Fintype.card V ≤ 495 * D * (univ.filter fun v => (nb G univ v).card ≤ 2).card := by
  have hne : ∃ b, (nb G univ b).card ≤ 2 := by
    by_contra hcon; push Not at hcon; obtain ⟨v⟩ := hG.nonempty
    exact ng (bv_on bv univ ∅ ((show 3 ≤ _ from hcon v).trans (card_le_card (filter_subset _ _)))
      (by simp) fun v _ _ => hcon v)
  let P : Finset V → Prop := fun J => (∀ v ∉ J, 3 ≤ (nb G univ v).card) ∧ J.Nonempty ∧
    ∀ u ∈ J, ∀ v ∈ J, (res G (J : Set V)).Reachable u v
  have hP : P univ := ⟨fun v hv => absurd (mem_univ v) hv, univ_nonempty_iff.2 hG.nonempty,
    fun u _ v _ => (hG.preconnected u v).mono fun x y e => ⟨e, by simp, by simp⟩⟩
  obtain ⟨J, hJ, hmin⟩ := exists_min_image (univ.filter P) card ⟨univ, mem_filter.2 ⟨mem_univ _, hP⟩⟩
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hJ
  obtain ⟨S, h4, h5, h6⟩ := (res G (J : Set V)).exists_isAcyclic_reachable_eq_le
  have c : Ctx G J S := ⟨ng, h1, fun u v e => h4 e, fun u hu v hv => h6 ▸ h3 u hu v hv, h5,
    fun J' g1 g2 g3 => hmin J' (mem_filter.2 ⟨mem_univ _, g1, g2, g3⟩)⟩
  obtain ⟨b, hb⟩ := hne
  obtain ⟨U, h7, h8, h9⟩ := tree_part c ⟨b, by_contra fun h => by have := h1 b h; omega, hb⟩
  have h10 := forest_part bv c (forest bv ng h1 h2 h3) h7 hdeg h9
  set B := (univ.filter fun v => (nb G univ v).card ≤ 2).card; have h11 := Nat.mul_le_mul_left D h8
  have h12 := Nat.mul_le_mul_right B hD; nlinarith

lemma bound (bv : BV.{u}) (ng : ¬ HasCloseCycles G)
    {D : ℕ} (hD : 3 ≤ D) (hdeg : ∀ v, (nb G univ v).card ≤ D) :
    Fintype.card V ≤ 495 * D * (univ.filter fun v => (nb G univ v).card ≤ 2).card := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := G.connectedComponentMk) (t := univ) (by simp),
    card_eq_sum_card_fiberwise (f := G.connectedComponentMk) (t := univ) (by simp), mul_sum]
  refine sum_le_sum fun C _ => ?_; let f := (Embedding.induce (G := G) C.supp).toHom
  have hf : Function.Injective f := Subtype.val_injective
  have hnb : ∀ v : C.supp, (nb (G.induce C.supp) univ v).card = (nb G univ (v : V)).card := by
    intro v
    refine card_bij (fun w _ => (w : V)) (fun w hw => ?_) (fun a _ b _ h => Subtype.ext h)
      fun w hw => ?_
    · exact mem_nb.2 ⟨mem_univ _, (mem_nb.1 hw).2⟩
    · have e := (mem_nb.1 hw).2
      exact ⟨⟨w, C.mem_supp_of_adj_mem_supp v.2 e⟩, mem_nb.2 ⟨mem_univ _, e⟩, rfl⟩
  have h1 := connected_bound bv (G := G.induce C.supp) (fun ⟨u, v, p, q, hp, hq, hl⟩ =>
    ng ⟨f u, f v, p.map f, q.map f, hp.map hf, hq.map hf, by simpa using hl⟩)
    C.connected_toSimpleGraph hD (fun v => hnb v ▸ hdeg v)
  have h2 : ∀ P : V → Prop, (univ.filter fun v : C.supp => P v).card =
      ((univ.filter P).filter fun v => G.connectedComponentMk v = C).card := by
    intro P
    refine card_bij (fun w _ => (w : V)) (fun w hw => ?_) (fun a _ b _ h => Subtype.ext h)
      fun w hw => ?_
    · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2⟩, w.2⟩
    · obtain ⟨h3, h4⟩ := mem_filter.1 hw
      exact ⟨⟨w, h4⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 h3).2⟩, rfl⟩
  have h3 := h2 fun _ => True; have h4 := h2 fun v => (nb G univ v).card ≤ 2
  simp only [filter_true, card_univ] at h3; simp only [hnb] at h1
  refine (le_of_eq ?_).trans (h1.trans (Nat.mul_le_mul_left _ (le_of_eq ?_)))
  · convert h3.symm
  · convert h4

end

theorem exists_close_cycles_of_bounded_degree
    (bondy_vince : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      3 ≤ Fintype.card W →
      (Finset.univ.filter fun w => H.degree w < 3).card ≤ 2 → HasCloseCycles H)
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D k : ℕ) (hD : 3 ≤ D) (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ D)
    (hlow : (Finset.univ.filter fun v => G.degree v < 3).card ≤ k)
    (hcard : 500 * D * k ≤ Fintype.card V) : HasCloseCycles G := by
  by_contra ng
  have h1 : ∀ v, (nb G Finset.univ v).card = G.degree v := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact congrArg _ (Finset.ext fun w => by simp [mem_nb])
  have h2 := bound (fun W _ H _ => bondy_vince W H) ng hD fun v => (h1 v).trans_le (hdeg v)
  have h3 : (Finset.univ.filter fun v => (nb G Finset.univ v).card ≤ 2).card ≤ k := by
    refine le_trans (Finset.card_le_card fun v hv => ?_) hlow; have h4 := (Finset.mem_filter.1 hv).2
    rw [h1] at h4; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
  have h4 := Nat.mul_le_mul_left (495 * D) h3; have h5 := Nat.mul_le_mul hD hk; nlinarith

end Erdos751.BoundedDegreeLinear
