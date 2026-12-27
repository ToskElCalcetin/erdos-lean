import Mathlib
open Finset
namespace Erdos88.InducedSizes
universe u
variable {V : Type u}

noncomputable def edgesIn (G : SimpleGraph V) (S : Finset V) : ℕ :=
  (G.induce (S : Set V)).edgeSet.ncard

def Omits (G : SimpleGraph V) (y : ℕ) : Prop := ∀ S : Finset V, edgesIn G S ≠ y

def VertexBound (k y C : ℕ) : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), Omits G y →
    Fintype.card V ≤ G.indepNum + k * G.cliqueNum + C

section Proof
open scoped Classical

noncomputable def nb (G : SimpleGraph V) (v : V) (S : Finset V) : ℕ :=
  (S.filter (fun w => G.Adj v w)).card

theorem edgesIn_eq [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    edgesIn G S = (G.edgeFinset ∩ S.sym2).card := by
  have h := SimpleGraph.map_edgeFinset_induce (G := G) (s := (S : Set V))
  rw [Finset.toFinset_coe] at h
  rw [← h, Finset.card_map, edgesIn, Set.ncard_eq_toFinset_card']
  congr 1
  ext e
  simp

theorem edgesIn_insert [Fintype V] (G : SimpleGraph V) {v : V} {S : Finset V} (hv : v ∉ S) :
    edgesIn G (insert v S) = edgesIn G S + nb G v S := by
  rw [edgesIn_eq, edgesIn_eq, Finset.sym2_insert, Finset.inter_union_distrib_left,
    Finset.card_union_of_disjoint, add_comm, nb]
  · congr 1
    symm
    refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
    · intro w hw
      simp only [mem_filter] at hw
      simp only [mem_inter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_image]
      exact ⟨hw.2, w, mem_insert_of_mem hw.1, rfl⟩
    · exact fun a _ b _ h => Sym2.congr_right.mp h
    · intro e he
      simp only [mem_inter, SimpleGraph.mem_edgeFinset, mem_image] at he
      obtain ⟨h1, w, hw, rfl⟩ := he
      have hadj : G.Adj v w := h1
      exact ⟨w, mem_filter.mpr ⟨(mem_insert.mp hw).resolve_left hadj.ne', hadj⟩, rfl⟩
  · rw [Finset.disjoint_left]
    intro e he he'
    simp only [mem_inter, mem_image] at he he'
    obtain ⟨_, w, _, rfl⟩ := he
    exact hv (by simpa using (Finset.mk_mem_sym2_iff.mp he'.2).1)

theorem edgesIn_indep [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (h : ∀ x ∈ S, ∀ z ∈ S, ¬ G.Adj x z) : edgesIn G S = 0 := by
  rw [edgesIn_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e
  induction e with | _ a b =>
  intro he
  rw [mem_inter, Finset.mk_mem_sym2_iff, SimpleGraph.mem_edgeFinset] at he
  exact h a he.2.1 b he.2.2 he.1

theorem edgesIn_add [Fintype V] {G H : SimpleGraph V}
    (hH : ∀ a b, H.Adj a b ↔ a ≠ b ∧ ¬ G.Adj a b) (S : Finset V) :
    edgesIn G S + edgesIn H S = S.card.choose 2 := by
  induction S using Finset.induction_on with
  | empty => simp [edgesIn_eq]
  | insert v S hv ih =>
    rw [edgesIn_insert G hv, edgesIn_insert H hv, card_insert_of_notMem hv,
      Nat.choose_succ_succ' S.card 1, Nat.choose_one_right]
    have h : nb G v S + nb H v S = S.card := by
      rw [nb, nb, ← Finset.card_filter_add_card_filter_not (s := S) (fun w => G.Adj v w)]
      congr 2
      refine Finset.filter_congr fun w hw => ?_
      rw [hH]
      exact ⟨fun h => h.2, fun h => ⟨fun e => hv (e ▸ hw), h⟩⟩
    simp only [Nat.reduceAdd]
    omega

theorem edgesIn_compl [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    edgesIn G S + edgesIn Gᶜ S = S.card.choose 2 :=
  edgesIn_add (fun a b => G.compl_adj a b) S

theorem edgesIn_union [Fintype V] (G : SimpleGraph V) {X Z : Finset V} (hd : Disjoint X Z)
    (h : ∀ x ∈ X, ∀ z ∈ Z, ¬ G.Adj x z) :
    edgesIn G (X ∪ Z) = edgesIn G X + edgesIn G Z := by
  induction Z using Finset.induction_on with
  | empty => simp [edgesIn_eq]
  | insert v Z hv ih =>
    rw [Finset.disjoint_insert_right] at hd
    have h1 : v ∉ X ∪ Z := fun h => (mem_union.mp h).elim hd.1 hv
    have h2 : nb G v (X ∪ Z) = nb G v Z := by
      rw [nb, nb, filter_union, filter_eq_empty_iff.mpr, empty_union]
      exact fun x hx hvx => h x hx v (mem_insert_self _ _) hvx.symm
    rw [union_insert, edgesIn_insert G h1, edgesIn_insert G hv, h2,
      ih hd.2 fun x hx z hz => h x hx z (mem_insert_of_mem hz), add_assoc]

def IsFull (G : SimpleGraph V) (A : Finset V) : Prop := ∀ x ∈ A, ∀ z ∈ A, x ≠ z → G.Adj x z

theorem IsFull.subset {G : SimpleGraph V} {A B : Finset V} (h : IsFull G A) (hB : B ⊆ A) :
    IsFull G B := fun x hx z hz => h x (hB hx) z (hB hz)

theorem IsFull.indep {G : SimpleGraph V} {S : Finset V} (h : IsFull Gᶜ S) :
    ∀ x ∈ S, ∀ z ∈ S, ¬ G.Adj x z := fun x hx z hz e => (h x hx z hz e.ne).2 e

theorem IsFull.join {G : SimpleGraph V} {A B : Finset V} (hA : IsFull G A) (hB : IsFull G B)
    (h : ∀ x ∈ A, ∀ z ∈ B, G.Adj x z) : IsFull G (A ∪ B) := by
  intro x hx z hz hxz
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hz with hz | hz
  exacts [hA x hx z hz hxz, h x hx z hz, (h z hz x hx).symm, hB x hx z hz hxz]

theorem IsFull.add_vertex {G : SimpleGraph V} {v : V} {Q : Finset V} (hQ : IsFull G Q)
    (h : ∀ x ∈ Q, G.Adj v x) : IsFull G (insert v Q) ∧ (insert v Q).card = Q.card + 1 :=
  ⟨insert_eq v Q ▸ IsFull.join (fun _ hx _ hz e => absurd ((mem_singleton.mp hx).trans
    (mem_singleton.mp hz).symm) e) hQ fun _ hx z hz => mem_singleton.mp hx ▸ h z hz,
    card_insert_of_notMem fun e => (h v e).ne rfl⟩

theorem edgesIn_clique [Fintype V] {G : SimpleGraph V} {S : Finset V} (h : IsFull G S) :
    edgesIn G S = S.card.choose 2 := by
  rw [← edgesIn_compl G S, edgesIn_indep (G := Gᶜ), add_zero]
  exact fun x hx z hz hxz => hxz.2 (h x hx z hz hxz.1)

theorem sum_nb [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    ∑ v ∈ S, nb G v S = 2 * edgesIn G S := by
  induction S using Finset.induction_on with
  | empty => simp [edgesIn_eq]
  | insert v S hv ih =>
    have h1 : nb G v (insert v S) = nb G v S := by
      rw [nb, nb, filter_insert, ite_eq_right (G.loopless.irrefl v)]
    have h2 : ∀ x ∈ S, nb G x (insert v S) = nb G x S + if G.Adj v x then 1 else 0 := by
      intro x _
      rw [nb, nb, filter_insert, G.adj_comm x v]
      split_ifs
      exacts [card_insert_of_notMem fun h => hv (mem_filter.mp h).1, rfl]
    rw [sum_insert hv, h1, sum_congr rfl h2, sum_add_distrib, ih, ← card_filter,
      edgesIn_insert G hv, nb]
    ring

theorem edgesIn_erase [Fintype V] (G : SimpleGraph V) {v : V} {S : Finset V} (hv : v ∈ S) :
    edgesIn G S = edgesIn G (S.erase v) + nb G v S := by
  have h := edgesIn_insert G (notMem_erase v S)
  rw [insert_erase hv] at h
  rw [h, nb, nb, filter_erase, erase_eq_of_notMem fun h => G.loopless.irrefl v (mem_filter.mp h).2]

theorem clean {ι : Type*} (bad : ι → V → Prop) [∀ x, DecidablePred (bad x)] (X : Finset ι)
    (A : Finset V) (d : ℕ) (h : ∀ x ∈ X, (A.filter (bad x)).card ≤ d) :
    ∃ Z ⊆ A, (∀ x ∈ X, ∀ z ∈ Z, ¬ bad x z) ∧ A.card ≤ Z.card + X.card * d := by
  refine ⟨A.filter fun v => ∀ x ∈ X, ¬ bad x v, filter_subset _ _,
    fun x hx z hz => (mem_filter.mp hz).2 x hx, ?_⟩
  have h1 : A ⊆ (A.filter fun v => ∀ x ∈ X, ¬ bad x v) ∪ X.biUnion fun x => A.filter (bad x) := by
    intro v hv
    by_cases h : ∀ x ∈ X, ¬ bad x v
    · exact mem_union_left _ (mem_filter.mpr ⟨hv, h⟩)
    · push Not at h; obtain ⟨x, hx, hb⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hv, hb⟩⟩)
  exact (card_le_card h1).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le_card_mul _ _ _ h) _))

theorem ramsey (G : SimpleGraph V) (n : ℕ) : ∀ s t : ℕ, s + t = n → ∀ X : Finset V,
    2 ^ n ≤ X.card → (∃ Q ⊆ X, Q.card = s ∧ IsFull G Q) ∨ ∃ Q ⊆ X, Q.card = t ∧ IsFull Gᶜ Q := by
  induction n with
  | zero => exact fun s t h X _ => Or.inl ⟨∅, empty_subset _, by simp; omega, by simp [IsFull]⟩
  | succ n ih =>
    intro s t h X hX
    rcases s with _ | s
    · exact Or.inl ⟨∅, empty_subset _, rfl, by simp [IsFull]⟩
    rcases t with _ | t
    · exact Or.inr ⟨∅, empty_subset _, rfl, by simp [IsFull]⟩
    have hpos : 0 < 2 ^ n := by positivity
    rw [pow_succ] at hX
    obtain ⟨v, hv⟩ : X.Nonempty := card_pos.mp (by omega)
    have h1 := card_erase_add_one hv
    have h2 := card_filter_add_card_filter_not (s := X.erase v) fun w => G.Adj v w
    have hsub : ∀ (p : V → Prop) [DecidablePred p], (X.erase v).filter p ⊆ X :=
      fun p _ => (filter_subset _ _).trans (erase_subset _ _)
    by_cases h3 : 2 ^ n ≤ ((X.erase v).filter fun w => G.Adj v w).card
    · rcases ih s (t + 1) (by omega) _ h3 with ⟨Q, hQ, hc, hq⟩ | ⟨Q, hQ, hc, hq⟩
      · obtain ⟨h4, h5⟩ := hq.add_vertex (v := v) fun x hx => (mem_filter.mp (hQ hx)).2
        exact Or.inl ⟨insert v Q, insert_subset hv (hQ.trans (hsub _)), by omega, h4⟩
      · exact Or.inr ⟨Q, hQ.trans (hsub _), hc, hq⟩
    · rcases ih (s + 1) t (by omega) ((X.erase v).filter fun w => ¬ G.Adj v w) (by omega) with
        ⟨Q, hQ, hc, hq⟩ | ⟨Q, hQ, hc, hq⟩
      · exact Or.inl ⟨Q, hQ.trans (hsub _), hc, hq⟩
      · obtain ⟨h4, h5⟩ := hq.add_vertex (v := v) fun x hx =>
          ⟨(ne_of_mem_erase (mem_filter.mp (hQ hx)).1).symm, (mem_filter.mp (hQ hx)).2⟩
        exact Or.inr ⟨insert v Q, insert_subset hv (hQ.trans (hsub _)), by omega, h4⟩

theorem choose_two_succ (a : ℕ) : (a + 1).choose 2 = a.choose 2 + a := by
  rw [Nat.choose_succ_succ' a 1, Nat.choose_one_right, add_comm]

theorem le_choose_two (a : ℕ) : a ≤ a.choose 2 + 1 := by
  induction a with
  | zero => omega
  | succ a ih => rw [choose_two_succ]; rcases a with _ | a <;> omega

theorem number_one (y : ℕ) : ∃ a r, y = a.choose 2 + r ∧ r ≤ a := by
  induction y with
  | zero => exact ⟨0, 0, rfl, le_rfl⟩
  | succ y ih =>
    obtain ⟨a, r, h, hr⟩ := ih
    rcases hr.lt_or_eq with hr | rfl
    · exact ⟨a, r + 1, by omega, hr⟩
    · exact ⟨r + 1, 1, by rw [choose_two_succ]; omega, by omega⟩

theorem number_two (y : ℕ) (hy : 1 ≤ y) : ∃ b j, y + j = b.choose 2 ∧ j + 2 ≤ b ∧ j < y := by
  induction y, hy using Nat.le_induction with
  | base => exact ⟨2, 0, rfl, le_rfl, by omega⟩
  | succ y hy ih =>
    obtain ⟨b, j, h, hj, hjy⟩ := ih
    rcases j with _ | j
    · have := le_choose_two b
      exact ⟨b + 1, b - 1, by rw [choose_two_succ]; omega, by omega, by omega⟩
    · exact ⟨b, j, by omega, by omega, by omega⟩

theorem number_three (y : ℕ) : ∃ b j c : ℕ, y + j = b.choose 2 + c.choose 2 ∧ 2 * j ≤ b := by
  obtain ⟨a, r, h, hr⟩ := number_one y
  by_cases h1 : a ≤ 2 * r + 1
  · exact ⟨a + 1, a - r, 0, by rw [choose_two_succ]; simp; omega, by omega⟩
  · rcases Nat.eq_zero_or_pos r with rfl | h2
    · exact ⟨a, 0, 0, by simp; omega, by omega⟩
    · obtain ⟨c, j, h3, h4, h5⟩ := number_two r h2
      exact ⟨a, j, c, by omega, by omega⟩

theorem subset_sums {ι : Type*} (d : ι → ℕ) (A : Finset ι) :
    (∀ a ∈ A, d a ≤ 1 + ∑ x ∈ A.filter (fun x => d x < d a), d x) →
    ∀ y ≤ ∑ a ∈ A, d a, ∃ T ⊆ A, ∑ a ∈ T, d a = y := by
  induction A using Finset.induction_on_max_value d with
  | empty => intro _ y hy; exact ⟨∅, le_rfl, by simp at hy ⊢; omega⟩
  | insert a A ha hmax ih =>
    intro h y hy
    have h1 : ∀ x ∈ insert a A,
        (insert a A).filter (fun z => d z < d x) = A.filter (fun z => d z < d x) := by
      intro x hx
      rw [filter_insert, ite_eq_right]
      rcases mem_insert.mp hx with rfl | hx
      exacts [lt_irrefl _, (hmax x hx).not_gt]
    have h2 := ih fun x hx => h1 x (mem_insert_of_mem hx) ▸ h x (mem_insert_of_mem hx)
    rw [sum_insert ha] at hy
    by_cases h3 : y ≤ ∑ x ∈ A, d x
    · obtain ⟨T, hT, hs⟩ := h2 y h3
      exact ⟨T, hT.trans (subset_insert _ _), hs⟩
    · have h4 := h a (mem_insert_self _ _)
      rw [h1 a (mem_insert_self _ _)] at h4
      have h5 : ∑ x ∈ A.filter (fun x => d x < d a), d x ≤ ∑ x ∈ A, d x :=
        sum_le_sum_of_subset (filter_subset _ _)
      obtain ⟨T, hT, hs⟩ := h2 (y - d a) (by omega)
      exact ⟨insert a T, insert_subset_insert _ hT, by
        rw [sum_insert fun h => ha (hT h), hs]; omega⟩

theorem indep_outside [Fintype V] {G : SimpleGraph V} {I A : Finset V} (hd : Disjoint I A)
    (hI : ∀ x ∈ I, ∀ z ∈ I, ¬ G.Adj x z) (hA : ∀ x ∈ A, ∀ z ∈ A, ¬ G.Adj x z)
    (h : ∀ a ∈ A, ∃ b ∈ I, G.Adj a b) {y : ℕ} (hy : y ≤ A.card) : ∃ S, edgesIn G S = y := by
  obtain ⟨B, hBI, hB, hmin⟩ := exists_minimal_le_of_wellFoundedLT
    (fun B : Finset V => ∀ a ∈ A, ∃ b ∈ B, G.Adj a b) I h
  have hpos : ∀ a ∈ A, 1 ≤ nb G a B := fun a ha =>
    (hB a ha).elim fun b h => card_pos.mpr ⟨b, mem_filter.mpr h⟩
  have hsum : A.card ≤ ∑ a ∈ A, nb G a B := by simpa using sum_le_sum hpos
  have hstep : ∀ a ∈ A, nb G a B ≤ 1 + ∑ x ∈ A.filter (fun x => nb G x B < nb G a B), nb G x B := by
    intro a ha
    by_contra hlt
    push Not at hlt
    have h1 : ((A.filter fun x => nb G x B < nb G a B).biUnion
        fun x => B.filter fun w => G.Adj x w).card < (B.filter fun w => G.Adj a w).card :=
      lt_of_le_of_lt card_biUnion_le (lt_of_le_of_lt (Nat.le_add_left _ 1) hlt)
    obtain ⟨b, hb, hb'⟩ := exists_mem_notMem_of_card_lt_card h1
    have hbB := (mem_filter.mp hb).1
    have h2 : ∀ x ∈ A, ∃ c ∈ B.erase b, G.Adj x c := by
      intro x hx
      by_cases hxb : nb G x B < nb G a B
      · obtain ⟨c, hc, hxc⟩ := hB x hx
        refine ⟨c, mem_erase.mpr ⟨?_, hc⟩, hxc⟩
        rintro rfl
        exact hb' (mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨hx, hxb⟩, mem_filter.mpr ⟨hc, hxc⟩⟩)
      · have h3 : 1 < (B.filter fun w => G.Adj x w).card :=
          (lt_of_le_of_lt (Nat.le_add_right _ _) hlt).trans_le (not_lt.mp hxb)
        obtain ⟨c, hc, hcb⟩ := exists_mem_ne h3 b
        exact ⟨c, mem_erase.mpr ⟨hcb, (mem_filter.mp hc).1⟩, (mem_filter.mp hc).2⟩
    exact notMem_erase b B (hmin h2 (erase_subset b B) hbB)
  obtain ⟨T, hT, hs⟩ := subset_sums (fun a => nb G a B) A hstep y (hy.trans hsum)
  refine ⟨B ∪ T, hs ▸ ?_⟩
  clear hs
  induction T using Finset.induction_on with
  | empty => simp [edgesIn_indep fun x hx z hz => hI x (hBI hx) z (hBI hz)]
  | insert v T hv ih =>
    have h1 := hT (mem_insert_self v T)
    have h2 : nb G v (B ∪ T) = nb G v B := by
      rw [nb, nb, filter_union, filter_eq_empty_iff (s := T) |>.mpr, union_empty]
      exact fun x hx => hA v h1 x (hT (mem_insert_of_mem hx))
    rw [union_insert, edgesIn_insert G fun h => (mem_union.mp h).elim
      (fun e => disjoint_left.mp hd (hBI e) h1) hv, h2, sum_insert hv, add_comm,
      ih ((subset_insert v T).trans hT)]

theorem forest_half [Fintype V] (F : SimpleGraph V) (W : Finset V) :
    (∀ X ⊆ W, X.Nonempty → edgesIn F X + 1 ≤ X.card) →
    ∃ K ⊆ W, IsFull Fᶜ K ∧ W.card ≤ 2 * K.card := by
  induction W using Finset.strongInduction with | _ W ih =>
  intro h
  rcases W.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, le_rfl, by simp [IsFull], by simp⟩
  obtain ⟨v, hv, hv1⟩ : ∃ v ∈ W, nb F v W < 2 := by
    refine exists_lt_of_sum_lt ?_
    have := h W le_rfl hne
    rw [sum_nb, sum_const, smul_eq_mul]
    omega
  obtain ⟨W', hsub, hm, hc⟩ := clean (fun x w => x = w ∨ F.Adj x w) {v} W 2 fun x hx => by
    rw [mem_singleton.mp hx, filter_or]
    refine (card_union_le _ _).trans ?_
    rw [filter_eq, ite_eq_left hv, card_singleton]
    exact Nat.add_le_add_left (Nat.le_of_lt_succ hv1) 1
  replace hm : ∀ w ∈ W', Fᶜ.Adj v w := fun w hw => not_or.mp (hm v (mem_singleton_self v) w hw)
  obtain ⟨K, hK, hi, hK2⟩ := ih W' (ssubset_iff_of_subset hsub |>.mpr ⟨v, hv, fun h =>
    (hm v h).ne rfl⟩) fun X hX => h X (hX.trans hsub)
  obtain ⟨h1, h2⟩ := hi.add_vertex fun x hx => hm x (hK hx)
  rw [card_singleton] at hc
  exact ⟨insert v K, insert_subset hv (hK.trans hsub), h1, by omega⟩

theorem minimal_cycle [Fintype V] (F : SimpleGraph V) {X : Finset V} (hne : X.Nonempty)
    (hX : X.card ≤ edgesIn F X)
    (hmin : ∀ Y ⊆ X, Y ≠ X → Y.Nonempty → edgesIn F Y + 1 ≤ Y.card) :
    edgesIn F X = X.card ∧ 3 ≤ X.card ∧
      ∀ k, k + 2 ≤ X.card → ∃ Y ⊆ X, Y.card + k + 1 = X.card ∧ edgesIn F Y + 1 = Y.card := by
  have h3 : 3 ≤ X.card := by
    have h1 := edgesIn_compl F X
    have h2 := card_pos.mpr hne
    by_contra h
    have h4 : X.card = 1 ∨ X.card = 2 := by omega
    rcases h4 with h4 | h4 <;> rw [h4] at h1 hX <;> simp at h1 <;> omega
  have herase : ∀ Y ⊆ X, 2 ≤ Y.card → ∀ v ∈ Y,
      edgesIn F Y + 2 ≤ Y.card + nb F v Y ∧ (Y.erase v).card + 1 = Y.card := by
    intro Y hY h2 v hv
    have h4 := card_erase_add_one hv
    have h5 := hmin (Y.erase v) ((erase_subset _ _).trans hY)
      (fun h => notMem_erase v Y (h ▸ hY hv)) (card_pos.mp (by omega))
    have h6 := edgesIn_erase F hv
    omega
  have heq : edgesIn F X = X.card := by
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hX
    have h4 : ∑ v ∈ X, (s + 2) ≤ ∑ v ∈ X, nb F v X := sum_le_sum fun v hv => by
      have := (herase X le_rfl (by omega) v hv).1
      omega
    rw [sum_nb, sum_const, smul_eq_mul, hs] at h4
    have h5 : X.card * s ≤ 2 * s := by linarith [mul_add X.card s 2]
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    exacts [hs, absurd (Nat.le_of_mul_le_mul_right h5 hpos) (by omega)]
  refine ⟨heq, h3, fun k => ?_⟩
  induction k with
  | zero =>
    intro _
    obtain ⟨v, hv, hv1⟩ : ∃ v ∈ X, nb F v X ≤ 2 := by
      refine exists_le_of_sum_le hne ?_
      rw [sum_nb, sum_const, smul_eq_mul, heq, mul_comm]
    have h4 := herase X le_rfl (by omega) v hv
    have h5 := edgesIn_erase F hv
    exact ⟨X.erase v, erase_subset _ _, by omega, by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨Y, hY, hc, he⟩ := ih (by omega)
    obtain ⟨v, hv, hv1⟩ : ∃ v ∈ Y, nb F v Y < 2 := by
      refine exists_lt_of_sum_lt ?_
      rw [sum_nb, sum_const, smul_eq_mul]
      omega
    have h4 := herase Y hY (by omega) v hv
    have h5 := edgesIn_erase F hv
    exact ⟨Y.erase v, (erase_subset _ _).trans hY, by omega, by omega⟩

theorem pair_edges [Fintype V] {G : SimpleGraph V} {x z : V} (h : x ≠ z) (h' : ¬ G.Adj x z) :
    edgesIn Gᶜ {x, z} = 1 := by
  obtain ⟨h1, h2⟩ := IsFull.add_vertex (G := Gᶜ) (v := x) (Q := {z}) (by simp [IsFull])
    fun w hw => mem_singleton.mp hw ▸ ⟨h, h'⟩
  rw [edgesIn_clique h1, h2, card_singleton, Nat.choose_self]

theorem join_edges [Fintype V] {G : SimpleGraph V} {X Z : Finset V}
    (h : ∀ x ∈ X, ∀ z ∈ Z, ¬ ¬ G.Adj x z) :
    edgesIn Gᶜ (X ∪ Z) = edgesIn Gᶜ X + edgesIn Gᶜ Z ∧ (X ∪ Z).card = X.card + Z.card := by
  have hd : Disjoint X Z := disjoint_left.mpr fun x hx hz => h x hx x hz (G.loopless.irrefl x)
  exact ⟨edgesIn_union _ hd fun x hx z hz e => h x hx z hz e.2, card_union_of_disjoint hd⟩

theorem excess_or_half [Fintype V] (G : SimpleGraph V) (D : ℕ) (j : ℕ) : ∀ W : Finset V,
    (∀ v ∈ W, (W.filter fun w => ¬ G.Adj v w).card ≤ D) →
    (∃ J ⊆ W, edgesIn Gᶜ J = j ∧ J.card ≤ j + 2) ∨
      ∃ K ⊆ W, IsFull G K ∧ W.card ≤ 2 * K.card + (j + 1) * D := by
  induction j using Nat.strong_induction_on with | _ j ih =>
  intro W hW
  by_cases hf : ∀ X ⊆ W, X.Nonempty → edgesIn Gᶜ X + 1 ≤ X.card
  · obtain ⟨K, hK, hi, hc⟩ := forest_half Gᶜ W hf
    exact Or.inr ⟨K, hK, compl_compl G ▸ hi, by omega⟩
  push Not at hf
  obtain ⟨X₀, hX₀, hne₀, he₀⟩ := hf
  obtain ⟨X, hX, ⟨hne, he⟩, hmin⟩ := exists_minimal_le_of_wellFoundedLT
    (fun X : Finset V => X.Nonempty ∧ X.card ≤ edgesIn Gᶜ X) X₀ ⟨hne₀, by omega⟩
  obtain ⟨h1, h2, h3⟩ := minimal_cycle Gᶜ hne he fun Y hY hYX hYne => by
    by_contra h
    exact hYX (le_antisymm hY (hmin ⟨hYne, by omega⟩ hY))
  have hXW : X ⊆ W := hX.trans hX₀
  obtain ⟨W', hsub, hjoin, hc⟩ := clean (fun x w => ¬ G.Adj x w) X W D fun x hx => hW x (hXW hx)
  rcases Nat.lt_trichotomy (j + 1) X.card with hj | hj | hj
  · obtain ⟨Y, hY, hYc, hYe⟩ := h3 (X.card - (j + 2)) (by omega)
    exact Or.inl ⟨Y, hY.trans hXW, by omega, by omega⟩
  · by_cases hcl : IsFull G W'
    · exact Or.inr ⟨W', hsub, hcl, by rw [hj]; omega⟩
    · unfold IsFull at hcl; push Not at hcl
      obtain ⟨x, hx, z, hz, hxz, hadj⟩ := hcl
      obtain ⟨Y, hY, hYc, hYe⟩ := h3 0 (by omega)
      have hp : {x, z} ⊆ W' := insert_subset hx (singleton_subset_iff.mpr hz)
      obtain ⟨h4, h5⟩ := join_edges fun a ha b hb => hjoin a (hY ha) b (hp hb)
      rw [pair_edges hxz hadj] at h4; rw [card_pair hxz] at h5
      exact Or.inl ⟨Y ∪ {x, z}, union_subset (hY.trans hXW) (hp.trans hsub), by omega, by omega⟩
  · rcases ih (j - X.card) (by omega) W' fun v hv =>
        (card_le_card (filter_subset_filter _ hsub)).trans (hW v (hsub hv)) with
      ⟨J, hJ, hJe, hJc⟩ | ⟨K, hK, hKc, hKe⟩
    · obtain ⟨h4, h5⟩ := join_edges fun a ha b hb => hjoin a ha b (hJ hb)
      exact Or.inl ⟨X ∪ J, union_subset hXW (hJ.trans hsub), by omega, by omega⟩
    · refine Or.inr ⟨K, hK.trans hsub, hKc, ?_⟩
      have h4 : (j + 1) * D = (j - X.card + 1) * D + X.card * D := by rw [← add_mul]; congr 1; omega
      omega

theorem matching_or_clique [Fintype V] (G : SimpleGraph V) (D : ℕ) (j : ℕ) : ∀ W : Finset V,
    (∀ v ∈ W, (W.filter fun w => ¬ G.Adj v w).card ≤ D) →
    (∃ J ⊆ W, edgesIn Gᶜ J = j ∧ J.card = 2 * j) ∨
      ∃ K ⊆ W, IsFull G K ∧ W.card ≤ K.card + 2 * j * D := by
  induction j with
  | zero => exact fun W _ => Or.inl ⟨∅, empty_subset _, edgesIn_indep (by simp), rfl⟩
  | succ j ih =>
    intro W hW
    by_cases hcl : IsFull G W
    · exact Or.inr ⟨W, le_rfl, hcl, by omega⟩
    unfold IsFull at hcl; push Not at hcl
    obtain ⟨x, hx, z, hz, hxz, hadj⟩ := hcl
    have hp : {x, z} ⊆ W := insert_subset hx (singleton_subset_iff.mpr hz)
    obtain ⟨W', hsub, hjoin, hc⟩ :=
      clean (fun x w => ¬ G.Adj x w) {x, z} W D fun x hx => hW x (hp hx)
    rw [card_pair hxz] at hc
    rcases ih W' fun v hv =>
        (card_le_card (filter_subset_filter _ hsub)).trans (hW v (hsub hv)) with
      ⟨J, hJ, hJe, hJc⟩ | ⟨K, hK, hKc, hKe⟩
    · obtain ⟨h4, h5⟩ := join_edges (G := G) (X := {x, z}) (Z := J)
        fun a ha b hb => hjoin a ha b (hJ hb)
      rw [pair_edges hxz hadj] at h4; rw [card_pair hxz] at h5
      exact Or.inl ⟨{x, z} ∪ J, union_subset hp (hJ.trans hsub), by omega, by omega⟩
    · refine Or.inr ⟨K, hK.trans hsub, hKc, ?_⟩
      have h4 : 2 * (j + 1) * D = 2 * j * D + 2 * D := by ring
      omega

section Structure

def nearTo (G : SimpleGraph V) (s : ℕ) (A : Finset V) (v : V) : Prop :=
  (A.filter fun w => ¬ G.Adj v w).card ≤ s

def farFrom (G : SimpleGraph V) (s : ℕ) (A : Finset V) (v : V) : Prop :=
  (A.filter fun w => G.Adj v w).card ≤ s

structure Setting (G : SimpleGraph V) (R : Finset V) (y s N : ℕ) : Prop where
  omits : Omits G y
  two : 2 ≤ s
  small : ∀ x j : ℕ, x.choose 2 ≤ y + j → (2 * j ≤ x ∨ j + 2 ≤ x) → x ≤ s
  ram : ∀ X ⊆ R, N ≤ X.card → ∃ A ⊆ X, 3 * (s * s) ≤ A.card ∧ IsFull G A

variable [Fintype V] {G : SimpleGraph V} {R : Finset V} {y s N : ℕ}

theorem IsFull.card_le {A : Finset V} (h : IsFull G A) : A.card ≤ G.cliqueNum :=
  SimpleGraph.IsClique.card_le_cliqueNum (t := A) fun x hx z hz hxz =>
    h x (mem_coe.mp hx) z (mem_coe.mp hz) hxz

theorem config_edges {J P Q : Finset V} (hP : IsFull G P) (hQ : IsFull G Q)
    (hJP : ∀ x ∈ J, ∀ z ∈ P, G.Adj x z) (hd : ∀ x ∈ J ∪ P, ∀ z ∈ Q, x ≠ z ∧ ¬ G.Adj x z) :
    edgesIn G (J ∪ P ∪ Q) + edgesIn Gᶜ J = (J.card + P.card).choose 2 + Q.card.choose 2 := by
  obtain ⟨h1, h2⟩ := join_edges fun x hx z hz => not_not.mpr (hJP x hx z hz)
  have h3 : edgesIn Gᶜ P = 0 := edgesIn_indep fun x hx z hz e => e.2 (hP x hx z hz e.1)
  have h4 := edgesIn_compl G (J ∪ P)
  rw [edgesIn_union G (disjoint_left.mpr fun x hx hz => (hd x hx x hz).1 rfl)
    fun x hx z hz => (hd x hx z hz).2, edgesIn_clique hQ]
  rw [h2] at h4
  omega

theorem Setting.no_split (h : Setting G R y s N) {v : V} {P Q : Finset V}
    (hc : IsFull G (P ∪ Q)) (hP : ∀ x ∈ P, G.Adj v x) (hQ : ∀ x ∈ Q, ¬ G.Adj v x) (hv : v ∉ Q)
    (hp : s ≤ P.card) (hq : s ≤ Q.card) : False := by
  obtain ⟨a, r, hy, hr⟩ := number_one y
  have ha := h.small a 0 (by omega) (by omega)
  obtain ⟨P', hP', hPc⟩ := exists_subset_card_eq (show r ≤ P.card by omega)
  obtain ⟨Q', hQ', hQc⟩ := exists_subset_card_eq (show a - r ≤ Q.card by omega)
  have hd : Disjoint P' Q' := disjoint_left.mpr fun x hx hz => hQ x (hQ' hz) (hP x (hP' hx))
  have hn : v ∉ P' ∪ Q' := fun e =>
    (mem_union.mp e).elim (fun e => (hP v (hP' e)).ne rfl) fun e => hv (hQ' e)
  apply h.omits (insert v (P' ∪ Q'))
  rw [edgesIn_insert G hn, edgesIn_clique (hc.subset (union_subset_union hP' hQ')),
    card_union_of_disjoint hd, nb, filter_union, filter_true_of_mem fun x hx => hP x (hP' hx),
    filter_false_of_mem fun x hx => hQ x (hQ' hx), union_empty, hPc, hQc, hy]
  congr 2
  omega

theorem Setting.near_or_far (h : Setting G R y s N) {A : Finset V} (hA : IsFull G A) (v : V) :
    nearTo G s A v ∨ farFrom G s A v := by
  by_cases hv : v ∈ A
  · refine Or.inl ((card_le_card (t := {v}) fun x hx => mem_singleton.mpr (by_contra fun e => ?_)).trans
      (by rw [card_singleton]; have := h.two; omega))
    exact (mem_filter.mp hx).2 (hA v hv x (mem_filter.mp hx).1 (Ne.symm e))
  · by_contra e
    rw [not_or, nearTo, farFrom, not_le, not_le] at e
    refine h.no_split (v := v) (P := A.filter fun w => G.Adj v w)
      (Q := A.filter fun w => ¬ G.Adj v w)
      (hA.subset (union_subset (filter_subset _ _) (filter_subset _ _)))
      (fun x hx => (mem_filter.mp hx).2) (fun x hx => (mem_filter.mp hx).2)
      (fun hx => hv (mem_filter.mp hx).1) e.2.le e.1.le

theorem Setting.pick_from (h : Setting G R y s N) {A : Finset V} (hA : IsFull G A)
    (hc : 3 * (s * s) ≤ A.card) {X Y : Finset V} (hX : ∀ x ∈ X, nearTo G s A x)
    (hY : ∀ x ∈ Y, farFrom G s A x) (hXY : X.card + Y.card ≤ 2 * s) {n : ℕ} (hn : n ≤ s) :
    ∃ P ⊆ A, P.card = n ∧ IsFull G P ∧ (∀ x ∈ X, ∀ z ∈ P, G.Adj x z) ∧
      ∀ x ∈ Y, ∀ z ∈ P, x ≠ z ∧ ¬ G.Adj x z := by
  have h2 := h.two
  have hs : 2 * s ≤ s * s := Nat.mul_le_mul_right s h2
  obtain ⟨A', hA', h3, h4⟩ := clean (fun x w => ¬ G.Adj x w) X A s hX
  have h5 : X.card * s + Y.card * s ≤ 2 * (s * s) := by
    rw [← add_mul, ← mul_assoc]; exact Nat.mul_le_mul_right s hXY
  obtain ⟨A'', hA'', h7, h6⟩ := clean (fun x w => G.Adj x w) Y A' s fun x hx =>
    (card_le_card (filter_subset_filter _ hA')).trans (hY x hx)
  obtain ⟨P, hP', hPc⟩ := exists_subset_card_eq (show n ≤ A''.card by omega)
  have hP := hP'.trans hA''
  refine ⟨P, hP.trans hA', hPc, hA.subset (hP.trans hA'),
    fun x hx z hz => not_not.mp (h3 x hx z (hP hz)), fun x hx z hz => ⟨?_, h7 x hx z (hP' hz)⟩⟩
  rintro rfl
  have h8 : A.erase x ⊆ A.filter fun w => G.Adj x w := fun w hw =>
    mem_filter.mpr ⟨mem_of_mem_erase hw, hA x (hA' (hP hz)) w (mem_of_mem_erase hw)
      (ne_of_mem_erase hw).symm⟩
  have h9 := (card_le_card h8).trans (hY x hx)
  have h10 := card_erase_add_one (hA' (hP hz))
  omega

theorem Setting.few_missing (h : Setting G R y s N) {A : Finset V} (hA : IsFull G A)
    (hc : 3 * (s * s) ≤ A.card) {W : Finset V} (hW : W ⊆ R) (hn : ∀ v ∈ W, nearTo G s A v)
    (u : V) (hu : u ∈ W) : (W.filter fun w => ¬ G.Adj u w).card ≤ N := by
  have h2 := h.two
  have hs : 2 * s ≤ s * s := Nat.mul_le_mul_right s h2
  by_contra hlt
  have h1 := card_erase_add_one (mem_filter.mpr ⟨hu, G.loopless.irrefl u⟩ :
    u ∈ W.filter fun w => ¬ G.Adj u w)
  obtain ⟨S, hS, hSc, hSf⟩ := h.ram ((W.filter fun w => ¬ G.Adj u w).erase u)
    ((erase_subset _ _).trans ((filter_subset _ _).trans hW)) (by omega)
  obtain ⟨S', hS', hS'c⟩ := exists_subset_card_eq (show s ≤ S.card by omega)
  have hm : ∀ x ∈ S', x ≠ u ∧ x ∈ W ∧ ¬ G.Adj u x := fun x hx =>
    ⟨ne_of_mem_erase (hS (hS' hx)), mem_filter.mp (mem_of_mem_erase (hS (hS' hx)))⟩
  obtain ⟨P, _, hPc, hPf, hP, _⟩ := h.pick_from hA hc (X := insert u S') (Y := ∅)
    (fun x hx => (mem_insert.mp hx).elim (fun e => e ▸ hn u hu) fun e => hn x (hm x e).2.1)
    (by simp) (by have := card_insert_le u S'; rw [card_empty]; omega) le_rfl
  exact h.no_split (v := u) (P := P) (Q := S')
    (hPf.join (hSf.subset hS') fun x hx z hz => (hP z (mem_insert_of_mem hz) x hx).symm)
    (hP u (mem_insert_self _ _)) (fun x hx => (hm x hx).2.2) (fun e => (hm u e).1 rfl)
    hPc.ge hS'c.ge

theorem Setting.block_two (h : Setting G R y s N) (hy : 1 ≤ y) {A : Finset V} (hA : IsFull G A)
    (hc : 3 * (s * s) ≤ A.card) {W : Finset V} (hW : W ⊆ R) (hn : ∀ v ∈ W, nearTo G s A v) :
    W.card ≤ 2 * G.cliqueNum + s * N := by
  obtain ⟨b, j, h1, h2, _⟩ := number_two y hy
  have hb := h.small b j h1.ge (Or.inr h2)
  rcases excess_or_half G N j W (h.few_missing hA hc hW hn) with ⟨J, hJ, he, hJc⟩ | ⟨K, _, hK, hKc⟩
  · obtain ⟨P, _, hPc, hPf, hP, _⟩ := h.pick_from hA hc (X := J) (Y := ∅)
      (fun x hx => hn x (hJ hx)) (by simp) (by rw [card_empty]; omega)
      (show b - J.card ≤ s by omega)
    have h3 := config_edges (Q := ∅) hPf (by simp [IsFull]) hP (by simp)
    rw [he, hPc, card_empty, Nat.add_sub_cancel' (by omega)] at h3
    exact absurd (by simp at h3 ⊢; omega) (h.omits (J ∪ P ∪ ∅))
  · have h3 : K.card ≤ G.cliqueNum := IsFull.card_le hK
    have h4 : (j + 1) * N ≤ s * N := Nat.mul_le_mul_right N (by omega)
    omega

theorem Setting.block_one (h : Setting G R y s N) {A : Finset V} (hA : IsFull G A)
    (hc : 3 * (s * s) ≤ A.card) {W : Finset V} (hW : W ⊆ R) (hn : ∀ v ∈ W, nearTo G s A v)
    {b j c : ℕ} (hy : y + j = b.choose 2 + c.choose 2) (hj : 2 * j ≤ b)
    (hext : ∀ J ⊆ W, J.card ≤ s → ∃ P Q : Finset V, P.card = b - 2 * j ∧ Q.card = c ∧
      IsFull G P ∧ IsFull G Q ∧ (∀ x ∈ J, ∀ z ∈ P, G.Adj x z) ∧
      ∀ x ∈ J ∪ P, ∀ z ∈ Q, x ≠ z ∧ ¬ G.Adj x z) :
    b ≤ s → W.card ≤ G.cliqueNum + s * N := by
  intro hb
  rcases matching_or_clique G N j W (h.few_missing hA hc hW hn) with ⟨J, hJ, he, hJc⟩ | ⟨K, _, hK, hKc⟩
  · obtain ⟨P, Q, hPc, hQc, hP, hQ, hJP, hd⟩ := hext J hJ (by omega)
    have h3 := config_edges hP hQ hJP hd
    rw [he, hPc, hQc, hJc, Nat.add_sub_cancel' hj] at h3
    exact absurd (by omega) (h.omits (J ∪ P ∪ Q))
  · have h3 : K.card ≤ G.cliqueNum := IsFull.card_le hK
    have h4 : 2 * j * N ≤ s * N := Nat.mul_le_mul_right N (by omega)
    omega

theorem Setting.both_near (h : Setting G R y s N) {A B : Finset V} (hA : IsFull G A)
    (hAc : 3 * (s * s) ≤ A.card) (hB : IsFull G B) (hBc : 3 * (s * s) ≤ B.card)
    (hfar : ∀ v ∈ B, farFrom G s A v) {W : Finset V} (hW : W ⊆ R)
    (h1 : ∀ v ∈ W, nearTo G s A v) (h2 : ∀ v ∈ W, nearTo G s B v) : W.card < N := by
  have hs2 := h.two
  have hs : 2 * s ≤ s * s := Nat.mul_le_mul_right s hs2
  by_contra hlt
  obtain ⟨S, hS, hSc, hSf⟩ := h.ram W hW (not_lt.mp hlt)
  obtain ⟨S', hS', hS'c⟩ := exists_subset_card_eq (show s ≤ S.card by omega)
  obtain ⟨Z, hZ, hZc, hZf, hZ1, _⟩ := h.pick_from hB hBc (X := S') (Y := ∅)
    (fun x hx => h2 x (hS (hS' hx))) (by simp) (by rw [card_empty]; omega) le_rfl
  obtain ⟨P, _, hPc, _, hP1, hP2⟩ := h.pick_from hA hAc (X := S') (Y := Z)
    (fun x hx => h1 x (hS (hS' hx))) (fun x hx => hfar x (hZ hx)) (by omega)
    (show 1 ≤ s by omega)
  obtain ⟨v, hv⟩ : P.Nonempty := card_pos.mp (by omega)
  exact h.no_split (v := v) (P := S') (Q := Z) ((hSf.subset hS').join hZf hZ1)
    (fun x hx => (hP1 x hx v hv).symm) (fun x hx e => (hP2 x hx v hv).2 e.symm)
    (fun e => (hP2 v e v hv).1 rfl) hS'c.ge hZc.ge

theorem Setting.bound_one (h : Setting G R y s N) (hy : ∃ a c : ℕ, y = a.choose 2 + c.choose 2)
    (hy' : ∃ b j : ℕ, 2 * j ≤ b ∧ y + j = b.choose 2) :
    R.card ≤ 1 * G.cliqueNum + (2 * s + 2) * N := by
  have hN : (2 * s + 2) * N = 2 * (s * N) + 2 * N := by ring
  rcases Nat.lt_or_ge R.card N with hR | hR
  · omega
  obtain ⟨a, c, hac⟩ := hy
  obtain ⟨b, j, hj, hb⟩ := hy'
  obtain ⟨A, hAR, hAc, hA⟩ := h.ram R le_rfl hR
  have h1 := card_filter_add_card_filter_not (s := R) fun v => nearTo G s A v
  have h2 : (R.filter fun v => ¬ nearTo G s A v).card < N := by
    by_contra hlt
    obtain ⟨B, hB, hBc, hBf⟩ := h.ram _ (filter_subset _ _) (not_lt.mp hlt)
    have ha := h.small a 0 (by omega) (by omega)
    have hc := h.small c 0 (by omega) (by omega)
    have hs : 2 * s ≤ s * s := Nat.mul_le_mul_right s h.two
    obtain ⟨Q, hQ, hQc⟩ := exists_subset_card_eq (show c ≤ B.card by omega)
    obtain ⟨P, _, hPc, hPf, _, hd⟩ := h.pick_from hA hAc (X := ∅) (Y := Q) (by simp)
      (fun x hx => (h.near_or_far hA x).resolve_left (mem_filter.mp (hB (hQ hx))).2)
      (by rw [card_empty]; omega) ha
    refine h.omits (Q ∪ P) ?_
    rw [edgesIn_union G (disjoint_left.mpr fun x hx hz => (hd x hx x hz).1 rfl)
      fun x hx z hz => (hd x hx z hz).2, edgesIn_clique hPf, edgesIn_clique (hBf.subset hQ),
      hPc, hQc, hac, add_comm]
  have hbs := h.small b j hb.ge (Or.inl hj)
  have h3 := h.block_one hA hAc (W := R.filter fun v => nearTo G s A v) (filter_subset _ R)
    (fun v hv => (mem_filter.mp hv).2) (b := b) (j := j) (c := 0) hb hj (fun J hJ hJc => by
      obtain ⟨P, _, hPc, hPf, hP, _⟩ := h.pick_from hA hAc (X := J) (Y := ∅)
        (fun x hx => (mem_filter.mp (hJ hx)).2) (by simp) (by rw [card_empty]; omega)
        (show b - 2 * j ≤ s by omega)
      exact ⟨P, ∅, hPc, rfl, hPf, by simp [IsFull], hP, by simp⟩) hbs
  omega

theorem Setting.bound_two (h : Setting G R y s N) (hy1 : 1 ≤ y)
    (hy : ∃ a b c : ℕ, y = a.choose 2 + b.choose 2 + c.choose 2) :
    R.card ≤ 2 * G.cliqueNum + (2 * s + 2) * N := by
  have hN : (2 * s + 2) * N = 2 * (s * N) + 2 * N := by ring
  rcases Nat.lt_or_ge R.card N with hR | hR
  · omega
  obtain ⟨A, hAR, hAc, hA⟩ := h.ram R le_rfl hR
  have h1 := card_filter_add_card_filter_not (s := R) fun v => nearTo G s A v
  have h2 := h.block_two hy1 hA hAc (W := R.filter fun v => nearTo G s A v) (filter_subset _ R)
    fun v hv => (mem_filter.mp hv).2
  rcases Nat.lt_or_ge (R.filter fun v => ¬ nearTo G s A v).card N with hF | hF
  · omega
  obtain ⟨B, hB, hBc, hBf⟩ := h.ram _ (filter_subset _ _) hF
  have hs : 2 * s ≤ s * s := Nat.mul_le_mul_right s h.two
  have hfar : ∀ v ∈ B, farFrom G s A v := fun x hx =>
    (h.near_or_far hA x).resolve_left (mem_filter.mp (hB hx)).2
  obtain ⟨b, j, c, hbj, hj⟩ := number_three y
  have hb1 := le_choose_two b
  have hbs := h.small b j (by omega) (Or.inl hj)
  have hcs := h.small c 0 (by omega) (by omega)
  set R₁ := R.filter fun v => nearTo G s A v
  set R₂ := R.filter fun v => ¬ nearTo G s A v
  have hR₁ : ∀ v ∈ R₁, v ∈ R ∧ nearTo G s A v := fun v hv => mem_filter.mp hv
  have hR₂ : ∀ v ∈ R₂, v ∈ R ∧ farFrom G s A v := fun v hv =>
    ⟨(mem_filter.mp hv).1, (h.near_or_far hA v).resolve_left (mem_filter.mp hv).2⟩
  have h3 := card_filter_add_card_filter_not (s := R₁) fun v => nearTo G s B v
  have h4 := card_filter_add_card_filter_not (s := R₂) fun v => nearTo G s B v
  have h5 : (R₁.filter fun v => nearTo G s B v).card < N :=
    h.both_near hA hAc hBf hBc hfar (fun v hv => (hR₁ v (mem_filter.mp hv).1).1)
      (fun v hv => (hR₁ v (mem_filter.mp hv).1).2) fun v hv => (mem_filter.mp hv).2
  have h6 : (R₁.filter fun v => ¬ nearTo G s B v).card ≤ G.cliqueNum + s * N :=
    h.block_one hA hAc (fun v hv => (hR₁ v (mem_filter.mp hv).1).1)
      (fun v hv => (hR₁ v (mem_filter.mp hv).1).2) hbj hj (fun J hJ hJc => by
        obtain ⟨Q, hQB, hQc, hQf, _, hd⟩ := h.pick_from hBf hBc (X := ∅) (Y := J) (by simp)
          (fun x hx => (h.near_or_far hBf x).resolve_left (mem_filter.mp (hJ hx)).2)
          (by rw [card_empty]; omega) hcs
        obtain ⟨P, _, hPc, hPf, hP, hd'⟩ := h.pick_from hA hAc (X := J) (Y := Q)
          (fun x hx => (hR₁ x (mem_filter.mp (hJ hx)).1).2) (fun x hx => hfar x (hQB hx))
          (by omega) (show b - 2 * j ≤ s by omega)
        refine ⟨P, Q, hPc, hQc, hPf, hQf, hP, fun x hx z hz => ?_⟩
        exact (mem_union.mp hx).elim (fun hx => hd x hx z hz) fun hx =>
          ⟨(hd' z hz x hx).1.symm, fun e => (hd' z hz x hx).2 e.symm⟩) hbs
  have h7 : (R₂.filter fun v => nearTo G s B v).card ≤ G.cliqueNum + s * N :=
    h.block_one hBf hBc (fun v hv => (hR₂ v (mem_filter.mp hv).1).1)
      (fun v hv => (mem_filter.mp hv).2) hbj hj (fun J hJ hJc => by
        obtain ⟨P, hPB, hPc, hPf, hP, _⟩ := h.pick_from hBf hBc (X := J) (Y := ∅)
          (fun x hx => (mem_filter.mp (hJ hx)).2) (by simp)
          (by rw [card_empty]; omega) (show b - 2 * j ≤ s by omega)
        obtain ⟨Q, _, hQc, hQf, _, hd⟩ := h.pick_from hA hAc (X := ∅) (Y := J ∪ P) (by simp)
          (fun x hx => (mem_union.mp hx).elim (fun e => (hR₂ x (mem_filter.mp (hJ e)).1).2)
            fun e => hfar x (hPB e))
          (by have := card_union_le J P; rw [card_empty]; omega) hcs
        exact ⟨P, Q, hPc, hQc, hPf, hQf, hP, hd⟩) hbs
  have h8 : (R₂.filter fun v => ¬ nearTo G s B v).card < N := by
    by_contra hlt
    obtain ⟨D, hD, hDc, hDf⟩ := h.ram _ (fun v hv => (hR₂ v (mem_filter.mp hv).1).1) (not_lt.mp hlt)
    obtain ⟨a₁, a₂, a₃, ha⟩ := hy
    have ha₁ := h.small a₁ 0 (by omega) (by omega)
    have ha₂ := h.small a₂ 0 (by omega) (by omega)
    have ha₃ := h.small a₃ 0 (by omega) (by omega)
    obtain ⟨P, hP, hPc⟩ := exists_subset_card_eq (show a₁ ≤ D.card by omega)
    obtain ⟨Q, hQ, hQc, hQf, _, hd⟩ := h.pick_from hBf hBc (X := ∅) (Y := P) (by simp)
      (fun x hx => (h.near_or_far hBf x).resolve_left (mem_filter.mp (hD (hP hx))).2)
      (by rw [card_empty]; omega) ha₂
    obtain ⟨T, _, hTc, hTf, _, hd'⟩ := h.pick_from hA hAc (X := ∅) (Y := P ∪ Q) (by simp)
      (fun x hx => (mem_union.mp hx).elim
        (fun e => (hR₂ x (mem_filter.mp (hD (hP e))).1).2) fun e => hfar x (hQ e))
      (by have := card_union_le P Q; rw [card_empty]; omega) ha₃
    refine h.omits (P ∪ Q ∪ T) ?_
    rw [edgesIn_union G (disjoint_left.mpr fun x hx hz => (hd' x hx x hz).1 rfl)
        fun x hx z hz => (hd' x hx z hz).2,
      edgesIn_union G (disjoint_left.mpr fun x hx hz => (hd x hx x hz).1 rfl)
        fun x hx z hz => (hd x hx z hz).2,
      edgesIn_clique hTf, edgesIn_clique hQf, edgesIn_clique (hDf.subset hP), hPc, hQc, hTc, ha]
  omega

theorem exists_setting (G : SimpleGraph V) (h : Omits G y) (hs : s = Nat.sqrt (2 * y) + 2) :
    ∃ R : Finset V, Fintype.card V = G.indepNum + R.card ∧
      Setting G R y s (2 ^ (3 * (s * s) + y)) := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hI1 : IsFull Gᶜ I := fun x hx z hz e =>
    ⟨e, hI.isIndepSet (mem_coe.mpr hx) (mem_coe.mpr hz) e⟩
  have hsm : ∀ x j : ℕ, x.choose 2 ≤ y + j → (2 * j ≤ x ∨ j + 2 ≤ x) → x ≤ s := by
    intro x j h hj
    rcases Nat.lt_or_ge x 3 with h3 | h3
    · omega
    obtain ⟨z, rfl⟩ : ∃ z, x = z + 2 := ⟨x - 2, by omega⟩
    have h4 : (z + 2) * (z + 1) = 2 * (z + 2).choose 2 := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (z + 2)).two_dvd]
      simp
    have h5 : z * z ≤ 2 * y := by
      have : (z + 2) * (z + 1) = z * z + 3 * z + 2 := by ring
      omega
    have := Nat.le_sqrt.mpr h5
    omega
  refine ⟨Iᶜ, by rw [← hI.card_eq, card_add_card_compl], h, by omega, hsm, fun X hX hc => ?_⟩
  rcases ramsey G _ (3 * (s * s)) y rfl X hc with ⟨A, hA, hAc, hAf⟩ | ⟨A, hA, hAc, hAf⟩
  · exact ⟨A, hA, hAc.ge, hAf⟩
  have hout : ∀ a ∈ A, a ∉ I := fun a ha => mem_compl.mp (hX (hA ha))
  obtain ⟨S, hS⟩ := indep_outside (disjoint_right.mpr hout) hI1.indep hAf.indep (fun a ha => by
    by_contra hno
    push Not at hno
    obtain ⟨h1, h2⟩ := hI1.add_vertex (v := a) fun x hx => ⟨fun e => hout a ha (e ▸ hx), hno x hx⟩
    have h3 := h1.card_le
    rw [h2, hI.card_eq, SimpleGraph.cliqueNum_compl] at h3
    omega) hAc.ge
  exact absurd hS (h S)

end Structure

theorem vertexBound_of {k y : ℕ} (h : ∀ (V : Type u) [Fintype V] (G : SimpleGraph V)
    (R : Finset V) (s N : ℕ), Setting G R y s N → 1 ≤ y →
      R.card ≤ k * G.cliqueNum + (2 * s + 2) * N) : VertexBound.{u} k y (2 ^ (15 * y + 27)) := by
  intro V _ G hG
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · exact absurd (edgesIn_indep (by simp)) (hG ∅)
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt (2 * y) + 2 := ⟨_, rfl⟩
  obtain ⟨R, hR, hS⟩ := exists_setting G hG hs
  have h0 := h V G R _ _ hS hy
  obtain ⟨q, hq⟩ : ∃ q, q = Nat.sqrt (2 * y) := ⟨_, rfl⟩
  rw [← hq] at hs
  have h1 : q * q ≤ 2 * y := hq ▸ Nat.sqrt_le (2 * y)
  have h2 : 4 * q ≤ q * q + 4 := by nlinarith [sq_nonneg ((q : ℤ) - 2)]
  have h3 : s * s = q * q + 4 * q + 4 := by rw [hs]; ring
  have h4 : q ≤ q * q := Nat.le_mul_self q
  have h5 : 2 * s + 2 ≤ 2 ^ (2 * y + 3) := by
    have := Nat.lt_two_pow_self (n := 2 * y + 2)
    rw [pow_succ]
    omega
  have h6 := calc (2 * s + 2) * 2 ^ (3 * (s * s) + y) ≤ 2 ^ (2 * y + 3) * 2 ^ (3 * (s * s) + y) :=
        Nat.mul_le_mul_right _ h5
    _ = 2 ^ (2 * y + 3 + (3 * (s * s) + y)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (15 * y + 27) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem parts_edges {V : Type u} [Fintype V] {ι : Type*} [Fintype ι] (G : SimpleGraph V)
    (p : V → ι) (hG : ∀ x z, G.Adj x z ↔ x ≠ z ∧ p x = p z) (S : Finset V) :
    ∃ c : ι → ℕ, edgesIn G S = ∑ i, (c i).choose 2 ∧
      ∀ i, (∀ x z, p x = i → p z = i → x = z) → c i ≤ 1 := by
  refine ⟨fun i => (S.filter fun x => p x = i).card, ?_, fun i h => card_le_one.mpr fun x hx z hz =>
    h x z (mem_filter.mp hx).2 (mem_filter.mp hz).2⟩
  induction S using Finset.induction_on with
  | empty => simp [edgesIn_eq]
  | insert v S hv ih =>
    have h1 : ∀ i, ((insert v S).filter fun x => p x = i).card.choose 2 =
        (S.filter fun x => p x = i).card.choose 2 +
          if p v = i then (S.filter fun x => p x = i).card else 0 := by
      intro i
      rw [filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem fun e => hv (mem_filter.mp e).1, choose_two_succ]
      · rfl
    rw [edgesIn_insert G hv, sum_congr rfl fun i _ => h1 i, sum_add_distrib, ih,
      sum_ite_eq univ (p v), ite_eq_left (mem_univ _), nb]
    congr 2
    refine filter_congr fun w hw => ?_
    rw [hG]
    exact ⟨fun h => h.2.symm, fun h => ⟨fun e => hv (e ▸ hw), h.symm⟩⟩

theorem pair_edges_count {V : Type u} [Fintype V] {ι : Type*} (G H : SimpleGraph V)
    (hH : ∀ a b, H.Adj a b ↔ a ≠ b ∧ ¬ G.Adj a b) (p : V → ι) (q : V → Prop)
    (hG : ∀ x z, G.Adj x z ↔ p x ≠ p z ∧ q x ∧ q z)
    (hp : ∀ x z w, q x → p x = p z → p x = p w → x ≠ z → x ≠ w → z = w) (S : Finset V) :
    ∃ a j : ℕ, 2 * j ≤ a ∧ edgesIn G S + j = a.choose 2 := by
  have h0 : ∀ x ∈ S \ S.filter q, ¬ q x := fun x hx e =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, e⟩)
  have h1 := edgesIn_union G (X := S.filter q) (Z := S \ S.filter q) disjoint_sdiff
    fun x _ z hz e => h0 z hz ((hG x z).mp e).2.2
  rw [union_sdiff_of_subset (filter_subset _ S), edgesIn_indep (S := S \ S.filter q)
    fun x hx z _ e => h0 x hx ((hG x z).mp e).2.1, add_zero] at h1
  refine ⟨(S.filter q).card, edgesIn H (S.filter q), ?_, by rw [h1, edgesIn_add hH]⟩
  rw [← sum_nb]
  refine (sum_le_card_nsmul _ _ 1 fun v hv => card_le_one.mpr fun x hx z hz => ?_).trans (by simp)
  have h2 : ∀ x ∈ (S.filter q).filter fun w => H.Adj v w, v ≠ x ∧ p v = p x := fun x hx => by
    obtain ⟨hx, hadj⟩ := mem_filter.mp hx
    refine ⟨((hH v x).mp hadj).1, ?_⟩
    by_contra e
    exact ((hH v x).mp hadj).2 ((hG v x).mpr ⟨e, (mem_filter.mp hv).2, (mem_filter.mp hx).2⟩)
  exact hp v x z (mem_filter.mp hv).2 (h2 x hx).2 (h2 z hz).2 (h2 x hx).1 (h2 z hz).1

theorem indepNum_eq {V : Type u} [Fintype V] {T : Type*} [Fintype T] (G : SimpleGraph V)
    (f : V → T) (g : T → V) (hf : ∀ x z, f x = f z → x ≠ z → G.Adj x z)
    (hg : ∀ i j, i ≠ j → g i ≠ g j ∧ ¬ G.Adj (g i) (g j)) : G.indepNum = Fintype.card T := by
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    refine card_le_card_of_injOn (t := univ) f (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
    intro x hx z hz h
    by_contra e
    exact hI.isIndepSet hx hz e (hf x z h e)
  · rw [← card_univ, ← card_image_of_injective univ fun i j h => by_contra fun e => (hg i j e).1 h]
    refine SimpleGraph.IsIndepSet.card_le_indepNum fun x hx z hz e => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_coe.mp hz)
    exact (hg i j fun h => e (h ▸ rfl)).2

theorem cliques_and_points (k W b : ℕ) (hW : 1 ≤ W) (hk : 1 ≤ k) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V), G.indepNum = k + b ∧ G.cliqueNum = W ∧
      Fintype.card V = k * W + b ∧ ∀ S, ∃ c : Fin k → ℕ, edgesIn G S = ∑ i, (c i).choose 2 := by
  let V := (Fin k × ULift.{u} (Fin W)) ⊕ ULift.{u} (Fin b)
  let p : V → Fin k ⊕ ULift.{u} (Fin b) := Sum.map Prod.fst id
  let G : SimpleGraph V :=
    { Adj := fun x z => x ≠ z ∧ p x = p z
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let o : ULift.{u} (Fin W) := ⟨⟨0, hW⟩⟩
  have hpq : ∀ i, p (Sum.map (fun i => (i, o)) id i) = i := by rintro (i | i) <;> rfl
  refine ⟨V, inferInstance, G, ?_, ?_, by simp [V], fun S => ?_⟩
  · rw [indepNum_eq G p (Sum.map (fun i => (i, o)) id) (fun x z h e => ⟨e, h⟩) fun i j h => ⟨fun e =>
      h (by rw [← hpq i, e, hpq]), fun e => h (by rw [← hpq i, e.2, hpq])⟩]
    simp
  · rw [← SimpleGraph.indepNum_compl, indepNum_eq Gᶜ (Sum.elim Prod.snd fun _ => o)
      (fun z => Sum.inl (⟨0, hk⟩, z)) (fun x z h e => ⟨e, fun h' => e ?_⟩) fun i j h => ⟨fun e =>
        h (Prod.mk.inj (Sum.inl.inj e)).2, fun e => e.2 ⟨e.1, rfl⟩⟩]
    · simp
    · have h1 : p x = p z := h'.2
      rcases x with ⟨i, x⟩ | x <;> rcases z with ⟨j, z⟩ | z <;> simp_all [p]
  · obtain ⟨c, hc, h1⟩ := parts_edges G p (fun _ _ => Iff.rfl) S
    refine ⟨fun i => c (Sum.inl i), ?_⟩
    rw [hc, Fintype.sum_sum_type]
    refine Nat.add_eq_left.mpr (sum_eq_zero fun i _ => Nat.choose_eq_zero_of_lt
      (Nat.lt_succ_of_le (h1 _ ?_)))
    rintro (⟨i', z⟩ | z) (⟨i'', z'⟩ | z') hx hx' <;> simp_all [p]

theorem pairs_and_points (W b : ℕ) (hW : 1 ≤ W) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V), G.indepNum = 2 + b ∧ G.cliqueNum = W ∧
      Fintype.card V = 2 * W + b ∧ ∀ S, ∃ a j : ℕ, 2 * j ≤ a ∧ edgesIn G S + j = a.choose 2 := by
  let V := (ULift.{u} (Fin W) × Bool) ⊕ ULift.{u} (Fin b)
  let p : V → ULift.{u} (Fin W) ⊕ ULift.{u} (Fin b) := Sum.map Prod.fst id
  let G : SimpleGraph V :=
    { Adj := fun x z => p x ≠ p z ∧ x.isLeft ∧ z.isLeft
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let o : ULift.{u} (Fin W) := ⟨⟨0, hW⟩⟩
  refine ⟨V, inferInstance, G, ?_, ?_, by simp [V, mul_comm], pair_edges_count G Gᶜ
    (fun _ _ => G.compl_adj _ _) p (fun x => x.isLeft) (fun _ _ => Iff.rfl) ?_⟩
  · rw [indepNum_eq G (Sum.map Prod.snd id) (Sum.map (fun s => (o, s)) id)]
    · simp
    · rintro (⟨i, s⟩ | i) (⟨j, t⟩ | j) h e <;> simp_all [G, p]
      exact fun h' => e (by rw [h'])
    · rintro (i | i) (j | j) h <;> simp_all [G, p]
      exacts [fun e => h (Prod.mk.inj (Sum.inl.inj e)).2, fun e => h (Sum.inr.inj e)]
  · rw [← SimpleGraph.indepNum_compl, indepNum_eq Gᶜ (Sum.elim Prod.fst fun _ => o)
      (fun i => Sum.inl (i, true)) (fun x z h e => ⟨e, ?_⟩) fun i j h => ⟨fun e =>
        h (Prod.mk.inj (Sum.inl.inj e)).1, fun e => e.2 ⟨fun h' => h (Sum.inl.inj h'), rfl, rfl⟩⟩]
    · simp
    · rcases x with ⟨i, x⟩ | x <;> rcases z with ⟨j, z⟩ | z <;> simp_all [G, p]
  · rintro (⟨i, s⟩ | i) (⟨j, t⟩ | j) (⟨k, r⟩ | k) <;> simp [p]
    rintro rfl rfl
    cases s <;> cases t <;> cases r <;> simp

end Proof

theorem example_one (y : ℕ) (hy : ¬ ∃ a : ℕ, y = a.choose 2) (A W : ℕ) (hA : 1 ≤ A) (hW : 1 ≤ W) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V), Omits G y ∧ G.indepNum = A ∧
      G.cliqueNum = W ∧ Fintype.card V + 1 = A + W := by
  obtain ⟨V, _, G, h1, h2, h3, h4⟩ := cliques_and_points 1 W (A - 1) hW le_rfl
  refine ⟨V, _, G, fun S hS => hy ?_, by omega, h2, by omega⟩
  obtain ⟨c, hc⟩ := h4 S
  exact ⟨c 0, by rw [← hS, hc, Fin.sum_univ_one]⟩

theorem example_two (y : ℕ) (hy : ¬ ((∃ a b : ℕ, y = a.choose 2 + b.choose 2) ∧
      ∃ a j : ℕ, 2 * j ≤ a ∧ y + j = a.choose 2)) (A W : ℕ) (hA : 2 ≤ A) (hW : 1 ≤ W) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V), Omits G y ∧ G.indepNum = A ∧
      G.cliqueNum = W ∧ Fintype.card V + 2 = A + 2 * W := by
  by_cases h : ∃ a b : ℕ, y = a.choose 2 + b.choose 2
  · obtain ⟨V, _, G, h1, h2, h3, h4⟩ := pairs_and_points W (A - 2) hW
    refine ⟨V, _, G, fun S hS => hy ⟨h, ?_⟩, by omega, h2, by omega⟩
    obtain ⟨a, j, hj, he⟩ := h4 S
    exact ⟨a, j, hj, by rw [← he, hS]⟩
  · obtain ⟨V, _, G, h1, h2, h3, h4⟩ := cliques_and_points 2 W (A - 2) hW (by omega)
    refine ⟨V, _, G, fun S hS => h ?_, by omega, h2, by omega⟩
    obtain ⟨c, hc⟩ := h4 S
    exact ⟨c 0, c 1, by rw [← hS, hc, Fin.sum_univ_two]⟩

theorem coefficient (y : ℕ) : ((∃ C, VertexBound.{u} 0 y C) ↔ ∃ a : ℕ, y = a.choose 2) ∧
    ((∃ C, VertexBound.{u} 1 y C) ↔ (∃ a b : ℕ, y = a.choose 2 + b.choose 2) ∧
      ∃ a j : ℕ, 2 * j ≤ a ∧ y + j = a.choose 2) ∧
    ((∃ C, VertexBound.{u} 2 y C) ↔ ∃ a b c : ℕ, y = a.choose 2 + b.choose 2 + c.choose 2) ∧
    ∀ k ≤ 2, (∃ C, VertexBound.{u} k y C) → VertexBound.{u} k y (2 ^ (15 * y + 27)) := by
  have h0 : (∃ a : ℕ, y = a.choose 2) → VertexBound.{u} 0 y (2 ^ (15 * y + 27)) := fun ⟨a, ha⟩ =>
    vertexBound_of.{u} fun V _ G R s N h _ => by
      have hN := Nat.le_mul_of_pos_left N (show 0 < 2 * s + 2 by omega)
      by_contra hlt
      obtain ⟨A, _, hAc, hA⟩ := h.ram R le_rfl (by omega)
      have h1 := h.small a 0 (by omega) (by omega)
      have h2 : 2 * s ≤ s * s := Nat.mul_le_mul_right s h.two
      obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq (show a ≤ A.card by omega)
      exact h.omits B (by rw [edgesIn_clique (hA.subset hB), hBc, ha])
  have h1 := fun h : (∃ a b : ℕ, y = a.choose 2 + b.choose 2) ∧
      ∃ a j : ℕ, 2 * j ≤ a ∧ y + j = a.choose 2 =>
    vertexBound_of.{u} (k := 1) fun _ _ _ _ _ _ hS _ => hS.bound_one h.1 h.2
  have h2 := fun h : ∃ a b c : ℕ, y = a.choose 2 + b.choose 2 + c.choose 2 =>
    vertexBound_of.{u} (k := 2) fun _ _ _ _ _ _ hS hy => hS.bound_two hy h
  have g0 : (∃ C, VertexBound.{u} 0 y C) → ∃ a : ℕ, y = a.choose 2 := fun ⟨C, hC⟩ => by
    by_contra hy
    obtain ⟨V, _, G, hG, h1, h2, h3⟩ := example_one y hy 1 (C + 2) le_rfl (by omega)
    have := hC V G hG
    omega
  have g1 : (∃ C, VertexBound.{u} 1 y C) → (∃ a b : ℕ, y = a.choose 2 + b.choose 2) ∧
      ∃ a j : ℕ, 2 * j ≤ a ∧ y + j = a.choose 2 := fun ⟨C, hC⟩ => by
    by_contra hy
    obtain ⟨V, _, G, hG, h1, h2, h3⟩ := example_two y hy 2 (C + 3) le_rfl (by omega)
    have := hC V G hG
    omega
  have g2 : (∃ C, VertexBound.{u} 2 y C) →
      ∃ a b c : ℕ, y = a.choose 2 + b.choose 2 + c.choose 2 := fun ⟨C, hC⟩ => by
    by_contra hy
    obtain ⟨V, _, G, h1, h2, h3, h4⟩ := cliques_and_points 3 (C + 4) 0 (by omega) (by omega)
    have := hC V G fun S hS => hy (by
      obtain ⟨c, hc⟩ := h4 S
      exact ⟨c 0, c 1, c 2, by rw [← hS, hc, Fin.sum_univ_three]⟩)
    omega
  refine ⟨⟨g0, fun h => ⟨_, h0 h⟩⟩, ⟨g1, fun h => ⟨_, h1 h⟩⟩, ⟨g2, fun h => ⟨_, h2 h⟩⟩,
    fun k hk hC => ?_⟩
  interval_cases k
  exacts [h0 (g0 hC), h1 (g1 hC), h2 (g2 hC)]

theorem induced_sizes : (∀ y : ℕ, ((∃ C, VertexBound.{u} 0 y C) ↔ ∃ a : ℕ, y = a.choose 2) ∧
      ((∃ C, VertexBound.{u} 1 y C) ↔ (∃ a b : ℕ, y = a.choose 2 + b.choose 2) ∧
        ∃ a j : ℕ, 2 * j ≤ a ∧ y + j = a.choose 2) ∧
      ((∃ C, VertexBound.{u} 2 y C) ↔ ∃ a b c : ℕ, y = a.choose 2 + b.choose 2 + c.choose 2) ∧
      ∀ k ≤ 2, (∃ C, VertexBound.{u} k y C) → VertexBound.{u} k y (2 ^ (15 * y + 27))) ∧
    (∀ y : ℕ, (¬ ∃ a : ℕ, y = a.choose 2) → ∀ A W : ℕ, 1 ≤ A → 1 ≤ W →
      ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V), Omits G y ∧ G.indepNum = A ∧
        G.cliqueNum = W ∧ Fintype.card V + 1 = A + W) ∧
    (∀ y : ℕ, (¬ ((∃ a b : ℕ, y = a.choose 2 + b.choose 2) ∧
        ∃ a j : ℕ, 2 * j ≤ a ∧ y + j = a.choose 2)) → ∀ A W : ℕ, 2 ≤ A → 1 ≤ W →
      ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V), Omits G y ∧ G.indepNum = A ∧
        G.cliqueNum = W ∧ Fintype.card V + 2 = A + 2 * W) ∧
    (∀ m : ℕ, (∀ y ≤ m, ∃ a b c : ℕ, y = a.choose 2 + b.choose 2 + c.choose 2) →
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        3 * max G.indepNum G.cliqueNum + 2 ^ (15 * m + 27) < Fintype.card V →
          ∀ y ≤ m, ∃ S : Finset V, edgesIn G S = y) ∧
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      2 * max G.indepNum G.cliqueNum + 2 ^ 87 < Fintype.card V →
        ∀ y ≤ 4, ∃ S : Finset V, edgesIn G S = y) ∧
    ∀ q : ℕ, 2 ≤ q → ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V), G.indepNum = q ∧
      G.cliqueNum = q ∧ Fintype.card V + 2 = 3 * q ∧ Omits G 5 := by
  refine ⟨coefficient, example_one, example_two, fun m hm V _ G hG y hy => ?_,
    fun V _ G hG y hy => ?_, fun q hq => ?_⟩
  · by_contra hno
    have h1 := (coefficient.{u} y).2.2.2 2 le_rfl ((coefficient.{u} y).2.2.1.mpr (hm y hy)) V G
      fun S hS => hno ⟨S, hS⟩
    have h2 : 2 ^ (15 * y + 27) ≤ 2 ^ (15 * m + 27) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · by_contra hno
    have h1 := (coefficient.{u} y).2.2.2 1 (by omega) ((coefficient.{u} y).2.1.mpr (by
      interval_cases y
      exacts [⟨⟨0, 0, rfl⟩, 0, 0, le_rfl, rfl⟩, ⟨⟨2, 0, rfl⟩, 2, 0, by omega, rfl⟩,
        ⟨⟨2, 2, rfl⟩, 3, 1, by omega, rfl⟩, ⟨⟨3, 0, rfl⟩, 3, 0, by omega, rfl⟩,
        ⟨⟨3, 2, rfl⟩, 4, 2, by omega, rfl⟩])) V G fun S hS => hno ⟨S, hS⟩
    have h2 : 2 ^ (15 * y + 27) ≤ 2 ^ 87 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · obtain ⟨V, _, G, h1, h2, h3, h4⟩ := example_two 5 (fun ⟨⟨a, b, h⟩, _⟩ => by
      have ha := le_choose_two a
      have hb := le_choose_two b
      have h1 : a ≤ 6 := by omega
      have h2 : b ≤ 6 := by omega
      interval_cases a <;> interval_cases b <;> simp [Nat.choose] at h) q q hq (by omega)
    exact ⟨V, _, G, h2, h3, by omega, h1⟩

end Erdos88.InducedSizes
