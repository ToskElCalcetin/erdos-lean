import Mathlib

open Cardinal SimpleGraph

namespace Erdos62.BipartitePlusEdge

noncomputable def chromaticCardinal {V : Type} (G : SimpleGraph V) : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ C : Type, #C = κ ∧ Nonempty (G.Coloring C)}

namespace ScottBrown

open Finset
open scoped Classical

lemma chromaticCardinal_eq {V K : Type} {G : SimpleGraph V} (c : G.Coloring K)
    (hK : #K = ℵ_ 1) (hno : G.Coloring ℕ → False) : chromaticCardinal G = ℵ_ 1 := by
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨K, hK, ⟨c⟩⟩) (not_lt.mp fun h => ?_)
  have hs : {κ : Cardinal.{0} | ∃ C : Type, #C = κ ∧ Nonempty (G.Coloring C)}.Nonempty :=
    ⟨#K, K, rfl, ⟨c⟩⟩
  obtain ⟨C, he, ⟨d⟩⟩ := csInf_mem hs
  have hl : #C < ℵ_ 1 := by
    rw [he]
    exact h
  have hl' : #C ≤ #ℕ := by
    rw [mk_nat]
    exact lt_aleph_one_iff.mp hl
  obtain ⟨f⟩ := hl'
  exact hno (Coloring.mk (fun u => f (d u)) fun h => f.injective.ne (d.valid h))

lemma split {W X : Type} (S T : Finset W) (f k : W → X) {m : ℕ}
    (hm : 0 < m) (hS : 3 * m ≤ S.card) (hT : 2 * m ≤ T.card) :
    (∃ x, m ≤ (S.filter fun v => f v = x).card ∧ m ≤ (T.filter fun v => k v = x).card) ∨
    ∃ U ⊆ S, ∃ R ⊆ T, m ≤ U.card ∧ m ≤ R.card ∧ ∀ u ∈ U, ∀ v ∈ R, f u ≠ k v := by
  let part (A : Finset X) := S.filter fun x => f x ∈ A
  have hex : ∃ n, ∃ A : Finset X, A.card = n ∧ m ≤ (part A).card := by
    have h : part (S.image f) = S :=
      Finset.Subset.antisymm (filter_subset _ _) fun x hx =>
        mem_filter.mpr ⟨hx, mem_image_of_mem f hx⟩
    exact ⟨_, S.image f, rfl, by rw [h]; omega⟩
  obtain ⟨A, hA, ha⟩ := Nat.find_spec hex
  have hmin (B : Finset X) (hB : B.card < A.card) : (part B).card < m := by
    exact lt_of_not_ge fun h => Nat.find_min hex (hB.trans_eq hA) ⟨B, rfl, h⟩
  have hcount := card_filter_add_card_filter_not (s := T) (fun y => k y ∈ A)
  have hcount' := card_filter_add_card_filter_not (s := S) (fun x => f x ∈ A)
  by_cases h1 : m ≤ (T.filter fun y => k y ∉ A).card
  · refine Or.inr ⟨part A, filter_subset _ _, T.filter (fun y => k y ∉ A), filter_subset _ _,
      ha, h1, ?_⟩
    intro z hz w hw e
    exact (mem_filter.mp hw).2 (e ▸ (mem_filter.mp hz).2)
  by_cases h2 : m ≤ (S.filter fun x => f x ∉ A).card
  · refine Or.inr ⟨S.filter (fun x => f x ∉ A), filter_subset _ _,
      T.filter (fun y => k y ∈ A), filter_subset _ _, h2, by omega, ?_⟩
    intro z hz w hw e
    exact (mem_filter.mp hz).2 (e.symm ▸ (mem_filter.mp hw).2)
  have hlarge : 2 * m < (part A).card := by
    unfold part
    omega
  obtain ⟨x, hx⟩ := card_pos.mp (hm.trans_le ha)
  have haA : f x ∈ A := (mem_filter.mp hx).2
  have hsmall := hmin (A.erase (f x)) (by
    rw [card_erase_of_mem haA]
    have hpos : 0 < A.card := card_pos.mpr ⟨_, haA⟩
    omega)
  have hsub : part A ⊆ (S.filter fun z => f z = f x) ∪ part (A.erase (f x)) := by
    intro z hz
    obtain ⟨h3, h4⟩ := mem_filter.mp hz
    by_cases e : f z = f x
    · exact mem_union_left _ (mem_filter.mpr ⟨h3, e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h3, mem_erase.mpr ⟨e, h4⟩⟩)
  have hu : m ≤ (S.filter fun z => f z = f x).card := by
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  have hcount2 := card_filter_add_card_filter_not (s := T) (fun y => k y = f x)
  by_cases h : m ≤ (T.filter fun y => k y = f x).card
  · exact Or.inl ⟨f x, hu, h⟩
  · refine Or.inr ⟨_, filter_subset _ _, T.filter (fun y => ¬ k y = f x), filter_subset _ _,
      hu, by omega, ?_⟩
    intro z hz w hw e
    exact (mem_filter.mp hw).2 (e.symm.trans (mem_filter.mp hz).2)

variable {V I : Type} [Fintype V]

def Full (G : SimpleGraph V) (p : V → I) (b : ℕ) : Prop :=
  ∀ s t : Finset V, b ≤ s.card → b ≤ t.card →
    (∀ x ∈ s, ∀ y ∈ t, p x ≠ p y) → ∃ x ∈ s, ∃ y ∈ t, G.Adj x y

noncomputable def nearSet (G : SimpleGraph V) (x : V) : Finset V := univ.filter (G.Adj x)

@[simp] lemma in_near {G : SimpleGraph V} {x y : V} :
    y ∈ nearSet G x ↔ G.Adj x y := by simp [nearSet]

noncomputable def reach (G : SimpleGraph V) : ℕ → V → Finset V
  | 0, x => {x}
  | n + 1, x => (insert x (nearSet G x)).biUnion (reach G n)

lemma reach_bound (G : SimpleGraph V) {D : ℕ} (hd : ∀ u, (nearSet G u).card ≤ D)
    (n : ℕ) (x : V) : (reach G n x).card ≤ (D+1)^n := by
  induction n generalizing x with
  | zero => simp [reach]
  | succ n ih =>
    rw [reach]
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _y ∈ insert x (nearSet G x), (D+1)^n := sum_le_sum fun y _ => ih y
      _ = (insert x (nearSet G x)).card * (D+1)^n := by simp
      _ ≤ (D+1)^(n+1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (Nat.succ_le_succ (hd x)))

lemma self_reach (G : SimpleGraph V) (n : ℕ) (x : V) : x ∈ reach G n x := by
  induction n with
  | zero => simp [reach]
  | succ n ih => rw [reach]; exact mem_biUnion.mpr ⟨x, mem_insert_self _ _, ih⟩

lemma walk_reach {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (n : ℕ) (h : p.length ≤ n) : v ∈ reach G n u := by
  induction p generalizing n with
  | nil => exact self_reach _ _ _
  | @cons a b c hab q ih =>
    rw [Walk.length_cons] at h
    cases n with
    | zero => omega
    | succ n =>
      rw [reach]
      exact mem_biUnion.mpr ⟨b, mem_insert_of_mem (in_near.mpr hab), ih n (by omega)⟩

def Clean (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ (x : V) (p : G.Walk x x), p.edges.Nodup → 0 < p.length → g ≤ p.length

def link (G : SimpleGraph V) (x y : V) (h : x ≠ y) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)
  symm := ⟨by
    intro u v e
    rcases e with e | ⟨e,f⟩ | ⟨e,f⟩
    exacts [.inl e.symm, .inr (.inr ⟨f,e⟩), .inr (.inl ⟨f,e⟩)]⟩
  loopless := ⟨by
    intro u e
    rcases e with e | ⟨e,f⟩ | ⟨e,f⟩
    exacts [e.ne rfl, h (e.symm.trans f), h (f.symm.trans e)]⟩

variable {G : SimpleGraph V} {x y : V}

omit [Fintype V] in
lemma old_walk (h : x ≠ y) {u v : V} (p : (link G x y h).Walk u v)
    (hn : s(x,y) ∉ p.edges) : ∃ q : G.Walk u v, q.edges = p.edges ∧ q.length = p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | @cons a b c e p ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at hn
    obtain ⟨q, he, hl⟩ := ih hn.2
    have e' : G.Adj a b := by
      rcases e with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact e
      · exact (hn.1 rfl).elim
      · exact (hn.1 (Sym2.eq_iff.mpr (.inr ⟨rfl, rfl⟩))).elim
    exact ⟨q.cons e', by rw [Walk.edges_cons, Walk.edges_cons, he],
      by rw [Walk.length_cons, Walk.length_cons, hl]⟩

omit [Fintype V] in
lemma split_walk (h : x ≠ y) {u v : V} (p : (link G x y h).Walk u v)
    (hd : p.edges.Nodup) (hm : s(x,y) ∈ p.edges) :
    ∃ a b : V, s(x,y) = s(a,b) ∧ ∃ (q : G.Walk u a) (r : G.Walk b v),
      q.length + r.length < p.length := by
  induction p with
  | nil => simp at hm
  | @cons a b c e p ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hd
    rw [Walk.edges_cons, List.mem_cons] at hm
    rw [Walk.length_cons]
    rcases hm with he | he
    · obtain ⟨r, _, hl⟩ := old_walk h p (by rw [he]; exact hd.1)
      exact ⟨a, b, he, .nil, r, by simp [hl]⟩
    · have e' : G.Adj a b := by
        rcases e with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact e
        · exact (hd.1 he).elim
        · exact (hd.1 (by rw [Sym2.eq_swap]; exact he)).elim
      obtain ⟨a', b', heq, q, r, hl⟩ := ih hd.2 he
      exact ⟨a', b', heq, q.cons e', r, by rw [Walk.length_cons]; omega⟩

lemma clean_link {g : ℕ} (hc : Clean G g) (h : x ≠ y) (hf : y ∉ reach G g x) :
    Clean (link G x y h) g := by
  intro u p hd hp
  by_cases hm : s(x,y) ∈ p.edges
  · obtain ⟨a,b,he,q,r,hl⟩ := split_walk h p hd hm
    by_contra! hshort
    have hs : (r.append q).length ≤ g := by rw [Walk.length_append]; omega
    apply hf
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact walk_reach (r.append q).reverse g (by rw [Walk.length_reverse]; exact hs)
    · exact walk_reach (r.append q) g hs
  · obtain ⟨q, he, hl⟩ := old_walk h p hm
    rw [← hl] at hp ⊢
    exact hc u q (he.symm ▸ hd) hp

noncomputable def charge (G : SimpleGraph V) : ℕ := ∑ x, (nearSet G x).card

lemma cost_link (h : x ≠ y) (G : SimpleGraph V) (v : V) :
    (nearSet (link G x y h) v).card ≤
      (nearSet G v).card + (if v = x then 1 else 0) + (if v = y then 1 else 0) := by
  let N := nearSet (link G x y h) v
  by_cases hx : v = x
  · have hy : v ≠ y := fun e => h (hx.symm.trans e)
    have hi : N ⊆ insert y (nearSet G v) := by
      intro u hu
      rcases in_near.mp hu with e | ⟨_,rfl⟩ | ⟨e,_⟩
      · exact mem_insert_of_mem (in_near.mpr e)
      · exact mem_insert_self _ _
      · exact (hy e).elim
    rw [ite_eq_left hx, ite_eq_right hy, add_zero]
    exact (card_le_card hi).trans (card_insert_le _ _)
  · rw [ite_eq_right hx, add_zero]
    by_cases hy : v = y
    · have hi : N ⊆ insert x (nearSet G v) := by
        intro u hu
        rcases in_near.mp hu with e | ⟨e,_⟩ | ⟨_,rfl⟩
        · exact mem_insert_of_mem (in_near.mpr e)
        · exact (hx e).elim
        · exact mem_insert_self _ _
      rw [ite_eq_left hy]
      exact (card_le_card hi).trans (card_insert_le _ _)
    · rw [ite_eq_right hy, add_zero]
      apply card_le_card
      intro u hu
      rcases in_near.mp hu with e | ⟨e,_⟩ | ⟨e,_⟩
      exacts [in_near.mpr e, (hx e).elim, (hy e).elim]

lemma charge_link (h : x ≠ y) (G : SimpleGraph V) :
    charge (link G x y h) ≤ charge G + 2 := by
  unfold charge
  refine (Finset.sum_le_sum (s := univ) (fun v _ => cost_link h G v)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp [add_assoc]

noncomputable def light (G : SimpleGraph V) (D : ℕ) (s : Finset V) : Finset V :=
  s.filter fun x => (nearSet G x).card < D

lemma many_light {D m : ℕ} (hd : 0 < D) (hc : charge G ≤ m * D)
    {s : Finset V} (hs : 4*m ≤ s.card) : 3*m ≤ (light G D s).card := by
  let H := s.filter fun x => ¬ (nearSet G x).card < D
  have h : H.card * D ≤ m * D := calc
    _ = ∑ _x ∈ H, D := by simp
    _ ≤ ∑ x ∈ H, (nearSet G x).card := sum_le_sum fun x hx =>
      le_of_not_gt (mem_filter.mp hx).2
    _ ≤ charge G := sum_le_sum_of_subset (subset_univ _)
    _ ≤ _ := hc
  have hh : H.card ≤ m := Nat.le_of_mul_le_mul_right h hd
  have he : (light G D s).card + H.card = s.card :=
    card_filter_add_card_filter_not (s := s) _
  omega

abbrev Box (V : Type) := Finset V × Finset V

def Hole (p : V → I) (m : ℕ) (G : SimpleGraph V) (r : Box V) : Prop :=
  4*m ≤ r.1.card ∧ 4*m ≤ r.2.card ∧
  (∀ u ∈ r.1, ∀ v ∈ r.2, p u ≠ p v) ∧
  (∀ u ∈ r.1, ∀ v ∈ r.2, ¬ G.Adj u v)

noncomputable def holes (p : V → I) (m : ℕ) (G : SimpleGraph V) : Finset (Box V) :=
  univ.filter (Hole p m G)

def Legal (p : V → I) (D g : ℕ) (G : SimpleGraph V) (u v : V) : Prop :=
  p u ≠ p v ∧ (nearSet G u).card < D ∧ (nearSet G v).card < D ∧ v ∉ reach G g u

noncomputable def score (p : V → I) (D g : ℕ) (G : SimpleGraph V) (u v : V) (r : Box V) : ℕ :=
  if Legal p D g G u v ∧ u ∈ r.1 ∧ v ∈ r.2 then 1 else 0

lemma supply {D g m : ℕ} {p : V → I} {r : Box V} (hr : Hole p m G r)
    (hd : 0 < D) (hh : (D+1)^g ≤ m)
    (hdeg : ∀ x, (nearSet G x).card ≤ D) (hc : charge G ≤ m*D) :
    m*m ≤ ∑ u, ∑ v, score p D g G u v r := by
  let A := light G D r.1
  let B := light G D r.2
  have ha : 3*m ≤ A.card := many_light hd hc hr.1
  have hb : 3*m ≤ B.card := many_light hd hc hr.2.1
  calc
    _ ≤ A.card * m := Nat.mul_le_mul_right m (by omega)
    _ = ∑ _u ∈ A, m := by simp
    _ ≤ ∑ u ∈ A, ∑ v, score p D g G u v r := by
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨hu1,hu2⟩ := mem_filter.mp hu
      let C := B \ reach G g u
      have hsize : m ≤ C.card := by
        have h₁ := (reach_bound G hdeg g u).trans hh
        have h₂ : (B ∩ reach G g u).card ≤ (reach G g u).card :=
          card_le_card inter_subset_right
        have h₃ : C.card + (B ∩ reach G g u).card = B.card :=
          card_sdiff_add_card_inter _ _
        omega
      calc
        _ ≤ C.card := hsize
        _ = ∑ _v ∈ C, (1 : ℕ) := by simp
        _ ≤ ∑ v ∈ C, score p D g G u v r := by
          apply Finset.sum_le_sum
          intro v hv
          obtain ⟨hv0,hfar⟩ := mem_sdiff.mp hv
          obtain ⟨hv1,hv2⟩ := mem_filter.mp hv0
          have hl : Legal p D g G u v := ⟨hr.2.2.1 u hu1 v hv1, hu2, hv2, hfar⟩
          simp [score, hl, hu1, hv1]
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

lemma average_pair [Nonempty V] (R : Finset (Box V)) (w : V → V → Box V → ℕ)
    {K m : ℕ} (hm : 0 < m) (hN : Fintype.card V * Fintype.card V = K * (m*m))
    (h : ∀ r ∈ R, m*m ≤ ∑ u, ∑ v, w u v r) :
    ∃ u v, R.card ≤ K * ∑ r ∈ R, w u v r := by
  let f (z : V × V) := ∑ r ∈ R, w z.1 z.2 r
  obtain ⟨⟨x,y⟩, -, hmax⟩ := exists_max_image univ f univ_nonempty
  refine ⟨x, y, Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos hm hm)⟩
  calc
    R.card * (m*m) = ∑ _r ∈ R, m*m := by simp
    _ ≤ ∑ r ∈ R, ∑ u, ∑ v, w u v r := sum_le_sum h
    _ = ∑ u, ∑ v, ∑ r ∈ R, w u v r := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _u : V, ∑ _v : V, f (x,y) :=
      sum_le_sum fun u _ => sum_le_sum fun v _ => hmax (u,v) (mem_univ _)
    _ = (Fintype.card V * Fintype.card V) * f (x,y) := by simp [mul_assoc]
    _ = _ := by rw [hN]; change K * (m*m) * f (x,y) = K * f (x,y) * (m*m); ac_rfl

lemma fewer {p : V → I} {m D g K : ℕ} (h : x ≠ y)
    (hscore : (holes p m G).card ≤ K * ∑ r ∈ holes p m G, score p D g G x y r) :
    (K+1) * (holes p m (link G x y h)).card ≤ K * (holes p m G).card := by
  let R := holes p m G
  let R' := holes p m (link G x y h)
  let P (r : Box V) := Legal p D g G x y ∧ x ∈ r.1 ∧ y ∈ r.2
  have hsub : R' ⊆ R.filter (fun r => ¬ P r) := by
    intro r hr
    obtain ⟨ha,hb,he,hn⟩ := (mem_filter.mp hr).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ha, hb, he,
      fun u hu v hv e => hn u hu v hv (.inl e)⟩, ?_⟩
    rintro ⟨-,hx,hy⟩
    exact hn x hx y hy (.inr (.inl ⟨rfl,rfl⟩))
  have he : (∑ r ∈ R, score p D g G x y r) = (R.filter P).card := by
    unfold score
    change (∑ r ∈ R, if P r then 1 else 0) = _
    rw [← sum_filter]
    simp
  change R.card ≤ K * ∑ r ∈ R, score p D g G x y r at hscore
  rw [he] at hscore
  have hsum := card_filter_add_card_filter_not (s := R) P
  have h' := card_le_card hsub
  have hle : R'.card + (R.filter P).card ≤ R.card := by omega
  have hh := Nat.mul_le_mul_left K hle
  rw [Nat.mul_add] at hh
  change (K+1) * R'.card ≤ K * R.card
  rw [Nat.add_mul, one_mul]
  omega

def Good (p : V → I) (D g : ℕ) (G : SimpleGraph V) : Prop :=
  Clean G g ∧ (∀ v, (nearSet G v).card ≤ D) ∧ (∀ u v, G.Adj u v → p u ≠ p v)

lemma grow [Nonempty V] {D g m K : ℕ} {p : V → I}
    (hm : 0 < m) (hd : 0 < D) (hh : (D+1)^g ≤ m)
    (hN : Fintype.card V * Fintype.card V = K * (m*m))
    (hg : Good p D g G) (hc : charge G ≤ m * D) :
    ∃ H, Good p D g H ∧ charge H ≤ charge G + 2 ∧
      (K+1) * (holes p m H).card ≤ K * (holes p m G).card := by
  by_cases hzero : (holes p m G).card = 0
  · exact ⟨G, hg, by omega, by simp [hzero]⟩
  obtain ⟨u, v, hw⟩ := average_pair (holes p m G) (score p D g G) hm hN
    (fun _ hr => supply (mem_filter.mp hr).2 hd hh hg.2.1 hc)
  have hl : Legal p D g G u v := by
    by_contra h
    have hz : (∑ r ∈ holes p m G, score p D g G u v r) = 0 := by simp [score, h]
    rw [hz, mul_zero] at hw
    omega
  have h : u ≠ v := fun e => hl.1 (congrArg p e)
  refine ⟨link G u v h, ⟨clean_link hg.1 h hl.2.2.2, ?_, ?_⟩, charge_link h G,
    fewer h hw⟩
  · intro z
    refine (cost_link h G z).trans ?_
    by_cases e : z = u
    · subst z
      rw [ite_eq_left rfl, ite_eq_right h]
      have := hl.2.1
      omega
    rw [ite_eq_right e]
    by_cases f : z = v
    · subst z
      rw [ite_eq_left rfl]
      have := hl.2.2.1
      omega
    rw [ite_eq_right f, add_zero, add_zero]
    exact hg.2.1 z
  · intro a b e
    rcases e with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    exacts [hg.2.2 _ _ e, hl.1, hl.1.symm]

lemma stages [Nonempty V] (p : V → I) {D g m K : ℕ}
    (hm : 0 < m) (hd : 0 < D) (hh : (D+1)^g ≤ m)
    (hN : Fintype.card V * Fintype.card V = K * (m*m))
    (t : ℕ) (ht : 2*t ≤ m*D) :
    ∃ G, Good p D g G ∧ charge G ≤ 2*t ∧
      (K+1)^t * (holes p m G).card ≤ K^t * 2^(2*Fintype.card V) := by
  induction t with
  | zero =>
    refine ⟨⊥, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro v w _ hw
      cases w with
      | nil => simp at hw
      | cons e _ => exact False.elim e
    · simp [nearSet]
    · simp
    · simp [charge, nearSet]
    · have h0 := card_le_univ (holes p m (⊥ : SimpleGraph V))
      simpa [Box, Fintype.card_finset, two_mul, pow_add] using h0
  | succ t ih =>
    obtain ⟨G,hg,hc,hb⟩ := ih (by omega)
    obtain ⟨H,hH,hhc,hstep⟩ := grow hm hd hh hN hg (by omega)
    refine ⟨H,hH,by omega,?_⟩
    calc
      _ = (K+1)^t * ((K+1) * (holes p m H).card) := by rw [pow_succ, mul_assoc]
      _ ≤ (K+1)^t * (K * (holes p m G).card) := Nat.mul_le_mul_left _ hstep
      _ = K * ((K+1)^t * (holes p m G).card) := by ac_rfl
      _ ≤ K * (K^t * 2^(2*Fintype.card V)) := Nat.mul_le_mul_left _ hb
      _ = _ := by rw [pow_succ' K, mul_assoc]

lemma doubling {K : ℕ} (hk : 0 < K) : 2 * K^K ≤ (K+1)^K := by
  have aux (i : ℕ) : (K+i) * K^i ≤ K * (K+1)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        _ = ((K+i+1) * K) * K^i := by rw [pow_succ]; ring
        _ ≤ ((K+i) * (K+1)) * K^i := Nat.mul_le_mul_right _ (by nlinarith)
        _ = ((K+i) * K^i) * (K+1) := by ac_rfl
        _ ≤ K * (K+1)^i * (K+1) := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [pow_succ, mul_assoc]
  refine Nat.le_of_mul_le_mul_right ?_ hk
  calc
    _ = (K+K) * K^K := by ring
    _ ≤ K * (K+1)^K := aux K
    _ = _ := mul_comm _ _

lemma exhausted {K H n : ℕ} (hk : 0 < K)
    (h : (K+1)^(K*(n+1)) * H ≤ K^(K*(n+1)) * 2^n) : H = 0 := by
  by_contra hn
  have hl : K^(K*(n+1)) * 2^n < (K+1)^(K*(n+1)) := calc
    _ < K^(K*(n+1)) * 2^(n+1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self n))
        (by positivity)
    _ = (2 * K^K)^(n+1) := by rw [mul_pow, ← pow_mul, mul_comm]
    _ ≤ _ := by rw [pow_mul (K+1)]; exact Nat.pow_le_pow_left (doubling hk) _
  exact hl.not_ge ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)).trans h)

lemma construct [Nonempty V] (p : V → I) {L m g : ℕ}
    (hL : 0 < L) (hN : Fintype.card V = L*m)
    (hm : (2*(L*L)*(2*L+1)+1)^g ≤ m) :
    ∃ G, Clean G g ∧ (∀ v, (nearSet G v).card ≤ 2*(L*L)*(2*L+1)) ∧
      (∀ u v, G.Adj u v → p u ≠ p v) ∧ Full G p (4*m) := by
  let K := L*L
  let D := 2*K*(2*L+1)
  have hk : 0 < K := Nat.mul_pos hL hL
  have hd : 0 < D := by unfold D; positivity
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hsize : Fintype.card V * Fintype.card V = K * (m*m) := by
    rw [hN]; unfold K; ac_rfl
  have ht : 2*(K*(2*Fintype.card V+1)) ≤ m*D := by
    rw [hN]
    calc
      _ ≤ 2*(K*(2*(L*m)+m)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by unfold D; ring
  obtain ⟨G, hg, -, h⟩ := stages p hm' hd (show (D+1)^g ≤ m from hm) hsize _ ht
  have he : holes p m G = ∅ := card_eq_zero.mp (exhausted hk h)
  refine ⟨G, hg.1, hg.2.1, hg.2.2, ?_⟩
  intro s t hs ht' hp
  by_contra hno
  have hmem : (s,t) ∈ holes p m G :=
    mem_filter.mpr ⟨mem_univ _, hs, ht', hp, fun u hu v hv e => hno ⟨u,hu,v,hv,e⟩⟩
  rw [he] at hmem
  simp at hmem

omit [Fintype V] in
lemma girth_of_clean {g : ℕ} (hc : Clean G g) (hn : ¬ G.Colorable 2) : g ≤ G.girth := by
  obtain ⟨x, q, hq, h⟩ := G.exists_girth_eq_length.mpr fun ha => hn ha.isBipartite
  rw [h]
  have hd := hq.isTrail
  rw [Walk.isTrail_def] at hd
  exact hc x q hd (by have := hq.three_le_length; omega)

end ScottBrown

section Host

variable {J K : Type} [LinearOrder J] [WellFoundedLT J]

open scoped Classical in
lemma diagonal [Nonempty K] (A : (J → K) → J) :
    ∃ y : J → K, ∀ v : K, ∃ x : J → K, A x = A y ∧ (∀ j < A y, x j = y j) ∧ x (A y) = v := by
  have wf : WellFounded ((· < ·) : J → J → Prop) := wellFounded_lt
  let F : ∀ i : J, (∀ j, j < i → K) → K := fun i f =>
    if h : ∃ v, ∀ x : J → K, A x = i → (∀ j (hj : j < i), x j = f j hj) → x i ≠ v then h.choose
    else Classical.arbitrary K
  let y : J → K := wf.fix F
  have hy : ∀ i, y i = F i (fun j _ => y j) := fun i => wf.fix_eq F i
  refine ⟨y, ?_⟩
  by_contra! hcon
  obtain ⟨v, hv⟩ := hcon
  have hex : ∃ v, ∀ x : J → K, A x = A y → (∀ j (_ : j < A y), x j = y j) → x (A y) ≠ v := ⟨v, hv⟩
  have h2 : F (A y) (fun j _ => y j) = hex.choose := dite_eq_left hex
  exact hex.choose_spec y rfl (fun _ _ => rfl) ((hy (A y)).trans h2)

noncomputable def firstDiff (x y : J → K) (h : x ≠ y) : J :=
  (wellFounded_lt (α := J)).min {i | x i ≠ y i} (Function.ne_iff.mp h)

lemma firstDiff_eq {x y : J → K} (h : x ≠ y) {i : J} (hi : x i ≠ y i)
    (hlt : ∀ j < i, x j = y j) : firstDiff x y h = i := by
  have h1 : x (firstDiff x y h) ≠ y (firstDiff x y h) :=
    (wellFounded_lt (α := J)).min_mem {i | x i ≠ y i} (Function.ne_iff.mp h)
  have h2 : ¬ i < firstDiff x y h :=
    (wellFounded_lt (α := J)).not_lt_min {i | x i ≠ y i} hi
  rcases lt_trichotomy (firstDiff x y h) i with h3 | h3 | h3
  · exact (h1 (hlt _ h3)).elim
  · exact h3
  · exact (h2 h3).elim

abbrev Arc (J K : Type) := {e : (J → K) × (J → K) // e.1 ≠ e.2}

noncomputable def tag (e : Arc J K) : K := e.1.1 (firstDiff e.1.1 e.1.2 e.2)

variable (J K) in
def host : SimpleGraph (Arc J K) where
  Adj e f := tag e ≠ tag f ∧ (e.1.2 = f.1.1 ∨ f.1.2 = e.1.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma host_no_nat [Uncountable K] (φ : Set ℕ → J) (hφ : Function.Injective φ)
    (c : (host J K).Coloring ℕ) : False := by
  have hK : Nonempty K := inferInstance
  let A : (J → K) → J := fun x => φ {n | ∃ z, ∃ h : x ≠ z, c ⟨(x, z), h⟩ = n}
  obtain ⟨y, hy⟩ := diagonal A
  have key : ∀ v : {v : K // v ≠ y (A y)}, ∃ n : ℕ, (∃ z, ∃ h : y ≠ z, c ⟨(y, z), h⟩ = n) ∧
      ∀ z, ∀ h : y ≠ z, c ⟨(y, z), h⟩ = n → tag ⟨(y, z), h⟩ = v.1 := by
    rintro ⟨v, hv⟩
    obtain ⟨x, hx, hlt, hxv⟩ := hy v
    have hne : x (A y) ≠ y (A y) := hxv ▸ hv
    have hxy : x ≠ y := fun e => hne (congrFun e _)
    have htag : tag (⟨(x, y), hxy⟩ : Arc J K) = v := by
      unfold tag
      rw [firstDiff_eq hxy hne hlt]
      exact hxv
    have hset := hφ hx
    have hmem : c ⟨(x, y), hxy⟩ ∈ {n | ∃ z, ∃ h : x ≠ z, c ⟨(x, z), h⟩ = n} := ⟨y, hxy, rfl⟩
    rw [hset] at hmem
    refine ⟨c ⟨(x, y), hxy⟩, hmem, fun z h hz => ?_⟩
    by_contra hn
    refine c.valid (show (host J K).Adj ⟨(x, y), hxy⟩ ⟨(y, z), h⟩ from ⟨?_, Or.inl rfl⟩) hz.symm
    rw [htag]
    exact fun e => hn e.symm
  choose f hf1 hf2 using key
  have hf : Function.Injective f := by
    intro v w hvw
    obtain ⟨z, h, hz⟩ := hf1 v
    exact Subtype.ext ((hf2 v z h hz).symm.trans (hf2 w z h (hz.trans hvw)))
  have h1 : Set.Countable {v : K | v ≠ y (A y)} := hf.countable
  have h2 : (Set.univ : Set K).Countable :=
    (h1.insert (y (A y))).mono fun v _ => by
      by_cases h : v = y (A y)
      · exact Or.inl h
      · exact Or.inr h
  exact not_countable (Set.countable_univ_iff.mp h2)

lemma host_chromatic (hK : #K = ℵ_ 1) (φ : Set ℕ → J) (hφ : Function.Injective φ) :
    chromaticCardinal (host J K) = ℵ_ 1 := by
  have hun : Uncountable K := by
    rw [← aleph0_lt_mk_iff, hK]
    exact aleph0_lt_aleph_one
  exact ScottBrown.chromaticCardinal_eq (Coloring.mk tag fun h => h.1) hK (host_no_nat φ hφ)

end Host

section Finite

open Finset
open scoped Classical

variable {W X : Type}

structure ArcRep (H : SimpleGraph W) (a d : W → X) : Prop where
  ne : ∀ v, a v ≠ d v
  inj : ∀ u v, a u = a v → d u = d v → u = v
  adj : ∀ u v, H.Adj u v → d u = a v ∨ d v = a u

lemma ArcRep.swap {H : SimpleGraph W} {a d : W → X} (r : ArcRep H a d) : ArcRep H d a where
  ne v := (r.ne v).symm
  inj u v h1 h2 := r.inj u v h2 h1
  adj u v h := by
    rcases r.adj u v h with e | e
    · exact Or.inr e.symm
    · exact Or.inl e.symm

lemma ArcRep.mono {H B : SimpleGraph W} {a d : W → X} (r : ArcRep H a d) (h : B ≤ H) : ArcRep B a d where
  ne := r.ne
  inj := r.inj
  adj u v e := r.adj u v (h e)

structure Parts (B : SimpleGraph W) (P Q : Finset W) (b : ℕ) : Prop where
  pos : 0 < b
  cover : ∀ v, v ∈ P ∨ v ∈ Q
  adj : ∀ u v, B.Adj u v → (u ∈ P ∧ v ∈ Q) ∨ (u ∈ Q ∧ v ∈ P)
  disj : ∀ v, v ∈ P → v ∈ Q → False
  cardP : 18 * b ≤ P.card
  cardQ : 18 * b ≤ Q.card
  full : ∀ s ⊆ P, ∀ t ⊆ Q, b ≤ s.card → b ≤ t.card → ∃ x ∈ s, ∃ y ∈ t, B.Adj x y

lemma Parts.symm {B : SimpleGraph W} {P Q : Finset W} {b : ℕ} (h : Parts B P Q b) :
    Parts B Q P b where
  pos := h.pos
  cover v := (h.cover v).symm
  adj u v e := (h.adj u v e).symm
  disj v h1 h2 := h.disj v h2 h1
  cardP := h.cardQ
  cardQ := h.cardP
  full s hs t ht h1 h2 := by
    obtain ⟨x, hx, y, hy, e⟩ := h.full t ht s hs h2 h1
    exact ⟨y, hy, x, hx, e.symm⟩

def Closed (B : SimpleGraph W) (E : Finset W) : Prop :=
  ∀ v ∈ E, ∀ u w, B.Adj v u → B.Adj v w → u ∉ E → w ∉ E → u = w

def Slight (P Q : Finset W) (b : ℕ) (E : Finset W) : Prop :=
  (E ∩ P).card < 2 * b ∧ (E ∩ Q).card < 2 * b

lemma Closed.union {B : SimpleGraph W} {E F : Finset W} (hE : Closed B E) (hF : Closed B F) :
    Closed B (E ∪ F) := by
  intro v hv u w hu hw hu' hw'
  rw [mem_union, not_or] at hu' hw'
  rcases mem_union.mp hv with h | h
  · exact hE v h u w hu hw hu'.1 hw'.1
  · exact hF v h u w hu hw hu'.2 hw'.2

lemma closed_slight {B : SimpleGraph W} {P Q E : Finset W} {b : ℕ} (h : Parts B P Q b)
    (hE : Closed B E) (hP : 2 * b ≤ (P \ E).card) : (E ∩ Q).card < 2 * b := by
  by_contra! hQ
  obtain ⟨S, hS, hSb⟩ := exists_subset_card_eq (show b ≤ (P \ E).card by omega)
  have hT : b ≤ ((P \ E) \ S).card := by
    rw [card_sdiff_of_subset hS]
    omega
  have few : ∀ R ⊆ P, b ≤ R.card → ((E ∩ Q).filter fun q => ∀ p ∈ R, ¬ B.Adj p q).card < b := by
    intro R hR hRb
    by_contra! hc
    obtain ⟨x, hx, y, hy, e⟩ := h.full R hR _
      ((filter_subset _ _).trans inter_subset_right) hRb hc
    exact (mem_filter.mp hy).2 x hx e
  have h1 := few S (hS.trans sdiff_subset) hSb.ge
  have h2 := few ((P \ E) \ S) (sdiff_subset.trans sdiff_subset) hT
  have hlt := (card_union_le ((E ∩ Q).filter fun q => ∀ p ∈ S, ¬ B.Adj p q)
    ((E ∩ Q).filter fun q => ∀ p ∈ (P \ E) \ S, ¬ B.Adj p q)).trans_lt
    (show _ < (E ∩ Q).card by omega)
  obtain ⟨q, hq, hn⟩ := exists_mem_notMem_of_card_lt_card hlt
  rw [mem_union, not_or, mem_filter, mem_filter] at hn
  have hn1 := hn.1
  have hn2 := hn.2
  push Not at hn1 hn2
  obtain ⟨x, hx, ex⟩ := hn1 hq
  obtain ⟨y, hy, ey⟩ := hn2 hq
  have hxy : x = y := hE q (mem_inter.mp hq).1 x y ex.symm ey.symm
    (mem_sdiff.mp (hS hx)).2 (mem_sdiff.mp (mem_sdiff.mp hy).1).2
  exact (mem_sdiff.mp hy).2 (hxy ▸ hx)

lemma slight_union {B : SimpleGraph W} {P Q E F : Finset W} {b : ℕ} (h : Parts B P Q b)
    (hE : Closed B E) (hF : Closed B F) (sE : Slight P Q b E) (sF : Slight P Q b F) :
    Slight P Q b (E ∪ F) := by
  have aux : ∀ R : Finset W, 18 * b ≤ R.card → (E ∩ R).card < 2 * b → (F ∩ R).card < 2 * b →
      2 * b ≤ (R \ (E ∪ F)).card := by
    intro R hR h1 h2
    have h3 : ((E ∪ F) ∩ R).card ≤ (E ∩ R).card + (F ∩ R).card := by
      rw [union_inter_distrib_right]
      exact card_union_le _ _
    have h4 := card_sdiff_add_card_inter R (E ∪ F)
    rw [inter_comm R] at h4
    omega
  exact ⟨closed_slight h.symm (hE.union hF) (aux Q h.cardQ sE.2 sF.2),
    closed_slight h (hE.union hF) (aux P h.cardP sE.1 sF.1)⟩

lemma exists_largest [Fintype W] {B : SimpleGraph W} {P Q : Finset W} {b : ℕ}
    (h : Parts B P Q b) :
    ∃ E, Slight P Q b E ∧ ∀ F, Closed B F → Slight P Q b F → F ⊆ E := by
  have hne : (univ.filter fun E : Finset W => Closed B E ∧ Slight P Q b E).Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
    · intro v hv
      simp at hv
    · have := h.pos
      constructor <;> simp <;> omega
  obtain ⟨E, hE, hmax⟩ := exists_max_image _ Finset.card hne
  obtain ⟨-, hc, hs⟩ := mem_filter.mp hE
  refine ⟨E, hs, fun F hF hF' => ?_⟩
  have hle := hmax (E ∪ F) (mem_filter.mpr ⟨mem_univ _, hc.union hF, slight_union h hc hF hs hF'⟩)
  have := eq_of_subset_of_card_le (subset_union_left (s₁ := E) (s₂ := F)) hle
  rw [this]
  exact subset_union_right

lemma no_rep_of_dominant {B : SimpleGraph W} {P Q E : Finset W} {b : ℕ} (h : Parts B P Q b)
    (hE : ∀ F, Closed B F → Slight P Q b F → F ⊆ E) {p p' : W} (hp : p ∈ P) (hp' : p' ∈ P)
    (hpE : p ∉ E) (hpE' : p' ∉ E) {a d : W → X} (r : ArcRep B a d)
    (e : d p = a p' ∨ d p' = a p) (x : X) (h1 : 2 * b ≤ (P.filter fun v => d v = x).card)
    (h2 : 2 * b ≤ (Q.filter fun v => a v = x).card) : False := by
  let F := (P.filter fun v => d v ≠ x) ∪ (Q.filter fun v => a v ≠ x)
  have memP : ∀ v ∈ P, v ∈ F ↔ d v ≠ x := by
    intro v hv
    have := h.disj v hv
    simp only [F, mem_union, mem_filter]
    tauto
  have memQ : ∀ v ∈ Q, v ∈ F ↔ a v ≠ x := by
    intro v hv
    have := fun hv' => h.disj v hv' hv
    simp only [F, mem_union, mem_filter]
    tauto
  have hc : Closed B F := by
    intro v hv u w eu ew hu hw
    rcases h.adj v u eu with ⟨hvP, huQ⟩ | ⟨hvQ, huP⟩
    · have hwQ : w ∈ Q := by
        rcases h.adj v w ew with h' | h'
        · exact h'.2
        · exact (h.disj v hvP h'.1).elim
      rw [memP v hvP] at hv
      rw [memQ u huQ, not_not] at hu
      rw [memQ w hwQ, not_not] at hw
      have h3 := (r.adj v u eu).resolve_left (hu ▸ hv)
      have h4 := (r.adj v w ew).resolve_left (hw ▸ hv)
      exact r.inj u w (hu.trans hw.symm) (h3.trans h4.symm)
    · have hwP : w ∈ P := by
        rcases h.adj v w ew with h' | h'
        · exact (h.disj v h'.1 hvQ).elim
        · exact h'.2
      rw [memQ v hvQ] at hv
      rw [memP u huP, not_not] at hu
      rw [memP w hwP, not_not] at hw
      have h3 := (r.adj v u eu).resolve_right (fun h' => hv (h'.symm.trans hu))
      have h4 := (r.adj v w ew).resolve_right (fun h' => hv (h'.symm.trans hw))
      exact r.inj u w (h3.symm.trans h4) (hu.trans hw.symm)
  have hs : Slight P Q b F := by
    constructor
    · apply closed_slight h.symm hc
      refine h2.trans (card_le_card fun v hv => ?_)
      obtain ⟨hv1, hv2⟩ := mem_filter.mp hv
      exact mem_sdiff.mpr ⟨hv1, by rw [memQ v hv1, not_not]; exact hv2⟩
    · apply closed_slight h hc
      refine h1.trans (card_le_card fun v hv => ?_)
      obtain ⟨hv1, hv2⟩ := mem_filter.mp hv
      exact mem_sdiff.mpr ⟨hv1, by rw [memP v hv1, not_not]; exact hv2⟩
  have hsub := hE F hc hs
  have hd : d p = x := by
    by_contra hn
    exact hpE (hsub ((memP p hp).mpr hn))
  have hd' : d p' = x := by
    by_contra hn
    exact hpE' (hsub ((memP p' hp').mpr hn))
  rcases e with e | e
  · exact r.ne p' (e.symm.trans (hd.trans hd'.symm))
  · exact r.ne p (e.symm.trans (hd'.trans hd.symm))

lemma dominant {B : SimpleGraph W} {P Q : Finset W} {b : ℕ} (h : Parts B P Q b) {a d : W → X}
    (r : ArcRep B a d) :
    ∃ x, (2 * b ≤ (P.filter fun v => d v = x).card ∧ 2 * b ≤ (Q.filter fun v => a v = x).card) ∨
      (2 * b ≤ (P.filter fun v => a v = x).card ∧ 2 * b ≤ (Q.filter fun v => d v = x).card) := by
  have hb := h.pos
  have hP := h.cardP
  have hQ := h.cardQ
  rcases ScottBrown.split P Q d a (m := 6 * b) (by omega) (by omega) (by omega) with
    ⟨x, h1, h2⟩ | ⟨P1, sP, Q1, sQ, c1, c2, n1⟩
  · exact ⟨x, Or.inl ⟨by omega, by omega⟩⟩
  rcases ScottBrown.split P1 Q1 a d (m := 2 * b) (by omega) (by omega) (by omega) with
    ⟨x, h1, h2⟩ | ⟨P2, sP', Q2, sQ', c3, c4, n2⟩
  · exact ⟨x, Or.inr ⟨h1.trans (card_le_card (filter_subset_filter _ sP)),
      h2.trans (card_le_card (filter_subset_filter _ sQ))⟩⟩
  obtain ⟨x, hx, y, hy, e⟩ := h.full P2 (sP'.trans sP) Q2 (sQ'.trans sQ) (by omega) (by omega)
  rcases r.adj x y e with e | e
  · exact (n1 x (sP' hx) y (sQ' hy) e).elim
  · exact (n2 x hx y hy e.symm).elim

lemma no_rep {B H : SimpleGraph W} {P Q E : Finset W} {b : ℕ} (h : Parts B P Q b)
    (hE : ∀ F, Closed B F → Slight P Q b F → F ⊆ E) {p p' : W} (hp : p ∈ P) (hp' : p' ∈ P)
    (hpE : p ∉ E) (hpE' : p' ∉ E) (hle : B ≤ H) (e : H.Adj p p') {a d : W → X}
    (r : ArcRep H a d) : False := by
  obtain ⟨x, hx | hx⟩ := dominant h (r.mono hle)
  · exact no_rep_of_dominant h hE hp hp' hpE hpE' (r.mono hle) (r.adj p p' e) x hx.1 hx.2
  · exact no_rep_of_dominant h hE hp hp' hpE hpE' (r.mono hle).swap (r.swap.adj p p' e) x
      hx.1 hx.2

lemma arcRep_of_coloring {H : SimpleGraph W} (c : H.Coloring (Fin 2)) :
    ArcRep H (fun v => if c v = 0 then some v else none)
      (fun v => if c v = 0 then none else some v) where
  ne v := by
    by_cases h : c v = 0 <;> simp [h]
  inj u v h1 h2 := by
    by_cases hu : c u = 0 <;> by_cases hv : c v = 0 <;> simp_all
  adj u v e := by
    have := c.valid e
    by_cases hu : c u = 0 <;> by_cases hv : c v = 0
    · exact (this (hu.trans hv.symm)).elim
    · simp [hu, hv]
    · simp [hu, hv]
    · exact (this (by omega)).elim

def degreeBound : ℕ := 2 * (144 * 144) * (2 * 144 + 1)

lemma exists_base (g : ℕ) : ∃ (n b : ℕ) (B : SimpleGraph (Fin n)) (P Q : Finset (Fin n)),
    Parts B P Q b ∧ ScottBrown.Clean B g ∧
      (∀ v, (ScottBrown.nearSet B v).card ≤ degreeBound) ∧ (degreeBound + 1) ^ g ≤ b := by
  obtain ⟨m, hm⟩ : ∃ m, m = (degreeBound + 1) ^ g := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    positivity
  let k := 72 * m
  let p : Fin (k + k) → Fin 2 := fun i => if i.val < k then 0 else 1
  have hne : Nonempty (Fin (k + k)) := ⟨⟨0, by omega⟩⟩
  have hcard : Fintype.card (Fin (k + k)) = 144 * m := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨B, hc, hd, hp, hf⟩ := ScottBrown.construct p (L := 144) (m := m) (g := g)
    (by norm_num) hcard hm.ge
  have h0 : ∀ v, v ∈ univ.filter (fun v => p v = 0) ↔ p v = 0 := by simp
  have h1 : ∀ v, v ∈ univ.filter (fun v => p v = 1) ↔ p v = 1 := by simp
  have two : ∀ v, p v = 0 ∨ p v = 1 := by
    intro v
    omega
  refine ⟨k + k, 4 * m, B, univ.filter fun v => p v = 0, univ.filter fun v => p v = 1,
    ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, hc, hd, by omega⟩
  · intro v
    rw [h0, h1]
    exact two v
  · intro u v e
    rw [h0, h1, h0, h1]
    have := hp u v e
    rcases two u with hu | hu <;> rcases two v with hv | hv
    · exact (this (hu.trans hv.symm)).elim
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact (this (hu.trans hv.symm)).elim
  · intro v hv hv'
    rw [h0] at hv
    rw [h1, hv] at hv'
    exact absurd hv' (by decide)
  · have hs : univ.map (Fin.castAddEmb k) ⊆ univ.filter fun v : Fin (k + k) => p v = 0 := by
      intro v hv
      obtain ⟨i, -, rfl⟩ := mem_map.mp hv
      rw [h0]
      simp [p]
    have := card_le_card hs
    rw [card_map, card_univ, Fintype.card_fin] at this
    omega
  · have hs : univ.map (Fin.natAddEmb k) ⊆ univ.filter fun v : Fin (k + k) => p v = 1 := by
      intro v hv
      obtain ⟨i, -, rfl⟩ := mem_map.mp hv
      rw [h1]
      simp [p]
    have := card_le_card hs
    rw [card_map, card_univ, Fintype.card_fin] at this
    omega
  · intro s hs t ht hs' ht'
    refine hf s t hs' ht' fun x hx y hy => ?_
    rw [(h0 x).mp (hs hx), (h1 y).mp (ht hy)]
    decide

lemma link_eq {G : SimpleGraph W} {x y : W} (h : x ≠ y) :
    ScottBrown.link G x y h = G ⊔ edge x y := by
  ext u v
  rw [sup_adj, edge_adj]
  constructor
  · rintro (e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl e
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, h⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, h.symm⟩
  · rintro (e | ⟨e, -⟩)
    · exact Or.inl e
    · exact Or.inr e

lemma exists_pair [Fintype W] {B : SimpleGraph W} {P Q : Finset W} {b g D : ℕ}
    (h : Parts B P Q b) (hc : ScottBrown.Clean B g)
    (hd : ∀ v, (ScottBrown.nearSet B v).card ≤ D) (hb : (D + 1) ^ g ≤ b) :
    ∃ u v : W, B.Colorable 2 ∧ (B ⊔ edge u v).Colorable 3 ∧
      ScottBrown.Clean (B ⊔ edge u v) g ∧
      (∀ w, (ScottBrown.nearSet (B ⊔ edge u v) w).card ≤ D + 1) ∧
      ∀ (X : Type) (a d : W → X), ¬ ArcRep (B ⊔ edge u v) a d := by
  obtain ⟨E, hE, hmax⟩ := exists_largest h
  have hb0 := h.pos
  have hcP := h.cardP
  have hEP := hE.1
  have hPE := card_sdiff_add_card_inter P E
  rw [inter_comm] at hPE
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (P \ E).card by omega)
  have hr := (ScottBrown.reach_bound B hd g u).trans hb
  obtain ⟨v, hv, hvr⟩ := exists_mem_notMem_of_card_lt_card
    (show (ScottBrown.reach B g u).card < (P \ E).card by omega)
  rw [mem_sdiff] at hu hv
  have huv : u ≠ v := fun e => hvr (e ▸ ScottBrown.self_reach B g u)
  have hadj : (B ⊔ edge u v).Adj u v := by
    rw [sup_adj, edge_adj]
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
  have hPQ : ∀ x y, B.Adj x y → (x ∈ P ∧ y ∉ P) ∨ (x ∉ P ∧ y ∈ P) := by
    intro x y e
    rcases h.adj x y e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, fun h3 => h.disj y h3 h2⟩
    · exact Or.inr ⟨fun h3 => h.disj x h3 h1, h2⟩
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Coloring.mk (fun w => if w ∈ P then 0 else 1) fun {x y} e => ?_⟩
    rcases hPQ x y e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  · refine ⟨Coloring.mk (fun w => if w = v then 2 else if w ∈ P then 0 else 1) fun {x y} e => ?_⟩
    rw [sup_adj, edge_adj] at e
    rcases e with e | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
    · have hxy := e.ne
      by_cases h3 : x = v <;> by_cases h4 : y = v
      · exact (hxy (h3.trans h4.symm)).elim
      · rcases hPQ x y e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h2, h3, h4]
      · rcases hPQ x y e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h3, h4]
      · rcases hPQ x y e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, h3, h4]
    · simp [huv, hu.1]
    · simp [huv, hu.1]
  · rw [← link_eq huv]
    exact ScottBrown.clean_link hc huv hvr
  · intro w
    rw [← link_eq huv]
    refine (ScottBrown.cost_link huv B w).trans ?_
    have := hd w
    by_cases h1 : w = u
    · have h2 : w ≠ v := fun h2 => huv (h1.symm.trans h2)
      rw [ite_eq_left h1, ite_eq_right h2]
      omega
    · rw [ite_eq_right h1]
      split_ifs <;> omega
  · intro X a d r
    exact no_rep h hmax hu.1 hv.1 hu.2 hv.2 le_sup_left hadj r

end Finite

lemma exists_host : ∃ (V : Type) (G : SimpleGraph V), chromaticCardinal G = ℵ_ 1 ∧
    ∀ (W : Type) (H : SimpleGraph W), H ⊑ G → ∃ (X : Type) (a d : W → X), ArcRep H a d := by
  obtain ⟨φ⟩ := Cardinal.eq.mp (mk_ord_toType #(Set ℕ)).symm
  refine ⟨_, host (#(Set ℕ)).ord.ToType (ℵ_ 1 : Cardinal.{0}).out,
    host_chromatic (mk_out _) φ φ.injective, ?_⟩
  rintro W H ⟨f⟩
  refine ⟨_, fun w => (f w).1.1, fun w => (f w).1.2, fun w => (f w).2, ?_, ?_⟩
  · intro u v h1 h2
    exact f.injective (Subtype.ext (Prod.ext h1 h2))
  · intro u v e
    exact (f.toHom.map_adj e).2

open scoped Classical in
theorem omits_bipartite_plus_edge :
    ∃ (V : Type) (G : SimpleGraph V), chromaticCardinal G = ℵ_ 1 ∧
      ∃ D : ℕ, ∀ g : ℕ, ∃ (n : ℕ) (B : SimpleGraph (Fin n)) (u v : Fin n),
        B.IsBipartite ∧
        (B ⊔ edge u v).chromaticNumber = 3 ∧
        g ≤ (B ⊔ edge u v).girth ∧
        (B ⊔ edge u v).maxDegree ≤ D ∧
        ¬ (B ⊔ edge u v) ⊑ G := by
  obtain ⟨V, G, hG, hrep⟩ := exists_host
  refine ⟨V, G, hG, degreeBound + 1, fun g => ?_⟩
  obtain ⟨n, b, B, P, Q, h, hc', hd', hb⟩ := exists_base g
  obtain ⟨u, v, h2, h3, hc, hd, hno⟩ := exists_pair h hc' hd' hb
  have hn : ¬ (B ⊔ edge u v).Colorable 2 := fun ⟨c⟩ => hno _ _ _ (arcRep_of_coloring c)
  refine ⟨n, B, u, v, h2, chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨h3, hn⟩,
    ScottBrown.girth_of_clean hc hn, maxDegree_le_of_forall_degree_le _ _ fun w => ?_, fun hcop => ?_⟩
  · refine le_trans (le_of_eq ?_) (hd w)
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext z
    simp
  · obtain ⟨X, a, d, r⟩ := hrep _ _ hcop
    exact hno X a d r

end Erdos62.BipartitePlusEdge
