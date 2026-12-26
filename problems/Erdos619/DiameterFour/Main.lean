import Mathlib

namespace Erdos619.DiameterFour

universe u

noncomputable def minNewEdges {V : Type u} (r : ℕ) (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ H : SimpleGraph V,
    G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ r ∧ (H \ G).edgeSet.ncard = k}

section Finite

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def nb (S : Finset V) : Finset V := Finset.univ.filter fun x => ∃ y ∈ S, G.Adj y x

def Indep (S : Finset V) : Prop := ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

def star (c : V) (I : Finset V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromRel fun x y => x = c ∧ y ∈ I

variable {G}

omit [DecidableEq V] in
lemma mem_nb {S : Finset V} {x : V} : x ∈ nb G S ↔ ∃ y ∈ S, G.Adj y x := by
  simp [nb]

omit [Fintype V] [DecidableRel G.Adj] in
lemma no_triangle (hfree : G.CliqueFree 3) {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hyz : G.Adj y z) : False :=
  hfree {x, y, z} (SimpleGraph.is3Clique_triple_iff.2 ⟨hxy, hxz, hyz⟩)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma star_adj {c : V} {I : Finset V} (hc : c ∉ I) {x y : V} :
    (star G c I).Adj x y ↔ G.Adj x y ∨ (x = c ∧ y ∈ I) ∨ (y = c ∧ x ∈ I) := by
  simp only [star, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr ⟨?_, h⟩
      rintro rfl
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact hc h

omit [DecidableEq V] in
lemma star_center {c : V} {I : Finset V} (hc : c ∉ I) (hN : G.neighborFinset c ⊆ I) {y : V} :
    (star G c I).Adj c y ↔ y ∈ I := by
  rw [star_adj hc]
  constructor
  · rintro (h | ⟨_, h⟩ | ⟨_, h⟩)
    · exact hN ((G.mem_neighborFinset c y).2 h)
    · exact h
    · exact absurd h hc
  · intro h
    exact Or.inr (Or.inl ⟨rfl, h⟩)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma star_away {c : V} {I : Finset V} (hc : c ∉ I) {x y : V} (hx : x ≠ c) (hy : y ≠ c) :
    (star G c I).Adj x y ↔ G.Adj x y := by
  rw [star_adj hc]
  simp [hx, hy]

lemma star_cliqueFree (hfree : G.CliqueFree 3) {c : V} {I : Finset V} (hc : c ∉ I)
    (hN : G.neighborFinset c ⊆ I) (hI : Indep G I) : (star G c I).CliqueFree 3 := by
  have key : ∀ y z : V, (star G c I).Adj c y → (star G c I).Adj c z →
      ¬ (star G c I).Adj y z := by
    intro y z hy hz hyz
    have h1 := (star_center hc hN).1 hy
    have h2 := (star_center hc hN).1 hz
    have h3 : y ≠ c := fun h => hc (h ▸ h1)
    have h4 : z ≠ c := fun h => hc (h ▸ h2)
    exact hI y h1 z h2 ((star_away hc h3 h4).1 hyz)
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.1 hs
  by_cases hx : x = c
  · subst hx
    exact key y z hxy hxz hyz
  by_cases hy : y = c
  · subst hy
    exact key x z hxy.symm hyz hxz
  by_cases hz : z = c
  · subst hz
    exact key x y hxz.symm hyz.symm hxy
  exact no_triangle hfree ((star_away hc hx hy).1 hxy) ((star_away hc hx hz).1 hxz)
    ((star_away hc hy hz).1 hyz)

lemma star_ediam {c : V} {I : Finset V} (hc : c ∉ I)
    (hN : G.neighborFinset c ⊆ I) (hmax : ∀ x ∉ I, ∃ y ∈ I, G.Adj y x) :
    (star G c I).ediam ≤ ((4 : ℕ) : ℕ∞) := by
  have one : ∀ {x y : V}, (star G c I).Adj x y → (star G c I).edist x y ≤ 1 := by
    intro x y h
    exact (SimpleGraph.edist_eq_one_iff_adj.2 h).le
  have two : ∀ x : V, (star G c I).edist c x ≤ 2 := by
    intro x
    by_cases hx : x ∈ I
    · exact (one ((star_center hc hN).2 hx)).trans (by norm_num)
    · obtain ⟨y, hy, hyx⟩ := hmax x hx
      have h1 := one ((star_center hc hN).2 hy)
      have h2 := one ((star_adj hc).2 (Or.inl hyx))
      calc (star G c I).edist c x ≤ (star G c I).edist c y + (star G c I).edist y x :=
            SimpleGraph.edist_triangle
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
  refine SimpleGraph.ediam_le_of_edist_le fun x y => ?_
  calc (star G c I).edist x y ≤ (star G c I).edist x c + (star G c I).edist c y :=
        SimpleGraph.edist_triangle
    _ ≤ 2 + 2 := add_le_add (by rw [SimpleGraph.edist_comm]; exact two x) (two y)
    _ = ((4 : ℕ) : ℕ∞) := by norm_num

lemma star_edges {c : V} {I : Finset V} (hc : c ∉ I) (hN : G.neighborFinset c ⊆ I) :
    (star G c I \ G).edgeSet.ncard + (G.neighborFinset c).card ≤ I.card := by
  have hsub : (star G c I \ G).edgeSet ⊆
      (((I \ G.neighborFinset c).image fun y => s(c, y) : Finset (Sym2 V)) : Set (Sym2 V)) := by
    intro e
    induction e with
    | _ x y =>
      intro h
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.sdiff_adj, star_adj hc] at h
      obtain ⟨h | ⟨rfl, h⟩ | ⟨rfl, h⟩, hn⟩ := h
      · exact absurd h hn
      · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_sdiff,
          SimpleGraph.mem_neighborFinset]
        exact ⟨y, ⟨h, hn⟩, rfl⟩
      · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_sdiff,
          SimpleGraph.mem_neighborFinset]
        exact ⟨x, ⟨h, fun h' => hn h'.symm⟩, Sym2.eq_swap⟩
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h2 := Finset.card_image_le (s := I \ G.neighborFinset c) (f := fun y => s(c, y))
  have h3 := Finset.card_sdiff_add_card_eq_card hN
  omega

lemma center {c : V} {I : Finset V} (hfree : G.CliqueFree 3) (hdeg : ∃ y, G.Adj c y)
    (hI : Indep G I) (hN : G.neighborFinset c ⊆ I) (hmax : ∀ x ∉ I, ∃ y ∈ I, G.Adj y x) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ ((4 : ℕ) : ℕ∞) ∧
      (H \ G).edgeSet.ncard + (G.neighborFinset c).card ≤ I.card := by
  obtain ⟨y, hy⟩ := hdeg
  have hyI : y ∈ I := hN ((G.mem_neighborFinset c y).2 hy)
  have hc : c ∉ I := fun h => hI c h y hyI hy
  exact ⟨star G c I, le_sup_left, star_cliqueFree hfree hc hN hI, star_ediam hc hN hmax,
    star_edges hc hN⟩

lemma extend {T : Finset V} (hT : Indep G T) :
    ∃ I : Finset V, T ⊆ I ∧ Indep G I ∧ ∀ x ∉ I, ∃ y ∈ I, G.Adj y x := by
  obtain ⟨I, hTI, hI⟩ := Finite.exists_le_maximal (p := fun S : Finset V => Indep G S) hT
  refine ⟨I, hTI, hI.prop, fun x hx => ?_⟩
  by_contra hno
  push Not at hno
  have hins : Indep G (insert x I) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with ha' | ha'
    · subst ha'
      rcases Finset.mem_insert.1 hb with hb' | hb'
      · exact hab.ne hb'.symm
      · exact hno b hb' hab.symm
    · rcases Finset.mem_insert.1 hb with hb' | hb'
      · subst hb'
        exact hno a ha' hab
      · exact hI.prop a ha' b hb' hab
  exact hx (hI.le_of_ge hins (Finset.subset_insert x I) (Finset.mem_insert_self x I))

lemma completion {c : V} {T : Finset V} (hfree : G.CliqueFree 3) (hdeg : ∃ y, G.Adj c y)
    (hT : Indep G T) (hN : G.neighborFinset c ⊆ T) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ ((4 : ℕ) : ℕ∞) ∧
      (H \ G).edgeSet.ncard + (nb G T).card + 1 ≤ Fintype.card V := by
  obtain ⟨I, hTI, hI, hmax⟩ := extend hT
  obtain ⟨H, h1, h2, h3, h4⟩ := center hfree hdeg hI (hN.trans hTI) hmax
  refine ⟨H, h1, h2, h3, ?_⟩
  have hdisj : Disjoint (nb G T) I := by
    rw [Finset.disjoint_left]
    intro x hx hxI
    obtain ⟨y, hy, hyx⟩ := mem_nb.1 hx
    exact hI y (hTI hy) x hxI hyx
  have h5 := Finset.card_le_univ (nb G T ∪ I)
  rw [Finset.card_union_of_disjoint hdisj] at h5
  have h6 : 0 < (G.neighborFinset c).card := by
    obtain ⟨y, hy⟩ := hdeg
    exact Finset.card_pos.2 ⟨y, (G.mem_neighborFinset c y).2 hy⟩
  omega

lemma indep_neighbors (hfree : G.CliqueFree 3) (c : V) : Indep G (G.neighborFinset c) := by
  intro x hx y hy hxy
  exact no_triangle hfree ((G.mem_neighborFinset c x).1 hx) ((G.mem_neighborFinset c y).1 hy) hxy

omit [DecidableEq V] in
lemma mem_second {c x : V} : x ∈ nb G (G.neighborFinset c) ↔ ∃ y, G.Adj c y ∧ G.Adj y x := by
  simp [mem_nb]

omit [DecidableEq V] in
lemma second_symm {c x : V} (h : x ∈ nb G (G.neighborFinset c)) :
    c ∈ nb G (G.neighborFinset x) := by
  obtain ⟨y, h1, h2⟩ := mem_second.1 h
  exact mem_second.2 ⟨y, h2.symm, h1.symm⟩

lemma large_neighborhood (hfree : G.CliqueFree 3) (hdeg : ∀ v : V, ∃ w, G.Adj v w)
    {k : ℕ} (hk : 2 ≤ k) (C : G.Coloring (Fin k)) (hn : 0 < Fintype.card V) :
    ∃ (c : V) (T : Finset V), Indep G T ∧ G.neighborFinset c ⊆ T ∧
      Fintype.card V ≤ k * (nb G T).card := by
  by_contra hno
  push Not at hno
  obtain ⟨t, htk, ht⟩ : ∃ t : ℕ, k * t < Fintype.card V ∧
      ∀ (c : V) (T : Finset V), Indep G T → G.neighborFinset c ⊆ T → (nb G T).card ≤ t := by
    refine ⟨(Fintype.card V - 1) / k, ?_, fun c T h1 h2 => ?_⟩
    · have := Nat.mul_div_le (Fintype.card V - 1) k
      omega
    · rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
      have := hno c T h1 h2
      omega
  have h2t : 2 * t < Fintype.card V := lt_of_le_of_lt (Nat.mul_le_mul_right t hk) htk
  let cls : Fin k → Finset V := fun b => Finset.univ.filter fun v => C v = b
  let S : Finset (Fin k) := Finset.univ.filter fun b => ∃ w, ∀ y, G.Adj w y → C y = b
  let X : Finset V := Finset.univ.filter fun w => ∀ y, G.Adj w y → C y ∉ S
  let T : V × Fin k → Finset V := fun p =>
    G.neighborFinset p.1 ∪ (cls p.2 \ nb G (G.neighborFinset p.1))
  have hcls : ∀ b, Indep G (cls b) := by
    intro b x hx y hy hxy
    exact C.valid hxy (((Finset.mem_filter.1 hx).2).trans ((Finset.mem_filter.1 hy).2).symm)
  have hsecond : ∀ y, (nb G (G.neighborFinset y)).card ≤ t := fun y =>
    ht y _ (indep_neighbors hfree y) (Finset.Subset.refl _)
  have hS : ∀ b ∈ S, (nb G (cls b)).card ≤ t := by
    intro b hb
    obtain ⟨w, hw⟩ := (Finset.mem_filter.1 hb).2
    refine ht w _ (hcls b) fun y hy => ?_
    exact Finset.mem_filter.2 ⟨Finset.mem_univ y, hw y ((G.mem_neighborFinset w y).1 hy)⟩
  have hTindep : ∀ p, Indep G (T p) := by
    rintro ⟨c, i⟩ x hx y hy hxy
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · exact indep_neighbors hfree c x hx y hy hxy
    · exact (Finset.mem_sdiff.1 hy).2 (mem_nb.2 ⟨x, hx, hxy⟩)
    · exact (Finset.mem_sdiff.1 hx).2 (mem_nb.2 ⟨y, hy, hxy.symm⟩)
    · exact hcls i x (Finset.mem_sdiff.1 hx).1 y (Finset.mem_sdiff.1 hy).1 hxy
  have hTcard : ∀ p, (nb G (T p)).card ≤ t := fun p =>
    ht p.1 _ (hTindep p) Finset.subset_union_left
  let P : Finset (V × Fin k) := Finset.univ ×ˢ (Finset.univ \ S)
  have hPcard : P.card = Fintype.card V * (k - S.card) := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [Finset.card_product, Finset.card_univ]
    congr 1
    omega
  have hhit : ∀ w y, G.Adj w y → C y ∉ S → ∀ c ∉ nb G (G.neighborFinset y),
      ((c, C y) : V × Fin k) ∈ P ∧ w ∈ nb G (T (c, C y)) := by
    intro w y hwy hy c hc
    refine ⟨Finset.mem_product.2 ⟨Finset.mem_univ c, Finset.mem_sdiff.2
      ⟨Finset.mem_univ _, hy⟩⟩, mem_nb.2 ⟨y, ?_, hwy.symm⟩⟩
    refine Finset.mem_union_right _ (Finset.mem_sdiff.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ y, rfl⟩, fun h => hc (second_symm h)⟩)
  have hXmany : ∀ w ∈ X, 2 * (Fintype.card V - t) ≤
      (P.bipartiteAbove (fun w p => w ∈ nb G (T p)) w).card := by
    intro w hw
    have hw' := (Finset.mem_filter.1 hw).2
    obtain ⟨y, hy⟩ := hdeg w
    have hyS := hw' y hy
    obtain ⟨z, hz, hzy⟩ : ∃ z, G.Adj w z ∧ C z ≠ C y := by
      by_contra hall
      push Not at hall
      exact hyS (Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hall⟩)
    have hzS := hw' z hz
    let A : V → Finset (V × Fin k) := fun v =>
      (Finset.univ \ nb G (G.neighborFinset v)) ×ˢ {C v}
    have hA : ∀ v, Fintype.card V - t ≤ (A v).card := by
      intro v
      have h1 := Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ (nb G (G.neighborFinset v)))
      have h2 := hsecond v
      rw [Finset.card_univ] at h1
      rw [Finset.card_product, Finset.card_singleton, mul_one]
      omega
    have hdisj : Disjoint (A y) (A z) := by
      rw [Finset.disjoint_left]
      rintro ⟨c, i⟩ h1 h2
      have h3 := Finset.mem_singleton.1 (Finset.mem_product.1 h1).2
      have h4 := Finset.mem_singleton.1 (Finset.mem_product.1 h2).2
      exact hzy (h4.symm.trans h3)
    have hAsub : ∀ v, G.Adj w v → C v ∉ S →
        A v ⊆ P.bipartiteAbove (fun w p => w ∈ nb G (T p)) w := by
      rintro v hv hvS ⟨c, i⟩ h
      have h1 := (Finset.mem_sdiff.1 (Finset.mem_product.1 h).1).2
      have h2 : i = C v := Finset.mem_singleton.1 (Finset.mem_product.1 h).2
      subst h2
      exact (Finset.mem_bipartiteAbove _).2 (hhit w v hv hvS c h1)
    have h1 := Finset.card_le_card (Finset.union_subset (hAsub y hy hyS) (hAsub z hz hzS))
    rw [Finset.card_union_of_disjoint hdisj] at h1
    have h2 := hA y
    have h3 := hA z
    omega
  have hcount : X.card * (2 * (Fintype.card V - t)) ≤ P.card * t := by
    refine Finset.card_mul_le_card_mul (fun w p => w ∈ nb G (T p)) hXmany fun p _ => ?_
    refine (Finset.card_le_card fun x hx => ?_).trans (hTcard p)
    exact ((Finset.mem_bipartiteBelow _).1 hx).2
  have hXle : X.card ≤ (k - S.card) * t := by
    rw [hPcard] at hcount
    have h1 : X.card * Fintype.card V ≤ X.card * (2 * (Fintype.card V - t)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : X.card * Fintype.card V ≤ ((k - S.card) * t) * Fintype.card V := by
      calc X.card * Fintype.card V ≤ Fintype.card V * (k - S.card) * t := h1.trans hcount
        _ = ((k - S.card) * t) * Fintype.card V := by ring
    exact Nat.le_of_mul_le_mul_right h2 hn
  have hcover : (Finset.univ : Finset V) ⊆ X ∪ S.biUnion fun b => nb G (cls b) := by
    intro w _
    by_cases hw : w ∈ X
    · exact Finset.mem_union_left _ hw
    · refine Finset.mem_union_right _ ?_
      have : ¬ ∀ y, G.Adj w y → C y ∉ S := fun h =>
        hw (Finset.mem_filter.2 ⟨Finset.mem_univ w, h⟩)
      push Not at this
      obtain ⟨y, hy, hyS⟩ := this
      exact Finset.mem_biUnion.2 ⟨C y, hyS, mem_nb.2
        ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ y, rfl⟩, hy.symm⟩⟩
  have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_biUnion_le_card_mul S (fun b => nb G (cls b)) t hS
  have h3 : S.card ≤ k := by
    simpa using Finset.card_le_univ S
  rw [Finset.card_univ] at h1
  have h4 : (k - S.card) * t + S.card * t = k * t := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h3]
  omega

lemma root_completion (hfree : G.CliqueFree 3) (hdeg : ∀ v : V, ∃ w, G.Adj v w) [Nonempty V] :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ ((4 : ℕ) : ℕ∞) ∧
      ((H \ G).edgeSet.ncard : ℝ) ≤ Fintype.card V + 1 - 2 * √(Fintype.card V) := by
  obtain ⟨c, hc⟩ := Finite.exists_max fun v : V => (G.neighborFinset v).card
  obtain ⟨I, hNI, hI, hmax⟩ := extend (indep_neighbors hfree c)
  obtain ⟨H, h1, h2, h3, h4⟩ := center hfree (hdeg c) hI hNI hmax
  refine ⟨H, h1, h2, h3, ?_⟩
  have hsub : I ⊆ (Finset.univ \ I).biUnion fun v => G.neighborFinset v := by
    intro x hx
    obtain ⟨y, hy⟩ := hdeg x
    have hyI : y ∉ I := fun h => hI x hx y h hy
    exact Finset.mem_biUnion.2 ⟨y, Finset.mem_sdiff.2 ⟨Finset.mem_univ y, hyI⟩,
      (G.mem_neighborFinset y x).2 hy.symm⟩
  have h5 := (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul _ _ (G.neighborFinset c).card fun v _ => hc v)
  have h6 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
  rw [Finset.card_univ] at h6
  set t := (Finset.univ \ I).card
  set d := (G.neighborFinset c).card
  set n := Fintype.card V
  have h7 : n ≤ t * (d + 1) := by
    rw [mul_add, mul_one]
    omega
  have h8 : ((H \ G).edgeSet.ncard : ℝ) + d + t ≤ n := by
    exact_mod_cast (by omega : (H \ G).edgeSet.ncard + d + t ≤ n)
  have h9 : (n : ℝ) ≤ t * (d + 1) := by exact_mod_cast h7
  have h10 : √(n : ℝ) ≤ (t + (d + 1)) / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg ((t : ℝ) - (d + 1))]
  linarith

end Finite

lemma minNewEdges_le {V : Type u} {G H : SimpleGraph V} {r : ℕ} (h1 : G ≤ H)
    (h2 : H.CliqueFree 3) (h3 : H.ediam ≤ r) : minNewEdges r G ≤ (H \ G).edgeSet.ncard :=
  Nat.sInf_le ⟨H, h1, h2, h3, rfl⟩

theorem diameter_four {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hfree : G.CliqueFree 3) :
    (∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ 4 ∧
      (H \ G).edgeSet.ncard = minNewEdges 4 G) ∧
    (∀ k : ℕ, 2 ≤ k → G.Colorable k →
      (2 ≤ Fintype.card V →
        minNewEdges 4 G + ⌈(Fintype.card V : ℝ) / k⌉₊ + 1 ≤ Fintype.card V) ∧
      (minNewEdges 4 G : ℝ) < (1 - 1 / k) * Fintype.card V) ∧
    (minNewEdges 4 G : ℝ) ≤ Fintype.card V + 1 - 2 * √(Fintype.card V) := by
  classical
  have hne : Nonempty V := hconn.nonempty
  have hattain : (∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ ((4 : ℕ) : ℕ∞)) →
      ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ 4 ∧
        (H \ G).edgeSet.ncard = minNewEdges 4 G := by
    rintro ⟨H, h1, h2, h3⟩
    have hmem : minNewEdges 4 G ∈ {k | ∃ H : SimpleGraph V,
        G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ ((4 : ℕ) : ℕ∞) ∧ (H \ G).edgeSet.ncard = k} :=
      Nat.sInf_mem ⟨_, H, h1, h2, h3, rfl⟩
    obtain ⟨K, k1, k2, k3, k4⟩ := hmem
    exact ⟨K, k1, k2, by simpa using k3, k4⟩
  rcases Nat.lt_or_ge 1 (Fintype.card V) with hn | hn
  · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 hn
    have hdeg : ∀ v : V, ∃ w, G.Adj v w := fun v => hconn.preconnected.exists_adj_of_nontrivial v
    obtain ⟨H, h1, h2, h3, h4⟩ := root_completion hfree hdeg
    refine ⟨hattain ⟨H, h1, h2, h3⟩, fun k hk hcol => ?_, ?_⟩
    · obtain ⟨C⟩ := hcol
      obtain ⟨c, T, hT, hN, hcard⟩ := large_neighborhood hfree hdeg hk C (by omega)
      obtain ⟨K, k1, k2, k3, k4⟩ := completion hfree (hdeg c) hT hN
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hceil : ⌈(Fintype.card V : ℝ) / k⌉₊ ≤ (nb G T).card := by
        rw [Nat.ceil_le, div_le_iff₀ hk0, mul_comm]
        exact_mod_cast hcard
      have hmin := minNewEdges_le k1 k2 k3
      have hfirst : minNewEdges 4 G + ⌈(Fintype.card V : ℝ) / k⌉₊ + 1 ≤ Fintype.card V := by
        omega
      refine ⟨fun _ => hfirst, ?_⟩
      have h5 : (minNewEdges 4 G : ℝ) + ⌈(Fintype.card V : ℝ) / k⌉₊ + 1 ≤ Fintype.card V := by
        exact_mod_cast hfirst
      have h6 := Nat.le_ceil ((Fintype.card V : ℝ) / k)
      have h7 : (1 - 1 / (k : ℝ)) * Fintype.card V =
          Fintype.card V - (Fintype.card V : ℝ) / k := by ring
      rw [h7]
      linarith
    · have hmin : (minNewEdges 4 G : ℝ) ≤ (H \ G).edgeSet.ncard := by
        exact_mod_cast minNewEdges_le h1 h2 h3
      exact hmin.trans h4
  · have hone : Fintype.card V = 1 := le_antisymm hn Fintype.card_pos
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 hn
    have hG : G.ediam ≤ ((4 : ℕ) : ℕ∞) := by
      rw [SimpleGraph.ediam_eq_zero_of_subsingleton]
      exact zero_le
    have hzero : minNewEdges 4 G = 0 := by
      have := minNewEdges_le le_rfl hfree hG
      simpa using this
    refine ⟨hattain ⟨G, le_rfl, hfree, hG⟩, fun k hk _ => ⟨fun h => by omega, ?_⟩, ?_⟩
    · have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
      have : 1 / (k : ℝ) < 1 := by
        rw [div_lt_one (by linarith)]
        exact hk1
      rw [hzero, hone]
      push_cast
      linarith
    · rw [hzero, hone]
      norm_num

end Erdos619.DiameterFour
