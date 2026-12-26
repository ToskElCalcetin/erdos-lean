import Mathlib

universe u

namespace Erdos762.CochromaticGap

def Cocolorable {V : Type u} (G : SimpleGraph V) (n : ℕ) : Prop := ∃ coloring : V → Fin n,
  ∀ i, G.induce {v | coloring v = i} = ⊥ ∨ G.induce {v | coloring v = i} = ⊤

noncomputable def cochromaticNumber {V : Type u} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred (Cocolorable G), (n : ℕ∞)

variable {V W I : Type}

def PartColorable (G : SimpleGraph V) (p : ℕ) (X : Finset V) : Prop :=
  ∃ g : V → ℕ, (∀ x ∈ X, g x < p) ∧ ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → g x ≠ g y

def Rich (G : SimpleGraph V) (p a b N : ℕ) : Prop :=
  ∀ (f : V → ℕ) (S : Finset ℕ), S.card < N →
    (∀ x y, f x = f y → f x ∈ S → x ≠ y → G.Adj x y) →
    (∀ x y, f x = f y → f x ∉ S → ¬ G.Adj x y) →
    ∃ X : Finset V, PartColorable G p X ∧ (∀ x ∈ X, f x ∉ S) ∧
      a ≤ (X.image f).card + S.card ∧ (S = ∅ → b ≤ (X.image f).card)

def attach (G : SimpleGraph V) (nb : I → Set V) : SimpleGraph (V ⊕ I) where
  Adj u v := match u, v with
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr i => x ∈ nb i
    | .inr i, .inl x => x ∈ nb i
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (x | i) (y | j) h
    exacts [G.adj_symm h, h, h, h]⟩
  loopless := ⟨by
    rintro (x | i) h
    exacts [G.irrefl h, h]⟩

def addLayer (G : SimpleGraph V) (p N : ℕ) :
    SimpleGraph (V ⊕ {A : Finset V // PartColorable G p A} × Fin N) :=
  attach G fun z => (z.1.1 : Set V)

def joined (G : SimpleGraph V) (D : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj u v := match u, v with
    | .inl x, .inl y => G.Adj x y
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr x, .inr y => D.Adj x y
  symm := ⟨by
    rintro (x | i) (y | j) h
    exacts [G.adj_symm h, h, h, D.adj_symm h]⟩
  loopless := ⟨by
    rintro (x | i) h
    exacts [G.irrefl h, D.irrefl h]⟩

section general

variable {G : SimpleGraph V} {D : SimpleGraph W} {p a b N d t : ℕ}

lemma part_mono {X Y : Finset V} (h : PartColorable G p Y) (hXY : X ⊆ Y) :
    PartColorable G p X := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨g, fun x hx => h1 x (hXY hx), fun x hx y hy => h2 x (hXY hx) y (hXY hy)⟩

lemma clique_card_part {X s : Finset V} (h : PartColorable G p X) (hs : s ⊆ X)
    (hc : G.IsClique s) : s.card ≤ p := by
  obtain ⟨g, h1, h2⟩ := h
  have := Finset.card_le_card_of_injOn (s := s) (t := Finset.range p) g
    (fun x hx => by simpa using h1 x (hs hx))
    (fun x hx y hy hxy => by
      by_contra hne
      exact h2 x (hs hx) y (hs hy) (hc hx hy hne) hxy)
  simpa using this

lemma clique_card_free (h : G.CliqueFree (d + 1)) {s : Finset V} (hc : G.IsClique s) :
    s.card ≤ d := by
  by_contra hlt
  exact h.mono (by omega : d + 1 ≤ s.card) s ⟨hc, rfl⟩

lemma clique_adj {s : Finset V} (h : G.IsClique (s : Set V)) {x y : V} (hx : x ∈ s) (hy : y ∈ s)
    (hne : x ≠ y) : G.Adj x y := h hx hy hne

lemma attach_cliqueFree {nb : I → Set V} (h : G.CliqueFree (p + 2))
    (hnb : ∀ i (s : Finset V), (s : Set V) ⊆ nb i → G.IsClique s → s.card ≤ p) :
    (attach G nb).CliqueFree (p + 2) := by
  classical
  intro s hs
  have hsum := s.card_toLeft_add_card_toRight
  have hL : G.IsClique (s.toLeft : Set V) := fun x hx y hy hne =>
    clique_adj hs.1 (x := .inl x) (y := .inl y) (by simpa using hx) (by simpa using hy)
      (by simpa using hne)
  have hR : s.toRight.card ≤ 1 := by
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    by_contra hne
    exact clique_adj hs.1 (x := .inr i) (y := .inr j) (by simpa using hi) (by simpa using hj)
      (by simpa using hne)
  have h1 := clique_card_free h hL
  have h2 := hs.2
  rcases s.toRight.eq_empty_or_nonempty with h0 | ⟨i, hi⟩
  · rw [h0, Finset.card_empty] at hsum
    omega
  · have := hnb i s.toLeft (fun x hx => clique_adj hs.1 (x := .inl x) (y := .inr i)
      (by simpa using hx) (by simpa using hi) (by simp)) hL
    omega

lemma addLayer_cliqueFree (h : G.CliqueFree (p + 2)) : (addLayer G p N).CliqueFree (p + 2) :=
  attach_cliqueFree h fun z _ hs hc => clique_card_part z.1.2 (by exact_mod_cast hs) hc

lemma joined_cliqueFree (h : G.CliqueFree (p + 2)) (h' : D.CliqueFree (d + 1)) :
    (joined G D).CliqueFree (p + d + 2) := by
  classical
  intro s hs
  have hsum := s.card_toLeft_add_card_toRight
  have hL : G.IsClique (s.toLeft : Set V) := fun x hx y hy hne =>
    clique_adj hs.1 (x := .inl x) (y := .inl y) (by simpa using hx) (by simpa using hy)
      (by simpa using hne)
  have hR : D.IsClique (s.toRight : Set W) := fun x hx y hy hne =>
    clique_adj hs.1 (x := .inr x) (y := .inr y) (by simpa using hx) (by simpa using hy)
      (by simpa using hne)
  have h1 := clique_card_free h hL
  have h2 := clique_card_free h' hR
  have h3 := hs.2
  omega

lemma attach_clique {nb : I → Set V} {n : ℕ} (h : ∃ s, G.IsNClique n s) :
    ∃ s, (attach G nb).IsNClique n s := by
  classical
  obtain ⟨s, hs, hc⟩ := h
  refine ⟨s.disjSum ∅, ?_, by simp [hc]⟩
  rintro (x | i) hx (y | j) hy hne
  · exact hs (by simpa using hx) (by simpa using hy) (by simpa using hne)
  all_goals simp at hx hy

lemma joined_clique {n m : ℕ} (h : ∃ s, G.IsNClique n s) (h' : ∃ s, D.IsNClique m s) :
    ∃ s, (joined G D).IsNClique (n + m) s := by
  classical
  obtain ⟨s, hs, hc⟩ := h
  obtain ⟨s', hs', hc'⟩ := h'
  refine ⟨s.disjSum s', ?_, by simp [hc, hc']⟩
  rintro (x | i) hx (y | j) hy hne
  · exact hs (by simpa using hx) (by simpa using hy) (by simpa using hne)
  · trivial
  · trivial
  · exact hs' (by simpa using hx) (by simpa using hy) (by simpa using hne)

lemma layer_step {f : V ⊕ {A : Finset V // PartColorable G p A} × Fin N → ℕ} {S : Finset ℕ}
    (hp : 1 ≤ p) (hS : S.card < N)
    (hc : ∀ x y, f x = f y → f x ∈ S → x ≠ y → (addLayer G p N).Adj x y)
    (hi : ∀ x y, f x = f y → f x ∉ S → ¬ (addLayer G p N).Adj x y)
    {X : Finset V} (hX : PartColorable G p X) (hXS : ∀ x ∈ X, f (.inl x) ∉ S) :
    ∃ Y, PartColorable (addLayer G p N) p Y ∧ (∀ y ∈ Y, f y ∉ S) ∧
      (X.image fun x => f (.inl x)).card + 1 ≤ (Y.image f).card := by
  classical
  have hnew : ∀ A : {A : Finset V // PartColorable G p A}, ∃ l : Fin N, f (.inr (A, l)) ∉ S := by
    intro A
    by_contra hno
    push Not at hno
    have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := S)
      (fun l : Fin N => f (.inr (A, l))) (fun l _ => hno l) (fun l _ l' _ hll => by
        by_contra hne
        exact hc (.inr (A, l)) (.inr (A, l')) hll (hno l) (by simpa using hne))
    simp at this
    omega
  let P : Finset V → Prop := fun A => ∃ Z : Finset ({A : Finset V // PartColorable G p A} × Fin N),
    (∀ z ∈ Z, z.1.1 ⊆ A ∧ f (.inr z) ∉ S) ∧
      (Z.image fun z => f (.inr z)) = A.image fun x => f (.inl x)
  obtain ⟨A, hA, hmax⟩ := (X.powerset.filter P).exists_max_image Finset.card
    ⟨∅, by simp only [Finset.mem_filter, Finset.empty_mem_powerset, true_and]; exact ⟨∅, by simp⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  obtain ⟨hAX, Z, hZ, hZA⟩ := hA
  obtain ⟨l, hl⟩ := hnew ⟨A, part_mono hX hAX⟩
  have h1 : f (.inr (⟨A, part_mono hX hAX⟩, l)) ∉ X.image fun x => f (.inl x) := by
    intro hmem
    obtain ⟨x, hx, hfx⟩ := Finset.mem_image.1 hmem
    have hxA : x ∉ A := fun hxA => hi (.inl x) (.inr (⟨A, part_mono hX hAX⟩, l)) hfx (hXS x hx) hxA
    have := hmax (insert x A) (by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hx hAX, insert (⟨A, part_mono hX hAX⟩, l) Z, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact ⟨Finset.subset_insert _ _, hl⟩
        · exact ⟨(hZ z hz).1.trans (Finset.subset_insert _ _), (hZ z hz).2⟩
      · rw [Finset.image_insert, Finset.image_insert, hZA, hfx])
    rw [Finset.card_insert_of_notMem hxA] at this
    omega
  refine ⟨(X \ A).disjSum (insert (⟨A, part_mono hX hAX⟩, l) Z), ?_, ?_, ?_⟩
  · obtain ⟨g, hg, hg'⟩ := hX
    have hno : ∀ x ∈ X \ A, ∀ z ∈ insert ((⟨A, part_mono ⟨g, hg, hg'⟩ hAX⟩, l) :
        {A : Finset V // PartColorable G p A} × Fin N) Z, x ∉ z.1.1 := by
      intro x hx z hz hxz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact (Finset.mem_sdiff.1 hx).2 hxz
      · exact (Finset.mem_sdiff.1 hx).2 ((hZ z hz).1 hxz)
    refine ⟨Sum.elim g fun _ => 0, ?_, ?_⟩
    · rintro (x | z) hx
      · exact hg x (Finset.mem_sdiff.1 (Finset.inl_mem_disjSum.1 hx)).1
      · exact hp
    · rintro (x | z) hx (y | w) hy hadj
      · exact hg' x (Finset.mem_sdiff.1 (Finset.inl_mem_disjSum.1 hx)).1 y
          (Finset.mem_sdiff.1 (Finset.inl_mem_disjSum.1 hy)).1 hadj
      · exact absurd hadj (hno x (Finset.inl_mem_disjSum.1 hx) w (Finset.inr_mem_disjSum.1 hy))
      · exact absurd hadj (hno y (Finset.inl_mem_disjSum.1 hy) z (Finset.inr_mem_disjSum.1 hx))
      · exact hadj.elim
  · rintro (x | z) hx
    · exact hXS x (Finset.mem_sdiff.1 (Finset.inl_mem_disjSum.1 hx)).1
    · rcases Finset.mem_insert.1 (Finset.inr_mem_disjSum.1 hx) with rfl | hz
      · exact hl
      · exact (hZ z hz).2
  · rw [← Finset.card_insert_of_notMem h1]
    refine Finset.card_le_card fun q hq => ?_
    rw [Finset.mem_image]
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact ⟨_, Finset.inr_mem_disjSum.2 (Finset.mem_insert_self _ _), rfl⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
      by_cases hxA : x ∈ A
      · have : f (.inl x) ∈ Z.image fun z => f (.inr z) :=
          hZA ▸ Finset.mem_image_of_mem (fun x => f (.inl x)) hxA
        obtain ⟨z, hz, hzx⟩ := Finset.mem_image.1 this
        exact ⟨.inr z, Finset.inr_mem_disjSum.2 (Finset.mem_insert_of_mem hz), hzx⟩
      · exact ⟨.inl x, Finset.inl_mem_disjSum.2 (Finset.mem_sdiff.2 ⟨hx, hxA⟩), rfl⟩

lemma addLayer_rich (hp : 1 ≤ p) (h : Rich G p a b N) :
    Rich (addLayer G p N) p (a + 1) (b + 1) N := by
  classical
  intro f S hS hc hi
  obtain ⟨X, hX, hXS, ha, hb⟩ := h (fun x => f (.inl x)) S hS
    (fun x y h1 h2 h3 => hc (.inl x) (.inl y) h1 h2 (by simpa using h3))
    (fun x y h1 h2 => hi (.inl x) (.inl y) h1 h2)
  obtain ⟨Y, hY, hYS, hXY⟩ := layer_step hp hS hc hi hX hXS
  exact ⟨Y, hY, hYS, by omega, fun h0 => by have := hb h0; omega⟩

lemma joined_rich (h : Rich G p a b N)
    (h' : ∀ f : W → ℕ, (∀ x y, D.Adj x y → f x ≠ f y) →
      ∃ Y, PartColorable D d Y ∧ t ≤ (Y.image f).card) :
    Rich (joined G D) (p + d) a (b + t) N := by
  classical
  intro f S hS hc hi
  obtain ⟨X, ⟨g, hg, hg'⟩, hXS, ha, hb⟩ := h (fun x => f (.inl x)) S hS
    (fun x y h1 h2 h3 => hc (.inl x) (.inl y) h1 h2 (by simpa using h3))
    (fun x y h1 h2 => hi (.inl x) (.inl y) h1 h2)
  have hcard : ∀ Y : Finset W, (X.disjSum Y).image f =
      (X.image fun x => f (.inl x)) ∪ Y.image fun y => f (.inr y) := by
    intro Y
    ext q
    simp [Finset.mem_disjSum]
  by_cases h0 : S = ∅
  · subst h0
    obtain ⟨Y, ⟨k, hk, hk'⟩, ht⟩ := h' (fun y => f (.inr y))
      (fun x y hxy he => hi (.inr x) (.inr y) he (by simp) hxy)
    have hdisj : Disjoint (X.image fun x => f (.inl x)) (Y.image fun y => f (.inr y)) := by
      rw [Finset.disjoint_left]
      intro q hq hq'
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hq'
      exact hi (.inl x) (.inr y) hy.symm (by simp) trivial
    have hb' := hb rfl
    refine ⟨X.disjSum Y, ⟨Sum.elim g fun y => p + k y, ?_, ?_⟩, by simp, ?_, fun _ => ?_⟩
    · rintro (x | y) hx
      · have := hg x (Finset.inl_mem_disjSum.1 hx)
        simp only [Sum.elim_inl]
        omega
      · have := hk y (Finset.inr_mem_disjSum.1 hx)
        simp only [Sum.elim_inr]
        omega
    · rintro (x | x) hx (y | y) hy hadj
      · exact hg' x (Finset.inl_mem_disjSum.1 hx) y (Finset.inl_mem_disjSum.1 hy) hadj
      · have := hg x (Finset.inl_mem_disjSum.1 hx)
        simp only [Sum.elim_inl, Sum.elim_inr]
        omega
      · have := hg y (Finset.inl_mem_disjSum.1 hy)
        simp only [Sum.elim_inl, Sum.elim_inr]
        omega
      · have := hk' x (Finset.inr_mem_disjSum.1 hx) y (Finset.inr_mem_disjSum.1 hy) hadj
        simp only [Sum.elim_inr]
        omega
    · rw [hcard, Finset.card_union_of_disjoint hdisj]
      simp only [Finset.card_empty] at ha ⊢
      omega
    · rw [hcard, Finset.card_union_of_disjoint hdisj]
      omega
  · refine ⟨X.disjSum ∅, ⟨Sum.elim g fun _ => 0, ?_, ?_⟩, ?_, ?_, fun h => absurd h h0⟩
    · rintro (x | y) hx
      · have := hg x (Finset.inl_mem_disjSum.1 hx)
        simp only [Sum.elim_inl]
        omega
      · simp at hx
    · rintro (x | x) hx (y | y) hy hadj
      · exact hg' x (Finset.inl_mem_disjSum.1 hx) y (Finset.inl_mem_disjSum.1 hy) hadj
      all_goals simp at hx hy
    · rintro (x | y) hx
      · exact hXS x (Finset.inl_mem_disjSum.1 hx)
      · simp at hx
    · rw [hcard]
      simpa using ha

lemma addLayer_colorable (h : G.Colorable b) : (addLayer G p N).Colorable (b + 1) := by
  obtain ⟨c⟩ := h
  have := (SimpleGraph.Coloring.mk (G := addLayer G p N)
    (Sum.elim (fun x => some (c x)) fun _ => none) (by
      rintro (x | i) (y | j) hxy
      · simpa using c.valid hxy
      · simp
      · simp
      · exact hxy.elim)).colorable
  simpa using this

lemma joined_colorable (h : G.Colorable b) (h' : D.Colorable t) :
    (joined G D).Colorable (b + t) := by
  obtain ⟨c⟩ := h
  obtain ⟨c'⟩ := h'
  have := (SimpleGraph.Coloring.mk (G := joined G D)
    (Sum.elim (fun x => Sum.inl (c x)) fun y => Sum.inr (c' y)) (by
      rintro (x | i) (y | j) hxy
      · simpa using c.valid hxy
      · simp
      · simp
      · simpa using c'.valid hxy)).colorable
  simpa using this

lemma cocolorable_iff {n : ℕ} : Cocolorable G n ↔ ∃ f : V → ℕ, (∀ x, f x < n) ∧
    ∀ i, (∀ x y, f x = i → f y = i → ¬ G.Adj x y) ∨
      ∀ x y, f x = i → f y = i → x ≠ y → G.Adj x y := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun x => c x, fun x => (c x).2, fun i => ?_⟩
    by_cases hi : i < n
    · refine (hc ⟨i, hi⟩).imp (fun h x y hx hy hxy => ?_) fun h x y hx hy hxy => ?_
      · have h1 : (G.induce {v | c v = ⟨i, hi⟩}).Adj ⟨x, Fin.ext hx⟩ ⟨y, Fin.ext hy⟩ := hxy
        rw [h] at h1
        exact h1
      · have h1 : (G.induce {v | c v = ⟨i, hi⟩}).Adj ⟨x, Fin.ext hx⟩ ⟨y, Fin.ext hy⟩ := by
          rw [h]
          simpa using hxy
        exact h1
    · exact Or.inl fun x y hx _ => absurd (hx ▸ (c x).2) hi
  · rintro ⟨f, hf, h⟩
    refine ⟨fun x => ⟨f x, hf x⟩, fun i => (h i).imp (fun h => ?_) fun h => ?_⟩
    · ext ⟨x, hx⟩ ⟨y, hy⟩
      simpa using h x y (congrArg Fin.val hx) (congrArg Fin.val hy)
    · ext ⟨x, hx⟩ ⟨y, hy⟩
      simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply, SimpleGraph.top_adj, ne_eq,
        Subtype.mk.injEq]
      exact ⟨fun h1 h2 => G.ne_of_adj h1 h2,
        h x y (congrArg Fin.val hx) (congrArg Fin.val hy)⟩

lemma addLayer_cocolorable (h : Cocolorable G a) : Cocolorable (addLayer G p N) (a + 1) := by
  rw [cocolorable_iff] at h ⊢
  obtain ⟨f, hf, h⟩ := h
  refine ⟨Sum.elim f fun _ => a, ?_, fun i => ?_⟩
  · rintro (x | z)
    · exact (hf x).trans (Nat.lt_succ_self a)
    · exact Nat.lt_succ_self a
  · by_cases hi : i = a
    · left
      rintro (x | z) (y | w) hx hy hadj
      · exact (hf x).ne (hx.trans hi)
      · exact (hf x).ne (hx.trans hi)
      · exact (hf y).ne (hy.trans hi)
      · exact hadj
    · refine (h i).imp (fun h => ?_) fun h => ?_
      · rintro (x | z) (y | w) hx hy hadj
        · exact h x y hx hy hadj
        · exact hi hy.symm
        · exact hi hx.symm
        · exact hadj
      · rintro (x | z) (y | w) hx hy hne
        · exact h x y hx hy (by simpa using hne)
        · exact absurd hy.symm hi
        · exact absurd hx.symm hi
        · exact absurd hx.symm hi

end general

def pentagon : SimpleGraph (Fin 5) where
  Adj i j := j = i + 1 ∨ i = j + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

lemma pentagon_two (c : Fin 5 → ℕ) (h : ∀ i, c i ≠ c (i + 1)) (q : ℕ) :
    ∃ i, c i ≠ c (i + 2) ∧ c i ≠ q ∧ c (i + 2) ≠ q := by
  by_contra hno
  push Not at hno
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have k0 := hno 0
  have k1 := hno 1
  have k2 := hno 2
  have k3 := hno 3
  have k4 := hno 4
  simp only [Fin.isValue, Fin.reduceAdd] at *
  omega

lemma pentagon_edge (c : Fin 5 → ℕ) (q : ℕ) (h : ∀ i, c i = q → c i ≠ c (i + 2)) :
    ∃ i, c i ≠ q ∧ c (i + 1) ≠ q := by
  by_contra hno
  push Not at hno
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have k0 := hno 0
  have k1 := hno 1
  have k2 := hno 2
  have k3 := hno 3
  have k4 := hno 4
  simp only [Fin.isValue, Fin.reduceAdd] at *
  omega

lemma pentagon_vertex (c : Fin 5 → ℕ) (q r : ℕ)
    (h : ∀ i, c i = q ∨ c i = r → c i ≠ c (i + 2)) : ∃ i, c i ≠ q ∧ c i ≠ r := by
  by_contra hno
  push Not at hno
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have k0 := hno 0
  have k1 := hno 1
  have k2 := hno 2
  have k3 := hno 3
  have k4 := hno 4
  simp only [Fin.isValue, Fin.reduceAdd] at *
  omega

lemma pentagon_three (f : Fin 5 → ℕ) (h : ∀ x y, pentagon.Adj x y → f x ≠ f y) :
    ∃ Y, PartColorable pentagon 2 Y ∧ 3 ≤ (Y.image f).card := by
  have h' : ∀ i, f i ≠ f (i + 1) := fun i => h i (i + 1) (Or.inl rfl)
  obtain ⟨j, hj, -⟩ := pentagon_two f h' 0
  refine ⟨{j, j + 1, j + 2}, ⟨fun y => if y = j + 1 then 1 else 0, ?_, ?_⟩, ?_⟩
  · intro x _
    dsimp only
    split_ifs <;> omega
  · have h : ∀ j : Fin 5, ∀ x ∈ ({j, j + 1, j + 2} : Finset (Fin 5)),
        ∀ y ∈ ({j, j + 1, j + 2} : Finset (Fin 5)), (y = x + 1 ∨ x = y + 1) →
          (if x = j + 1 then 1 else 0) ≠ if y = j + 1 then 1 else 0 := by decide
    exact h j
  · have h1 := h' j
    have h2 := h' (j + 1)
    rw [add_assoc, show (1 : Fin 5) + 1 = 2 from rfl] at h2
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton,
      Finset.card_eq_three.2 ⟨_, _, _, h1, hj, h2, rfl⟩]

lemma pentagon_cliqueFree : pentagon.CliqueFree 3 := by
  intro s hs
  have h : ∀ s : Finset (Fin 5), (∀ i ∈ s, ∀ j ∈ s, i ≠ j → j = i + 1 ∨ i = j + 1) →
      s.card ≠ 3 := by decide
  exact h s (fun i hi j hj hij => hs.1 hi hj hij) hs.2

lemma pentagon_clique : ∃ s, pentagon.IsNClique 2 s :=
  ⟨{0, 1}, by
    rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, by decide⟩
    simp [SimpleGraph.isClique_iff, Set.Pairwise, pentagon]⟩

lemma pentagon_colorable : pentagon.Colorable 3 :=
  ⟨SimpleGraph.Coloring.mk ![0, 1, 0, 1, 2] (by unfold pentagon; decide)⟩

abbrev SV := (Fin 5 ⊕ Fin 5) ⊕ Unit

def steiner : SimpleGraph SV :=
  attach (joined pentagon pentagon) fun _ => {.inl 0, .inr 0}

def sb : SV → SV → Bool
  | .inl (.inl i), .inl (.inl j) => j = i + 1 ∨ i = j + 1
  | .inl (.inl _), .inl (.inr _) => true
  | .inl (.inr _), .inl (.inl _) => true
  | .inl (.inr i), .inl (.inr j) => j = i + 1 ∨ i = j + 1
  | .inl (.inl i), .inr _ => i = 0
  | .inl (.inr i), .inr _ => i = 0
  | .inr _, .inl (.inl i) => i = 0
  | .inr _, .inl (.inr i) => i = 0
  | .inr _, .inr _ => false

lemma steiner_adj (x y : SV) : steiner.Adj x y ↔ sb x y = true := by
  rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
    simp [steiner, attach, joined, pentagon, sb]

lemma steiner_cliqueFree : steiner.CliqueFree 5 := by
  classical
  refine attach_cliqueFree (p := 3) (joined_cliqueFree (p := 1) (d := 2) pentagon_cliqueFree
    pentagon_cliqueFree) fun _ s hs _ => ?_
  have : s ⊆ {.inl 0, .inr 0} := fun x hx => by simpa using hs hx
  exact (Finset.card_le_card this).trans (by decide)

lemma steiner_clique : ∃ s, steiner.IsNClique 4 s :=
  attach_clique (joined_clique pentagon_clique pentagon_clique)

lemma steiner_colorable : steiner.Colorable 6 :=
  ⟨SimpleGraph.Coloring.mk
    (Sum.elim (Sum.elim ![0, 1, 0, 1, 2] ![3, 4, 3, 4, 5]) fun _ => 1) (by
      intro x y
      rw [steiner_adj]
      revert x y
      decide)⟩

lemma steiner_cover : ∃ g : SV → ℕ, (∀ x, g x < 3) ∧ ∀ x y, g x = g y → x ≠ y →
    steiner.Adj x y := by
  refine ⟨Sum.elim (Sum.elim ![0, 1, 1, 2, 2] ![0, 1, 1, 2, 2]) fun _ => 0, by decide, ?_⟩
  simp only [steiner_adj]
  decide

def side : Bool → Fin 5 → SV
  | true, i => .inl (.inl i)
  | false, i => .inl (.inr i)

def pick (s : Bool) (i j : Fin 5) : Finset SV :=
  {.inr (), side s i, side s (i + 2), side (!s) j, side (!s) (j + 1), side (!s) (j + 2)}

def paint (s : Bool) (j : Fin 5) : SV → ℕ
  | .inr _ => if j + 1 = 0 then 2 else 1
  | .inl (.inl x) => if s then 0 else if x = j + 1 then 1 else 2
  | .inl (.inr x) => if s then (if x = j + 1 then 1 else 2) else 0

lemma pick_part (s : Bool) (i j : Fin 5) : PartColorable steiner 3 (pick s i j) := by
  refine ⟨paint s j, ?_, ?_⟩
  · revert s i j
    decide
  · simp only [steiner_adj]
    have h : ∀ s i j, ∀ x ∈ pick s i j, ∀ y ∈ pick s i j,
        sb x y = false ∨ paint s j x ≠ paint s j y := by decide +kernel
    exact fun x hx y hy hxy => (h s i j x hx y hy).resolve_left (by simp [hxy])

lemma side_adj (s : Bool) (i : Fin 5) : steiner.Adj (side s i) (side s (i + 1)) := by
  rw [steiner_adj]
  revert s i
  decide

lemma side_cross (s : Bool) (i j : Fin 5) : steiner.Adj (side s i) (side (!s) j) := by
  rw [steiner_adj]
  revert s i j
  decide

lemma side_far (s : Bool) (i : Fin 5) : ¬ steiner.Adj (side s i) (side s (i + 2)) ∧
    side s i ≠ side s (i + 2) := by
  rw [steiner_adj]
  revert s i
  decide

lemma six_colors {f : SV → ℕ} (hf : ∀ x y, steiner.Adj x y → f x ≠ f y) {s : Bool}
    (hs : ∀ j, f (side (!s) j) ≠ f (.inr ())) :
    ∃ i j, 6 ≤ ((pick s i j).image f).card := by
  obtain ⟨i, h1, h2, h3⟩ := pentagon_two (fun i => f (side s i))
    (fun i => hf _ _ (side_adj s i)) (f (.inr ()))
  obtain ⟨j, h4, -⟩ := pentagon_two (fun i => f (side (!s) i))
    (fun i => hf _ _ (side_adj (!s) i)) 0
  have h5 := hf _ _ (side_adj (!s) j)
  have h6 := hf _ _ (side_adj (!s) (j + 1))
  rw [add_assoc, show (1 : Fin 5) + 1 = 2 from rfl] at h6
  have hx := fun i j => hf _ _ (side_cross s i j)
  refine ⟨i, j, le_of_eq ?_⟩
  simp only [pick, Finset.image_insert, Finset.image_singleton]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_eq_three.2 ⟨_, _, _, h5, h4, h6, rfl⟩]
  · simp [hx]
  · simp [hx, h1]
  · simp [Ne.symm h2, Ne.symm h3, fun j => Ne.symm (hs j)]

lemma steiner_rich (N : ℕ) : Rich steiner 3 3 6 N := by
  classical
  intro f S _ hc hi
  by_cases h0 : S = ∅
  · subst h0
    have hf : ∀ x y, steiner.Adj x y → f x ≠ f y := fun x y hxy he => hi x y he (by simp) hxy
    have : ∃ s, ∀ j, f (side (!s) j) ≠ f (.inr ()) := by
      by_contra hno
      push Not at hno
      obtain ⟨i, hi'⟩ := hno true
      obtain ⟨j, hj⟩ := hno false
      exact hf _ _ (side_cross true j i) (hj.trans hi'.symm)
    obtain ⟨s, hs⟩ := this
    obtain ⟨i, j, h6⟩ := six_colors hf hs
    exact ⟨_, pick_part s i j, by simp, by omega, fun _ => h6⟩
  · have hfar : ∀ i, f (side true i) ∈ S → f (side true i) ≠ f (side true (i + 2)) :=
      fun i hS he => (side_far true i).1 (hc _ _ he hS (side_far true i).2)
    have hone : ∀ x : SV, PartColorable steiner 3 {x} := fun x =>
      ⟨fun _ => 0, by simp, by simp⟩
    have h1 := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
    rcases (by omega : S.card = 1 ∨ S.card = 2 ∨ 3 ≤ S.card) with h | h | h
    · obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 h
      obtain ⟨i, hi1, hi2⟩ := pentagon_edge (fun i => f (side true i)) q
        fun i hq => hfar i (by simp [hq])
      have hne : f (side true i) ≠ f (side true (i + 1)) := fun he =>
        hi _ _ he (by simpa using hi1) (side_adj true i)
      refine ⟨{side true i, side true (i + 1)},
        ⟨fun x => if x = side true i then 0 else 1, ?_, ?_⟩, ?_, ?_, fun h => absurd h h0⟩
      · intro x _
        dsimp only
        split_ifs <;> omega
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have := steiner.ne_of_adj hxy
        have h2 := steiner.ne_of_adj (side_adj true i)
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [h2.symm]
      · simp [hi1, hi2]
      · rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair hne]
        simp
    · obtain ⟨q, r, -, rfl⟩ := Finset.card_eq_two.1 h
      obtain ⟨i, hi1, hi2⟩ := pentagon_vertex (fun i => f (side true i)) q r
        fun i hq => hfar i (by simpa using hq)
      refine ⟨{side true i}, hone _, by simp [hi1, hi2], ?_, fun h => absurd h h0⟩
      rw [h]
      simp
    · exact ⟨∅, ⟨fun _ => 0, by simp, by simp⟩, by simp, by omega, fun h => absurd h h0⟩

def Base (p m : ℕ) (G : SimpleGraph V) : Prop :=
  G.CliqueFree (p + 2) ∧ (∃ s, G.IsNClique (p + 1) s) ∧ G.Colorable m ∧
    (∃ g : V → ℕ, (∀ x, g x < 3) ∧ ∀ x y, g x = g y → x ≠ y → G.Adj x y) ∧
    ∀ N, Rich G p 3 m N

lemma base_joined {G : SimpleGraph V} {D : SimpleGraph W} {p m d t : ℕ} (h : Base p m G)
    (h1 : D.CliqueFree (d + 1)) (h2 : ∃ s, D.IsNClique d s) (h3 : D.Colorable t)
    (h4 : ∃ g : W → ℕ, (∀ x, g x < 3) ∧ ∀ x y, g x = g y → x ≠ y → D.Adj x y)
    (h5 : ∀ f : W → ℕ, (∀ x y, D.Adj x y → f x ≠ f y) →
      ∃ Y, PartColorable D d Y ∧ t ≤ (Y.image f).card) :
    Base (p + d) (m + t) (joined G D) := by
  obtain ⟨k1, k2, k3, ⟨g, hg, hg'⟩, k5⟩ := h
  obtain ⟨g', hg1, hg1'⟩ := h4
  refine ⟨joined_cliqueFree k1 h1, ?_, joined_colorable k3 h3, ⟨Sum.elim g g', ?_, ?_⟩,
    fun N => joined_rich (k5 N) h5⟩
  · obtain ⟨s, hs⟩ := joined_clique k2 h2
    exact ⟨s, by rwa [show p + d + 1 = p + 1 + d by omega]⟩
  · rintro (x | x)
    exacts [hg x, hg1 x]
  · rintro (x | x) (y | y) hxy hne
    · exact hg' x y hxy (by simpa using hne)
    · trivial
    · trivial
    · exact hg1' x y hxy (by simpa using hne)

lemma exists_base (r : ℕ) : ∀ e ≤ 1, ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    Base (2 * r + e + 3) (3 * r + e + 6) G := by
  induction r with
  | zero =>
    have h0 : Base 3 6 steiner :=
      ⟨steiner_cliqueFree, steiner_clique, steiner_colorable, steiner_cover, steiner_rich⟩
    intro e he
    interval_cases e
    · exact ⟨SV, inferInstance, steiner, h0⟩
    · refine ⟨SV ⊕ Unit, inferInstance, joined steiner ⊥,
        base_joined (p := 3) (m := 6) (d := 1) (t := 1) h0 ?_ ?_ ?_ ?_ ?_⟩
      · exact SimpleGraph.cliqueFree_of_card_lt (by simp)
      · exact ⟨{()}, by simp⟩
      · exact ⟨SimpleGraph.Coloring.mk (fun _ => 0) (by simp)⟩
      · exact ⟨fun _ => 0, by simp, fun x y _ h => absurd rfl h⟩
      · exact fun f _ => ⟨{()}, ⟨fun _ => 0, by simp, by simp⟩, by simp⟩
  | succ r ih =>
    intro e he
    obtain ⟨V, hV, G, hG⟩ := ih e he
    refine ⟨V ⊕ Fin 5, inferInstance, joined G pentagon, ?_⟩
    rw [show 2 * (r + 1) + e + 3 = 2 * r + e + 3 + 2 by omega,
      show 3 * (r + 1) + e + 6 = 3 * r + e + 6 + 3 by omega]
    refine base_joined hG pentagon_cliqueFree pentagon_clique pentagon_colorable
      ⟨![0, 0, 1, 1, 2], by decide, ?_⟩ pentagon_three
    unfold pentagon
    decide

lemma exists_layers {G : SimpleGraph V} [Finite V] {p m : ℕ} (hp : 1 ≤ p) (h : Base p m G)
    (N j : ℕ) : ∃ (W : Type) (_ : Finite W) (F : SimpleGraph W), N ≤ Nat.card W ∧
      F.CliqueFree (p + 2) ∧ (∃ s, F.IsNClique (p + 1) s) ∧ F.Colorable (m + (j + 1)) ∧
      Cocolorable F (3 + (j + 1)) ∧ Rich F p (3 + (j + 1)) (m + (j + 1)) N := by
  classical
  have key : ∀ {U : Type} [Finite U] {F : SimpleGraph U} {a b : ℕ}, F.CliqueFree (p + 2) →
      (∃ s, F.IsNClique (p + 1) s) → F.Colorable b → Cocolorable F a → Rich F p a b N →
      ∃ (W : Type) (_ : Finite W) (F : SimpleGraph W), N ≤ Nat.card W ∧
        F.CliqueFree (p + 2) ∧ (∃ s, F.IsNClique (p + 1) s) ∧ F.Colorable (b + 1) ∧
        Cocolorable F (a + 1) ∧ Rich F p (a + 1) (b + 1) N := by
    intro U _ F a b h1 h2 h3 h4 h5
    refine ⟨_, inferInstance, addLayer F p N, ?_, addLayer_cliqueFree h1, attach_clique h2,
      addLayer_colorable h3, addLayer_cocolorable h4, addLayer_rich hp h5⟩
    have := Nat.card_le_card_of_injective
      (fun l : Fin N => (Sum.inr (⟨∅, ⟨fun _ => 0, by simp, by simp⟩⟩, l) :
        U ⊕ {A : Finset U // PartColorable F p A} × Fin N)) (fun l l' h => by simpa using h)
    simpa using this
  induction j with
  | zero =>
    obtain ⟨h1, h2, h3, ⟨g, hg, hg'⟩, h5⟩ := h
    exact key h1 h2 h3 (cocolorable_iff.2 ⟨g, hg, fun i => Or.inr fun x y hx hy =>
      hg' x y (hx.trans hy.symm)⟩) (h5 N)
  | succ j ih =>
    obtain ⟨W, _, F, -, h1, h2, h3, h4, h5⟩ := ih
    exact key h1 h2 h3 h4 h5

lemma rich_lower {G : SimpleGraph V} {p a b N n : ℕ} (h : Rich G p a b N) (haN : a ≤ N)
    (hn : Cocolorable G n) : a ≤ n := by
  classical
  by_contra hlt
  obtain ⟨f, hf, hcl⟩ := cocolorable_iff.1 hn
  let S := (Finset.range n).filter fun i => ¬ ∀ x y, f x = i → f y = i → ¬ G.Adj x y
  have hSn : S.card ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  obtain ⟨X, -, hXS, ha, -⟩ := h f S (by omega)
    (fun x y hxy hS => ((hcl (f x)).resolve_left (Finset.mem_filter.1 hS).2) x y rfl hxy.symm)
    (fun x y hxy hS => by
      by_contra hadj
      exact hS (Finset.mem_filter.2 ⟨by simpa using hf x, fun hall => hall x y rfl hxy.symm hadj⟩))
  have hdisj : Disjoint (X.image f) S := by
    rw [Finset.disjoint_left]
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
    exact hXS x hx
  have : (X.image f ∪ S).card ≤ n := by
    refine (Finset.card_le_card (t := Finset.range n) fun q hq => ?_).trans (by simp)
    rcases Finset.mem_union.1 hq with hq | hq
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
      simpa using hf x
    · exact (Finset.mem_filter.1 hq).1
  rw [Finset.card_union_of_disjoint hdisj] at this
  omega

lemma rich_colorable {G : SimpleGraph V} {p a b N n : ℕ} (h : Rich G p a b N) (hN : 0 < N)
    (hn : G.Colorable n) : b ≤ n := by
  classical
  obtain ⟨c⟩ := hn
  obtain ⟨X, -, -, -, hb⟩ := h (fun x => c x) ∅ (by simpa using hN) (by simp)
    (fun x y hxy _ hadj => c.valid hadj (Fin.ext hxy))
  refine (hb rfl).trans ((Finset.card_le_card (t := Finset.range n) fun q hq => ?_).trans (by simp))
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
  simp

lemma cocolorable_iso {G : SimpleGraph V} {F : SimpleGraph W} (e : G ≃g F) {n : ℕ}
    (h : Cocolorable G n) : Cocolorable F n := by
  rw [cocolorable_iff] at h ⊢
  obtain ⟨f, hf, h⟩ := h
  refine ⟨fun x => f (e.symm x), fun x => hf _, fun i => (h i).imp (fun h x y hx hy hxy => ?_)
    fun h x y hx hy hxy => ?_⟩
  · exact h _ _ hx hy (e.symm.map_adj_iff.2 hxy)
  · exact e.symm.map_adj_iff.1 (h _ _ hx hy (e.symm.injective.ne hxy))

theorem gap_general (n k M : ℕ) (hn : 5 ≤ n) (hk : 4 ≤ k) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)), M ≤ m ∧ G.cliqueNum = n - 1 ∧
      cochromaticNumber G = k ∧ G.chromaticNumber = k + (3 * (n - 3) / 2 : ℕ) := by
  classical
  obtain ⟨V, _, B, hB⟩ := exists_base ((n - 5) / 2) ((n - 5) % 2) (by omega)
  obtain ⟨W, _, F, hcard, h1, h2, h3, h4, h5⟩ :=
    exists_layers (by omega) hB (M + k) (k - 4)
  have := Fintype.ofFinite W
  let e := F.overFinIso (rfl : Fintype.card W = Fintype.card W)
  rw [Nat.card_eq_fintype_card] at hcard
  have hw : 2 * ((n - 5) / 2) + (n - 5) % 2 + 3 + 1 = n - 1 := by omega
  have ha : 3 + (k - 4 + 1) = k := by omega
  have hb : 3 * ((n - 5) / 2) + (n - 5) % 2 + 6 + (k - 4 + 1) = k + 3 * (n - 3) / 2 := by omega
  rw [hw] at h2
  rw [ha] at h4 h5
  rw [hb] at h3 h5
  refine ⟨Fintype.card W, F.overFin rfl, by omega, le_antisymm ?_ ?_, le_antisymm ?_ ?_, ?_⟩
  · obtain ⟨s, hs⟩ := (F.overFin rfl).exists_isNClique_cliqueNum
    have h1' := h1.comap e.symm.toCopy.isContained
    have := clique_card_free h1' hs.1
    rw [hs.2] at this
    omega
  · obtain ⟨s, hs⟩ := h2
    have := (hs.map (f := e.toEquiv.toEmbedding)).mono (H := F.overFin rfl) (by
      rintro _ _ ⟨-, x, y, hxy, rfl, rfl⟩
      exact e.map_adj_iff.2 hxy)
    rw [← this.2]
    exact this.1.card_le_cliqueNum
  · exact iInf₂_le k (cocolorable_iso e h4)
  · refine le_iInf₂ fun i hi => ?_
    exact_mod_cast rich_lower h5 (by omega) (cocolorable_iso e.symm hi)
  · have hu : (F.overFin rfl).Colorable (k + 3 * (n - 3) / 2) := h3.of_hom e.symm.toHom
    rw [← Nat.cast_add]
    refine le_antisymm (SimpleGraph.chromaticNumber_le_iff_colorable.2 hu) ?_
    by_contra hlt
    obtain ⟨i, hi⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt (not_le.1 hlt))
    rw [← hi] at hlt
    have := rich_colorable h5 (by omega)
      ((SimpleGraph.chromaticNumber_le_iff_colorable.1 hi.symm.le).of_hom e.toHom)
    exact hlt (by exact_mod_cast this)

theorem gap_three (k M : ℕ) (hk : 4 ≤ k) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)), M ≤ m ∧ G.cliqueNum = 4 ∧
      cochromaticNumber G = k ∧ G.chromaticNumber = k + 3 := by
  obtain ⟨m, G, h1, h2, h3, h4⟩ := gap_general 5 k M le_rfl hk
  exact ⟨m, G, h1, h2, h3, by simpa using h4⟩

end Erdos762.CochromaticGap
