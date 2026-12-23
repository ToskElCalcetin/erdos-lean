import Mathlib

open Finset

section

set_option linter.unusedSectionVars false

namespace Erdos167.WeightedFourColorableStability.Szestopalow322

section Homology

open scoped Classical

variable {V : Type*} [Fintype V]

noncomputable def bd (z : Finset V → ZMod 2) (s : Finset V) : ZMod 2 :=
  ∑ v, if v ∈ s then 0 else z (insert v s)

noncomputable def cone (x : V) (z : Finset V → ZMod 2) (s : Finset V) : ZMod 2 :=
  if x ∈ s then z (s.erase x) else 0

def Ind (G : SimpleGraph V) (W s : Finset V) : Prop :=
  s ⊆ W ∧ ∀ x ∈ s, ∀ y ∈ s, ¬G.Adj x y

def Chain (G : SimpleGraph V) (W : Finset V) (i : ℕ) (z : Finset V → ZMod 2) : Prop :=
  ∀ s, z s ≠ 0 → Ind G W s ∧ #s = i

def Acy (G : SimpleGraph V) (W : Finset V) (k : ℕ) : Prop :=
  ∀ i < k, ∀ z, Chain G W i z → bd z = 0 → ∃ w, Chain G W (i + 1) w ∧ bd w = z

noncomputable def explode (G : SimpleGraph V) (W : Finset V) (x y : V) : Finset V :=
  W.filter fun v => ¬G.Adj x v ∧ ¬G.Adj y v

noncomputable def edgesIn (G : SimpleGraph V) (W : Finset V) : Finset (V × V) :=
  univ.filter fun p => p.1 ∈ W ∧ p.2 ∈ W ∧ G.Adj p.1 p.2

theorem mem_edgesIn {G : SimpleGraph V} {W : Finset V} {p : V × V} :
    p ∈ edgesIn G W ↔ p.1 ∈ W ∧ p.2 ∈ W ∧ G.Adj p.1 p.2 := by simp [edgesIn]

theorem mem_explode {G : SimpleGraph V} {W : Finset V} {x y v : V} :
    v ∈ explode G W x y ↔ v ∈ W ∧ ¬G.Adj x v ∧ ¬G.Adj y v := by simp [explode]

theorem self_add (z : Finset V → ZMod 2) : z + z = 0 := by
  funext s; exact CharTwo.add_self_eq_zero _

theorem bd_add (a b : Finset V → ZMod 2) : bd (a + b) = bd a + bd b := by
  funext s
  simp only [bd, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by split_ifs <;> simp

theorem cone_add (x : V) (a b : Finset V → ZMod 2) : cone x (a + b) = cone x a + cone x b := by
  funext s
  simp only [cone, Pi.add_apply]
  split_ifs <;> simp

theorem cone_zero (x : V) : cone x (0 : Finset V → ZMod 2) = 0 := by
  funext s; simp [cone]

theorem cone_cone (x : V) (z : Finset V → ZMod 2) : cone x (cone x z) = 0 := by
  funext s; simp [cone]

theorem bd_cone (x : V) (z : Finset V → ZMod 2) (hz : ∀ s, x ∈ s → z s = 0) :
    bd (cone x z) = z + cone x (bd z) := by
  funext s
  simp only [Pi.add_apply]
  by_cases hx : x ∈ s
  · rw [hz s hx, zero_add]
    simp only [cone, bd, ite_eq_left hx]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ s
    · by_cases hvx : v = x
      · subst hvx
        simp [hv, insert_erase hv, hz s hv]
      · simp [hv, hvx]
    · have hvx : v ≠ x := fun h => hv (h ▸ hx)
      simp [hv, hx, erase_insert_of_ne hvx]
  · have h1 : cone x (bd z) s = 0 := by simp [cone, hx]
    rw [h1, add_zero, bd, sum_eq_single x]
    · simp [cone, hx]
    · intro v _ hv
      simp [cone, hx, Ne.symm hv]
    · simp

theorem isolated (G : SimpleGraph V) (W : Finset V) (v : V) (hv : v ∈ W)
    (h : ∀ u ∈ W, ¬G.Adj v u) (k : ℕ) : Acy G W k := by
  intro i _ z hz hb
  let z0 : Finset V → ZMod 2 := fun s => if v ∈ s then 0 else z s
  let z1 : Finset V → ZMod 2 := fun s => if v ∈ s then 0 else z (insert v s)
  have hd : z = z0 + cone v z1 := by
    funext s
    by_cases hs : v ∈ s <;> simp [z0, z1, cone, hs]
  have h0 : ∀ s, v ∈ s → z0 s = 0 := fun s hs => by simp [z0, hs]
  have h1 : ∀ s, v ∈ s → z1 s = 0 := fun s hs => by simp [z1, hs]
  have hb' : bd z0 + (z1 + cone v (bd z1)) = 0 := by rw [← bd_cone v z1 h1, ← bd_add, ← hd, hb]
  have hc : cone v (bd z0) = cone v z1 := by
    have := congrArg (cone v) hb'
    rw [cone_add, cone_add, cone_cone, add_zero, cone_zero] at this
    calc _ = cone v (bd z0) + (cone v z1 + cone v z1) := by rw [self_add, add_zero]
      _ = _ := by rw [← add_assoc, this, zero_add]
  refine ⟨cone v z0, fun s hs => ?_, by rw [bd_cone v z0 h0, hc, ← hd]⟩
  have hvs : v ∈ s := by by_contra hvs; simp [cone, hvs] at hs
  have hs' : z (s.erase v) ≠ 0 := by simpa [cone, hvs, z0] using hs
  obtain ⟨⟨a, b⟩, c⟩ := hz _ hs'
  have hW : s ⊆ W := fun u hu => by
    by_cases huv : u = v
    · exact huv ▸ hv
    · exact a (mem_erase.2 ⟨huv, hu⟩)
  refine ⟨⟨hW, fun x hx y hy hxy => ?_⟩, by rw [← c, card_erase_add_one hvs]⟩
  by_cases hxv : x = v
  · exact h y (hW hy) (hxv ▸ hxy)
  · by_cases hyv : y = v
    · exact h x (hW hx) (hyv ▸ hxy.symm)
    · exact b x (mem_erase.2 ⟨hxv, hx⟩) y (mem_erase.2 ⟨hyv, hy⟩) hxy

def DeleteOrExplode (V : Type*) [Fintype V] : Prop :=
  ∀ (G : SimpleGraph V) (W : Finset V) (x y : V) (k : ℕ), x ∈ W → y ∈ W → G.Adj x y →
    Acy (G.deleteEdges {s(x, y)}) W k → Acy G (explode G W x y) (k - 1) → Acy G W k

end Homology

section TwinGraph

open scoped Classical

section Twin

variable {E B C : Type*} [Fintype E]

def twin (b : E → B) (c : E → C) : SimpleGraph (E × Bool) where
  Adj p q := (p.2 = q.2 ∧ p.1 ≠ q.1 ∧ (b p.1 = b q.1 ∨ c p.1 = c q.1)) ∨
    (p.2 ≠ q.2 ∧ b p.1 = b q.1 ∧ c p.1 = c q.1)
  symm := ⟨by
    rintro p q (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩)
    · exact .inl ⟨h.symm, h1.symm, h2.imp Eq.symm Eq.symm⟩
    · exact .inr ⟨h.symm, h1.symm, h2.symm⟩⟩
  loopless := ⟨by rintro p (⟨-, h, -⟩ | ⟨h, -⟩) <;> exact h rfl⟩

theorem twin_acy (hD : DeleteOrExplode (E × Bool)) (b : E → B) (c : E → C) (M : Finset E)
    (hM : ∀ e ∈ M, ∀ f ∈ M, b e = b f ∨ c e = c f → e = f) (n : ℕ) :
    ∀ (G : SimpleGraph (E × Bool)) (W : Finset (E × Bool)) (k : ℕ), G ≤ twin b c →
      #(edgesIn G W) = n → 2 * k ≤ #(W.filter fun p => p.1 ∈ M) → Acy G W k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G W k hG hn hk
  have step : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → ∀ S : Finset (E × Bool), #S ≤ 2 →
      (∀ p ∈ W, p.1 ∈ M → G.Adj x p ∨ G.Adj y p → p ∈ S) → Acy G W k := by
    intro x hx y hy hxy S hS hSp
    have hmem : (x, y) ∈ edgesIn G W := mem_edgesIn.2 ⟨hx, hy, hxy⟩
    refine hD G W x y k hx hy hxy (ih _ ?_ _ W k ?_ rfl hk) (ih _ ?_ G _ (k - 1) hG rfl ?_)
    · rw [← hn]
      refine card_lt_card (ssubset_iff_of_subset ?_ |>.2 ⟨(x, y), hmem, ?_⟩)
      · intro p hp
        obtain ⟨h1, h2, h3⟩ := mem_edgesIn.1 hp
        exact mem_edgesIn.2 ⟨h1, h2, (SimpleGraph.deleteEdges_adj.1 h3).1⟩
      · intro hp
        obtain ⟨h1, h2, h3⟩ := mem_edgesIn.1 hp
        exact (SimpleGraph.deleteEdges_adj.1 h3).2 rfl
    · exact fun p q h => hG (SimpleGraph.deleteEdges_adj.1 h).1
    · rw [← hn]
      refine card_lt_card (ssubset_iff_of_subset ?_ |>.2 ⟨(x, y), hmem, ?_⟩)
      · intro p hp
        obtain ⟨h1, h2, h3⟩ := mem_edgesIn.1 hp
        exact mem_edgesIn.2 ⟨(mem_explode.1 h1).1, (mem_explode.1 h2).1, h3⟩
      · intro hp
        obtain ⟨h1, h2, h3⟩ := mem_edgesIn.1 hp
        exact (mem_explode.1 h2).2.1 hxy
    · have h1 : (W.filter fun p => p.1 ∈ M) ⊆ ((explode G W x y).filter fun p => p.1 ∈ M) ∪ S := by
        intro p hp
        obtain ⟨h1, h2⟩ := mem_filter.1 hp
        by_cases h3 : G.Adj x p ∨ G.Adj y p
        · exact mem_union_right _ (hSp p h1 h2 h3)
        · exact mem_union_left _ (mem_filter.2 ⟨mem_explode.2 ⟨h1, not_or.1 h3⟩, h2⟩)
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      omega
  by_cases h1 : ∃ x ∈ W, ∃ y ∈ W, G.Adj x y ∧ x.2 ≠ y.2 ∧ ∃ m ∈ M, b m = b x.1 ∧ c m = c x.1
  · obtain ⟨x, hx, y, hy, hxy, h2, m, hm, hmb, hmc⟩ := h1
    have hy' : b m = b y.1 ∧ c m = c y.1 := by
      rcases hG hxy with h | h
      · exact (h2 h.1).elim
      · exact ⟨hmb.trans h.2.1, hmc.trans h.2.2⟩
    refine step x hx y hy hxy {(m, true), (m, false)} card_le_two fun p _ hpM hp => ?_
    have hpm : m = p.1 := by
      rcases hp with hp | hp
      · rcases hG hp with h | h
        · exact hM m hm _ hpM (h.2.2.imp hmb.trans hmc.trans)
        · exact hM m hm _ hpM (.inl (hmb.trans h.2.1))
      · rcases hG hp with h | h
        · exact hM m hm _ hpM (h.2.2.imp hy'.1.trans hy'.2.trans)
        · exact hM m hm _ hpM (.inl (hy'.1.trans h.2.1))
    obtain ⟨e, i⟩ := p
    subst hpm
    cases i <;> simp
  · have key : ∀ x ∈ W, ∀ p ∈ W, p.1 ∈ M → G.Adj x p → x.2 = p.2 ∧ x.1 ≠ p.1 ∧
        (b x.1 = b p.1 ∨ c x.1 = c p.1) := by
      intro x hx p hp hpM h
      rcases hG h with h2 | h2
      · exact h2
      · exact (h1 ⟨x, hx, p, hp, h, h2.1, p.1, hpM, h2.2.1.symm, h2.2.2.symm⟩).elim
    by_cases h2 : ∃ x ∈ W, x.1 ∈ M ∧ ∃ y ∈ W, G.Adj x y
    · obtain ⟨x, hx, hxM, y, hy, hxy⟩ := h2
      refine step x hx y hy hxy
        ((univ.filter fun p : E × Bool => p.1 ∈ M ∧ p.2 = y.2 ∧ b y.1 = b p.1) ∪
          (univ.filter fun p : E × Bool => p.1 ∈ M ∧ p.2 = y.2 ∧ c y.1 = c p.1)) ?_ ?_
      · refine (card_union_le _ _).trans (Nat.add_le_add (b := 1) (d := 1) ?_ ?_) <;>
          refine card_le_one.2 fun p hp q hq => ?_ <;>
          obtain ⟨-, p1, p2, p3⟩ := mem_filter.1 hp <;>
          obtain ⟨-, q1, q2, q3⟩ := mem_filter.1 hq
        · exact Prod.ext (hM _ p1 _ q1 (.inl (p3.symm.trans q3))) (p2.trans q2.symm)
        · exact Prod.ext (hM _ p1 _ q1 (.inr (p3.symm.trans q3))) (p2.trans q2.symm)
      · intro p hp hpM h
        rcases h with h | h
        · obtain ⟨-, h3, h4⟩ := key x hx p hp hpM h
          exact (h3 (hM _ hxM _ hpM h4)).elim
        · obtain ⟨h3, -, h4⟩ := key y hy p hp hpM h
          rcases h4 with h4 | h4
          · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hpM, h3.symm, h4⟩)
          · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hpM, h3.symm, h4⟩)
    · by_cases h3 : (W.filter fun p => p.1 ∈ M).Nonempty
      · obtain ⟨p, hp⟩ := h3
        obtain ⟨hpW, hpM⟩ := mem_filter.1 hp
        exact isolated G W p hpW (fun u hu h => h2 ⟨p, hpW, hpM, u, hu, h⟩) k
      · rw [not_nonempty_iff_eq_empty.1 h3, card_empty] at hk
        intro i hi
        omega

end Twin

section Konig

variable {E B C : Type*}

theorem hall_side (b : E → B) (c : E → C) (F : Finset E) (X : Finset B) (Y : Finset C)
    (hc : ∀ e ∈ F, b e ∈ X ∨ c e ∈ Y)
    (hmin : ∀ (X' : Finset B) (Y' : Finset C), (∀ e ∈ F, b e ∈ X' ∨ c e ∈ Y') →
      #X + #Y ≤ #X' + #Y') :
    ∃ f : X → E, ∀ x, f x ∈ F ∧ b (f x) = x ∧ c (f x) ∉ Y ∧
      ∀ x', c (f x) = c (f x') → x = x' := by
  let T : X → Finset C := fun x => (F.filter fun e => b e = x ∧ c e ∉ Y).image c
  have h1 : ∀ A : Finset X, #A ≤ #(A.biUnion T) := by
    intro A
    have h := hmin (X \ A.map (Function.Embedding.subtype _)) (Y ∪ A.biUnion T) (by
      intro e he
      by_cases hY : c e ∈ Y
      · exact .inr (mem_union_left _ hY)
      · have hX := (hc e he).resolve_right hY
        by_cases hA : (⟨_, hX⟩ : X) ∈ A
        · exact .inr (mem_union_right _ (mem_biUnion.2 ⟨_, hA, mem_image.2
            ⟨e, mem_filter.2 ⟨he, rfl, hY⟩, rfl⟩⟩))
        · refine .inl (mem_sdiff.2 ⟨hX, fun h => ?_⟩)
          obtain ⟨x, hx, hx'⟩ := mem_map.1 h
          have : x = ⟨_, hX⟩ := Subtype.ext hx'
          exact hA (this ▸ hx))
    have h2 := card_sdiff_add_card_eq_card (s := A.map (Function.Embedding.subtype _)) (t := X) (by
      intro x hx
      obtain ⟨y, -, rfl⟩ := mem_map.1 hx
      exact y.2)
    rw [card_map] at h2
    have h3 := card_union_le Y (A.biUnion T)
    omega
  obtain ⟨φ, hφ, hφ'⟩ := (all_card_le_biUnion_card_iff_exists_injective T).1 h1
  have h2 : ∀ x : X, ∃ e, e ∈ F ∧ b e = x ∧ c e ∉ Y ∧ c e = φ x := by
    intro x
    obtain ⟨e, he, h⟩ := mem_image.1 (hφ' x)
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 he
    exact ⟨e, h1, h2, h3, h⟩
  choose f hf using h2
  exact ⟨f, fun x => ⟨(hf x).1, (hf x).2.1, (hf x).2.2.1, fun x' h =>
    hφ (((hf x).2.2.2).symm.trans (h.trans (hf x').2.2.2))⟩⟩

theorem konig (b : E → B) (c : E → C) (F : Finset E) :
    ∃ M ⊆ F, (∀ e ∈ M, ∀ f ∈ M, b e = b f ∨ c e = c f → e = f) ∧
      ∃ (X : Finset B) (Y : Finset C), #X + #Y ≤ #M ∧ ∀ e ∈ F, b e ∈ X ∨ c e ∈ Y := by
  let R : ℕ → Prop := fun n => ∃ (X : Finset B) (Y : Finset C),
    (∀ e ∈ F, b e ∈ X ∨ c e ∈ Y) ∧ #X + #Y = n
  have hR : ∃ n, R n := ⟨_, F.image b, ∅, fun e he => .inl (mem_image_of_mem _ he), rfl⟩
  obtain ⟨X, Y, hc, hn⟩ := Nat.find_spec hR
  have hmin : ∀ (X' : Finset B) (Y' : Finset C), (∀ e ∈ F, b e ∈ X' ∨ c e ∈ Y') →
      #X + #Y ≤ #X' + #Y' := fun X' Y' h => hn ▸ Nat.find_min' hR ⟨X', Y', h, rfl⟩
  obtain ⟨f, hf⟩ := hall_side b c F X Y hc hmin
  obtain ⟨g, hg⟩ := hall_side c b F Y X (fun e he => (hc e he).symm) (fun Y' X' h => by
    have := hmin X' Y' fun e he => (h e he).symm
    omega)
  have hfi : Function.Injective f := fun x x' h => (hf x).2.2.2 x' (congrArg c h)
  have hgi : Function.Injective g := fun x x' h => (hg x).2.2.2 x' (congrArg b h)
  refine ⟨univ.image f ∪ univ.image g, ?_, ?_, X, Y, ?_, hc⟩
  · intro e he
    rcases mem_union.1 he with h | h <;> obtain ⟨x, -, rfl⟩ := mem_image.1 h
    exacts [(hf x).1, (hg x).1]
  · have key : ∀ x y, ¬(b (f x) = b (g y) ∨ c (f x) = c (g y)) := by
      rintro x y (h | h)
      · rw [(hf x).2.1] at h; exact (hg y).2.2.1 (h ▸ x.2)
      · rw [(hg y).2.1] at h; exact (hf x).2.2.1 (h ▸ y.2)
    intro e he e' he' h
    rcases mem_union.1 he with he | he <;> rcases mem_union.1 he' with he' | he' <;>
      obtain ⟨x, -, rfl⟩ := mem_image.1 he <;> obtain ⟨y, -, rfl⟩ := mem_image.1 he'
    · rcases h with h | h
      · rw [(hf x).2.1, (hf y).2.1] at h; rw [Subtype.ext h]
      · rw [(hf x).2.2.2 y h]
    · exact (key _ _ h).elim
    · exact (key _ _ (h.imp Eq.symm Eq.symm)).elim
    · rcases h with h | h
      · rw [(hg x).2.2.2 y h]
      · rw [(hg x).2.1, (hg y).2.1] at h; rw [Subtype.ext h]
  · rw [card_union_of_disjoint, card_image_of_injective _ hfi, card_image_of_injective _ hgi]
    · simp
    · refine disjoint_left.2 fun e he he' => ?_
      obtain ⟨x, -, rfl⟩ := mem_image.1 he
      obtain ⟨y, -, h⟩ := mem_image.1 he'
      have := (hf x).2.1
      rw [← h] at this
      exact (hg y).2.2.1 (this ▸ x.2)

end Konig

end TwinGraph

section Statement

universe u

def Disj {A B C : Type u} (e f : A × B × C) : Prop :=
  e.1 ≠ f.1 ∧ e.2.1 ≠ f.2.1 ∧ e.2.2 ≠ f.2.2

def IsMatching {A B C : Type u} (M : Finset (A × B × C)) : Prop :=
  (M : Set (A × B × C)).Pairwise Disj

def IsCover {A B C : Type u} (H : Finset (A × B × C)) (S : Finset (A ⊕ B ⊕ C)) : Prop :=
  ∀ e ∈ H, .inl e.1 ∈ S ∨ .inr (.inl e.2.1) ∈ S ∨ .inr (.inr e.2.2) ∈ S

noncomputable def coverNumber {A B C : Type u} (H : Finset (A × B × C)) : ℕ :=
  sInf {n | ∃ S, IsCover H S ∧ #S = n}

def Theorem322 : Prop :=
  ∀ (A B C : Type u) (H : Finset (A × B × C)),
    ∃ M₁ ⊆ H, ∃ M₂ ⊆ H, Disjoint M₁ M₂ ∧ IsMatching M₁ ∧ IsMatching M₂ ∧
      coverNumber H ≤ #M₁ + #M₂ ∧
      (∀ e f, (e ∈ M₁ ∨ e ∈ M₂) → (f ∈ M₁ ∨ f ∈ M₂) → e.1 = f.1 → e = f) ∧
      ∀ e f, (e ∈ M₁ ∨ e ∈ M₂) → (f ∈ M₁ ∨ f ∈ M₂) → e.2 = f.2 → e = f

def Theorem322WithoutPairs : Prop :=
  ∀ (A B C : Type u) (H : Finset (A × B × C)),
    ∃ M₁ ⊆ H, ∃ M₂ ⊆ H, Disjoint M₁ M₂ ∧ IsMatching M₁ ∧ IsMatching M₂ ∧
      coverNumber H ≤ #M₁ + #M₂ ∧
      ∀ e f, (e ∈ M₁ ∨ e ∈ M₂) → (f ∈ M₁ ∨ f ∈ M₂) → e.1 = f.1 → e = f

open scoped Classical

def FullyColoured (V A : Type*) [Fintype V] : Prop :=
  ∀ (G : SimpleGraph V) (col : V → A) (X : Finset A),
    (∀ S ⊆ X, Acy G (univ.filter fun v => col v ∈ S) #S) →
      ∃ s : Finset V, (∀ x ∈ s, ∀ y ∈ s, ¬G.Adj x y) ∧ #s = #X ∧ s.image col = X

theorem mem_filt {α : Type*} {p : α → Prop} {_ : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ s.filter p ↔ a ∈ s ∧ p a := mem_filter

section Assembly

variable {A B C : Type u} (H : Finset (A × B × C)) (X : Finset A) (d : ℕ)

def pb : (H ⊕ (X × Fin d)) → B ⊕ Fin d := Sum.elim (fun e => .inl e.1.2.1) fun p => .inr p.2

def pc : (H ⊕ (X × Fin d)) → C ⊕ Fin d := Sum.elim (fun e => .inl e.1.2.2) fun p => .inr p.2

def lab : (H ⊕ (X × Fin d)) → A := Sum.elim (fun e => e.1.1) fun p => p.1.1

theorem coverNumber_le (S : Finset (A ⊕ B ⊕ C)) (h : IsCover H S) : coverNumber H ≤ #S :=
  Nat.sInf_le ⟨S, h, rfl⟩

theorem coverNumber_attained : ∃ S, IsCover H S ∧ #S = coverNumber H :=
  Nat.sInf_mem (s := {n | ∃ S, IsCover H S ∧ #S = n})
    ⟨_, H.image fun e => .inl e.1, fun _ he => .inl (mem_image_of_mem _ he), rfl⟩

theorem link_acy (hD : DeleteOrExplode ((H ⊕ (X × Fin d)) × Bool))
    (hX : ∀ e ∈ H, e.1 ∈ X) (hd : #X ≤ coverNumber H + d) (S : Finset A) (hS : S ⊆ X) :
    Acy (twin (pb H X d) (pc H X d)) (univ.filter fun p => lab H X d p.1 ∈ S) #S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · intro i hi
    simp at hi
  obtain ⟨M, hMS, hM, P, Q, hPQ, hcov⟩ := konig (fun e : H => e.1.2.1) (fun e : H => e.1.2.2)
    (univ.filter fun e => e.1.1 ∈ S)
  have h1 : coverNumber H + #S ≤ #X + #M := by
    have h2 := coverNumber_le H ((X \ S).image .inl ∪ (P.image (.inr ∘ .inl) ∪
      Q.image (.inr ∘ .inr))) (by
        intro e he
        by_cases heS : e.1 ∈ S
        · rcases hcov ⟨e, he⟩ (mem_filter.2 ⟨mem_univ _, heS⟩) with h | h
          · exact .inr (.inl (mem_union_right _ (mem_union_left _ (mem_image.2 ⟨_, h, rfl⟩))))
          · exact .inr (.inr (mem_union_right _ (mem_union_right _ (mem_image.2 ⟨_, h, rfl⟩))))
        · exact .inl (mem_union_left _ (mem_image.2 ⟨_, mem_sdiff.2 ⟨hX e he, heS⟩, rfl⟩)))
    have h3 := (card_union_le ((X \ S).image (.inl : A → A ⊕ B ⊕ C)) (P.image (.inr ∘ .inl) ∪
      Q.image (.inr ∘ .inr))).trans (Nat.add_le_add card_image_le
        ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)))
    have h4 := card_sdiff_add_card_eq_card hS
    omega
  let N : Finset (H ⊕ (X × Fin d)) := M.disjSum (univ.image fun j => (⟨a, hS ha⟩, j))
  have hN : #N = #M + d := by
    rw [card_disjSum, card_image_of_injective _ fun i j h => (Prod.ext_iff.1 h).2]
    simp
  refine twin_acy hD _ _ N ?_ _ _ _ _ le_rfl rfl ?_
  · rintro (e | p) he (f | q) hf h
    · rw [hM e (by simpa [N] using he) f (by simpa [N] using hf)
        (h.imp Sum.inl_injective.eq_iff.1 Sum.inl_injective.eq_iff.1)]
    · rcases h with h | h <;> simp [pb, pc] at h
    · rcases h with h | h <;> simp [pb, pc] at h
    · have h2 : p.2 = q.2 := by rcases h with h | h <;> simpa [pb, pc] using h
      have h3 : p.1 = ⟨a, hS ha⟩ := by
        obtain ⟨j, -, h⟩ := mem_image.1 (inr_mem_disjSum.1 he); rw [← h]
      have h4 : q.1 = ⟨a, hS ha⟩ := by
        obtain ⟨j, -, h⟩ := mem_image.1 (inr_mem_disjSum.1 hf); rw [← h]
      rw [Prod.ext (h3.trans h4.symm) h2]
  · refine le_trans ?_ (card_le_card (s := N ×ˢ (univ : Finset Bool)) ?_)
    · rw [card_product, card_univ, Fintype.card_bool]
      omega
    · rintro ⟨e, i⟩ hp
      have he : e ∈ N := (mem_product.1 hp).1
      refine mem_filt.2 ⟨mem_filt.2 ⟨mem_univ _, ?_⟩, he⟩
      rcases e with e | p
      · exact (mem_filter.1 (hMS (inl_mem_disjSum.1 he))).2
      · obtain ⟨j, -, h⟩ := mem_image.1 (inr_mem_disjSum.1 he)
        rw [← h]
        exact ha

end Assembly

theorem theorem322_of (hD : ∀ (V : Type u) [Fintype V], DeleteOrExplode V)
    (hR : ∀ (V A : Type u) [Fintype V], FullyColoured V A) : Theorem322.{u} := by
  intro A B C H
  let X : Finset A := H.image fun e => e.1
  have hX : ∀ e ∈ H, e.1 ∈ X := fun e he => mem_image_of_mem _ he
  have ht : coverNumber H ≤ #X := (coverNumber_le H (X.image .inl) fun e he =>
    .inl (mem_image_of_mem _ (hX e he))).trans card_image_le
  let d := #X - coverNumber H
  obtain ⟨s, hs, hcard, him⟩ := hR _ A (twin (pb H X d) (pc H X d)) (fun p => lab H X d p.1) X
    fun S hS => link_acy H X d (hD _) hX (by omega) S hS
  have inj : ∀ p ∈ s, ∀ q ∈ s, lab H X d p.1 = lab H X d q.1 → p = q := by
    have h : Set.InjOn (fun p : (H ⊕ (X × Fin d)) × Bool => lab H X d p.1) s :=
      card_image_iff.1 (by rw [him, hcard])
    exact fun p hp q hq => h hp hq
  let N : Bool → Finset (A × B × C) := fun i =>
    (univ.filter fun e : H => (Sum.inl e, i) ∈ s).image Subtype.val
  have hN : ∀ i e, e ∈ N i ↔ ∃ h : e ∈ H, ((Sum.inl ⟨e, h⟩, i) : (H ⊕ (X × Fin d)) × Bool) ∈ s := by
    intro i e
    simp [N]
  have sep : ∀ i j e f, e ∈ N i → f ∈ N j →
      e.1 = f.1 ∨ (i = j ∧ (e.2.1 = f.2.1 ∨ e.2.2 = f.2.2)) ∨ e.2 = f.2 → e = f ∧ i = j := by
    intro i j e f he hf h
    obtain ⟨he, he'⟩ := (hN i e).1 he
    obtain ⟨hf, hf'⟩ := (hN j f).1 hf
    rcases h with h | h
    · have := inj _ he' _ hf' h
      simpa using this
    · by_contra hne
      refine hs _ he' _ hf' ?_
      by_cases hij : i = j
      · refine .inl ⟨hij, fun h' => hne ⟨by simpa using h', hij⟩, ?_⟩
        rcases h with ⟨-, h | h⟩ | h
        · exact .inl (congrArg Sum.inl h)
        · exact .inr (congrArg Sum.inl h)
        · exact .inl (congrArg Sum.inl (congrArg Prod.fst h))
      · rcases h with h | h
        · exact (hij h.1).elim
        · exact .inr ⟨hij, congrArg Sum.inl (congrArg Prod.fst h), congrArg Sum.inl (congrArg Prod.snd h)⟩
  have hsub : ∀ i, N i ⊆ H := fun i e he => ((hN i e).1 he).1
  have hmat : ∀ i, IsMatching (N i) := fun i e he f hf hne =>
    ⟨fun h => hne (sep i i e f he hf (.inl h)).1,
      fun h => hne (sep i i e f he hf (.inr (.inl ⟨rfl, .inl h⟩))).1,
      fun h => hne (sep i i e f he hf (.inr (.inl ⟨rfl, .inr h⟩))).1⟩
  refine ⟨N false, hsub _, N true, hsub _, ?_, hmat _, hmat _, ?_, ?_, ?_⟩
  · refine disjoint_left.2 fun e he hf => ?_
    exact Bool.false_ne_true (sep _ _ e e he hf (.inl rfl)).2
  · let φ : (H ⊕ (X × Fin d)) × Bool → (A × B × C) ⊕ ((A × B × C) ⊕ Fin d) := fun p =>
      match p with
      | (.inl e, false) => .inl e.1
      | (.inl e, true) => .inr (.inl e.1)
      | (.inr q, _) => .inr (.inr q.2)
    have h1 : #s ≤ #((N false).disjSum ((N true).disjSum (univ : Finset (Fin d)))) := by
      refine card_le_card_of_injOn φ ?_ ?_
      · rintro ⟨e | q, _ | _⟩ hp
        · exact inl_mem_disjSum.2 ((hN _ _).2 ⟨e.2, hp⟩)
        · exact inr_mem_disjSum.2 (inl_mem_disjSum.2 ((hN _ _).2 ⟨e.2, hp⟩))
        · exact inr_mem_disjSum.2 (inr_mem_disjSum.2 (mem_univ _))
        · exact inr_mem_disjSum.2 (inr_mem_disjSum.2 (mem_univ _))
      · have key : ∀ q r : X × Fin d, ∀ i j, (Sum.inr q, i) ∈ s → (Sum.inr r, j) ∈ s →
            q.2 = r.2 → ((Sum.inr q, i) : (H ⊕ (X × Fin d)) × Bool) = (Sum.inr r, j) := by
          intro q r i j hq hr h
          by_contra hne
          refine hs _ hq _ hr ?_
          by_cases hij : i = j
          · exact .inl ⟨hij, fun h' => hne (Prod.ext h' hij), .inl (congrArg Sum.inr h)⟩
          · exact .inr ⟨hij, congrArg Sum.inr h, congrArg Sum.inr h⟩
        rintro ⟨e | q, _ | _⟩ hp ⟨f | r, _ | _⟩ hq h <;>
          first
          | exact key _ _ _ _ hp hq (Sum.inr_injective (Sum.inr_injective h))
          | (simp [φ] at h; done)
          | (simp only [φ, Sum.inl.injEq, Sum.inr.injEq] at h; rw [Subtype.ext h])
    rw [card_disjSum, card_disjSum, card_univ, Fintype.card_fin] at h1
    omega
  · rintro e f (he | he) (hf | hf) h <;> exact (sep _ _ e f he hf (.inl h)).1
  · rintro e f (he | he) (hf | hf) h <;> exact (sep _ _ e f he hf (.inr (.inr h))).1

theorem withoutPairs_of_theorem322 (h : Theorem322.{u}) : Theorem322WithoutPairs.{u} := by
  intro A B C H
  obtain ⟨M₁, h₁, M₂, h₂, h3, h4, h5, h6, h7, -⟩ := h A B C H
  exact ⟨M₁, h₁, M₂, h₂, h3, h4, h5, h6, h7⟩

end Statement

section Meshulam

open scoped Classical

section Step

variable {V : Type*} [Fintype V]

theorem cone_ne {x : V} {z : Finset V → ZMod 2} {s : Finset V} (h : cone x z s ≠ 0) :
    x ∈ s ∧ z (s.erase x) ≠ 0 := by
  by_cases hx : x ∈ s
  · exact ⟨hx, by simpa [cone, hx] using h⟩
  · simp [cone, hx] at h

theorem ind_insert {G : SimpleGraph V} {W s : Finset V} {x y : V} (hx : x ∈ W) (hxs : x ∈ s)
    (h : Ind G (explode G W x y) (s.erase x)) : Ind G W s := by
  obtain ⟨h1, h2⟩ := h
  have h3 : ∀ u ∈ s, u ≠ x → u ∈ W ∧ ¬G.Adj x u := fun u hu hux =>
    ⟨(mem_explode.1 (h1 (mem_erase.2 ⟨hux, hu⟩))).1, (mem_explode.1 (h1 (mem_erase.2 ⟨hux, hu⟩))).2.1⟩
  refine ⟨fun u hu => ?_, fun u hu v hv huv => ?_⟩
  · by_cases hux : u = x
    · exact hux ▸ hx
    · exact (h3 u hu hux).1
  · by_cases hux : u = x
    · subst hux
      exact (h3 v hv huv.ne').2 huv
    · by_cases hvx : v = x
      · subst hvx
        exact (h3 u hu hux).2 huv.symm
      · exact h2 u (mem_erase.2 ⟨hux, hu⟩) v (mem_erase.2 ⟨hvx, hv⟩) huv

theorem explode_comm (G : SimpleGraph V) (W : Finset V) (x y : V) :
    explode G W x y = explode G W y x := by
  ext v; simp only [mem_explode]; tauto

theorem bd_pair {w u : Finset V → ZMod 2} {x y : V} (hxy : x ≠ y)
    (hu : u = fun s => if x ∈ s ∨ y ∈ s then 0 else w (insert x (insert y s)))
    (hw : ∀ s, x ∈ s → y ∈ s → bd w s = 0) : bd u = 0 := by
  funext s
  by_cases hs : x ∈ s ∨ y ∈ s
  · refine sum_eq_zero fun v _ => ?_
    split_ifs with hv
    · rfl
    · rw [hu]
      have : x ∈ insert v s ∨ y ∈ insert v s := hs.imp (mem_insert_of_mem ·) (mem_insert_of_mem ·)
      simp only [this, ite_true]
  · have h := hw (insert x (insert y s)) (by simp) (by simp)
    rw [Pi.zero_apply, ← h]
    refine sum_congr rfl fun v _ => ?_
    rw [hu]
    obtain ⟨hx, hy⟩ := not_or.1 hs
    by_cases hvx : v = x
    · subst hvx; simp
    · by_cases hvy : v = y
      · subst hvy; simp
      · by_cases hv : v ∈ s
        · simp [hv]
        · have h1 : insert v (insert x (insert y s)) = insert x (insert y (insert v s)) := by
            rw [insert_comm v x, insert_comm v y]
          simp only [mem_insert, hv, hvx, hvy, hx, hy, Ne.symm hvx, Ne.symm hvy, or_false, ite_false, h1]

theorem deleteOrExplode (V : Type*) [Fintype V] : DeleteOrExplode V := by
  intro G W x y k hx hy hxy h1 h2 i hi z hz hb
  have hne : x ≠ y := hxy.ne
  have hle : ∀ s, Ind G W s → Ind (G.deleteEdges {s(x, y)}) W s := fun s hs =>
    ⟨hs.1, fun a ha b hb' h => hs.2 a ha b hb' (SimpleGraph.deleteEdges_adj.1 h).1⟩
  obtain ⟨w, hw, hwz⟩ := h1 i hi z (fun s hs => ⟨hle s (hz s hs).1, (hz s hs).2⟩) hb
  let u : Finset V → ZMod 2 := fun s => if x ∈ s ∨ y ∈ s then 0 else w (insert x (insert y s))
  let w0 : Finset V → ZMod 2 := fun s => if x ∈ s ∧ y ∈ s then 0 else w s
  have hux : ∀ s, x ∈ s → u s = 0 := fun s hs => by simp [u, hs]
  have huy : ∀ s, y ∈ s → u s = 0 := fun s hs => by simp [u, hs]
  have hd : w = w0 + cone x (cone y u) := by
    funext s
    simp only [Pi.add_apply]
    by_cases hxs : x ∈ s
    · by_cases hys : y ∈ s
      · have hy' : y ∈ s.erase x := mem_erase.2 ⟨hne.symm, hys⟩
        simp [w0, cone, u, hxs, hys, hne.symm]
      · simp [w0, cone, hxs, hys]
    · simp [w0, cone, hxs]
  have hzxy : ∀ s, x ∈ s → y ∈ s → z s = 0 := fun s hxs hys => by
    by_contra h
    exact (hz s h).1.2 x hxs y hys hxy
  have hbu : bd u = 0 := bd_pair hne rfl fun s hxs hys => by rw [hwz, hzxy s hxs hys]
  have huc : ∀ s, u s ≠ 0 → Ind G (explode G W x y) s ∧ #s + 1 = i := by
    intro s hs
    have hxs : x ∉ s := fun h => hs (hux s h)
    have hys : y ∉ s := fun h => hs (huy s h)
    have hs' : w (insert x (insert y s)) ≠ 0 := by simpa [u, hxs, hys] using hs
    obtain ⟨⟨a, b⟩, c⟩ := hw _ hs'
    have hsub : ∀ v ∈ s, v ∈ insert x (insert y s) := fun v hv => by simp [hv]
    have hvx : ∀ v ∈ s, v ≠ x := fun v hv h => hxs (h ▸ hv)
    have hvy : ∀ v ∈ s, v ≠ y := fun v hv h => hys (h ▸ hv)
    have hadj : ∀ p ∈ insert x (insert y s), ∀ v ∈ s, ¬G.Adj p v := by
      intro p hp v hv h
      refine b p hp v (hsub v hv) (SimpleGraph.deleteEdges_adj.2 ⟨h, ?_⟩)
      simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or, not_and]
      exact ⟨fun _ => hvy v hv, fun _ => hvx v hv⟩
    refine ⟨⟨fun v hv => mem_explode.2 ⟨a (hsub v hv), hadj x (by simp) v hv,
      hadj y (by simp) v hv⟩, fun p hp v hv => hadj p (hsub p hp) v hv⟩, ?_⟩
    rw [card_insert_of_notMem (by simp [hne, hxs]), card_insert_of_notMem hys] at c
    omega
  obtain ⟨v, hv, hvu⟩ : ∃ v, Chain G (explode G W x y) i v ∧ bd v = u := by
    rcases i with _ | j
    · refine ⟨0, fun s hs => (hs rfl).elim, ?_⟩
      funext s
      by_contra h
      have := (huc s fun h' => h (by rw [h']; simp [bd])).2
      omega
    · exact h2 j (by omega) u (fun s hs => ⟨(huc s hs).1, by have := (huc s hs).2; omega⟩) hbu
  have hvx : ∀ s, x ∈ s → v s = 0 := fun s hs => by
    by_contra h
    exact (mem_explode.1 ((hv s h).1.1 hs)).2.2 hxy.symm
  have hvy : ∀ s, y ∈ s → v s = 0 := fun s hs => by
    by_contra h
    exact (mem_explode.1 ((hv s h).1.1 hs)).2.1 hxy
  have hyu : ∀ s, x ∈ s → cone y u s = 0 := fun s hs => by
    by_cases hys : y ∈ s <;> simp [cone, hys, u, hs, hne]
  refine ⟨w0 + (cone x v + cone y v), fun s hs => ?_, ?_⟩
  · by_cases h0 : w0 s = 0
    · by_cases h3 : cone x v s = 0
      · have h4 : cone y v s ≠ 0 := by simpa [h0, h3] using hs
        obtain ⟨hys, h5⟩ := cone_ne h4
        obtain ⟨h6, h7⟩ := hv _ h5
        rw [explode_comm] at h6
        exact ⟨ind_insert hy hys h6, by rw [← h7, card_erase_add_one hys]⟩
      · obtain ⟨hxs, h5⟩ := cone_ne h3
        obtain ⟨h6, h7⟩ := hv _ h5
        exact ⟨ind_insert hx hxs h6, by rw [← h7, card_erase_add_one hxs]⟩
    · have hn : ¬(x ∈ s ∧ y ∈ s) := fun h => h0 (by simp [w0, h])
      have hws : w s ≠ 0 := by simpa [w0, hn] using h0
      obtain ⟨⟨a, b⟩, c⟩ := hw s hws
      refine ⟨⟨a, fun p hp q hq h => b p hp q hq (SimpleGraph.deleteEdges_adj.2 ⟨h, ?_⟩)⟩, c⟩
      simp only [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hn ⟨hp, hq⟩
      · exact hn ⟨hq, hp⟩
  · have h3 : bd w = bd w0 + (cone y u + cone x u) := by
      conv_lhs => rw [hd]
      rw [bd_add, bd_cone x _ hyu, bd_cone y u huy, hbu, cone_zero, add_zero]
    rw [← hwz, h3, bd_add, bd_add, bd_cone x v hvx, bd_cone y v hvy, hvu]
    calc bd w0 + (v + cone x u + (v + cone y u)) = bd w0 + (cone y u + cone x u) + (v + v) := by abel
      _ = _ := by rw [self_add, add_zero]

end Step

end Meshulam

section FullColouring

open scoped Classical

section Colours

universe u

variable {V A : Type*} [Fintype V]

theorem sum_sum_erase (S : Finset A) (f : A → A → ZMod 2) (hf : ∀ x y, f x y = f y x) :
    ∑ x ∈ S, ∑ y ∈ S.erase x, f x y = 0 := by
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p _
    rw [hf p.2 p.1]
    exact CharTwo.add_self_eq_zero _
  · intro p hp _ h
    exact (mem_erase.1 (mem_sigma.1 hp).2).1 (congrArg Sigma.fst h)
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_sigma.1 hp
    obtain ⟨h3, h4⟩ := mem_erase.1 h2
    exact mem_sigma.2 ⟨h4, mem_erase.2 ⟨Ne.symm h3, h1⟩⟩
  · intro p _
    rfl

theorem bd_zero : bd (0 : Finset V → ZMod 2) = 0 := by
  funext s; simp [bd]

theorem bd_sum (S : Finset A) (f : A → Finset V → ZMod 2) :
    bd (∑ x ∈ S, f x) = ∑ x ∈ S, bd (f x) := by
  induction S using Finset.induction_on with
  | empty => simp [bd_zero]
  | insert a S ha ih => rw [sum_insert ha, sum_insert ha, bd_add, ih]

theorem ind_mono {G : SimpleGraph V} {W W' s : Finset V} (h : W ⊆ W') (hs : Ind G W s) :
    Ind G W' s := ⟨hs.1.trans h, hs.2⟩

theorem exists_chains (G : SimpleGraph V) (col : V → A) (X : Finset A)
    (h : ∀ S ⊆ X, Acy G (univ.filter fun v => col v ∈ S) #S) (n : ℕ) :
    ∃ c : Finset A → Finset V → ZMod 2, (c ∅ = fun s => if s = ∅ then 1 else 0) ∧
      ∀ S ⊆ X, #S ≤ n → Chain G (univ.filter fun v => col v ∈ S) #S (c S) ∧
        bd (c S) = ∑ x ∈ S, c (S.erase x) := by
  induction n with
  | zero =>
    refine ⟨fun _ s => if s = ∅ then 1 else 0, rfl, fun S _ hS => ?_⟩
    obtain rfl := card_eq_zero.1 (Nat.le_zero.1 hS)
    refine ⟨fun s hs => ?_, ?_⟩
    · have : s = ∅ := by by_contra h'; simp [h'] at hs
      subst this
      exact ⟨⟨empty_subset _, fun x hx => by simp at hx⟩, rfl⟩
    · funext s
      simp [bd]
  | succ n ih =>
    obtain ⟨c, hc0, hc⟩ := ih
    have key : ∀ S, ∃ w, S ⊆ X → #S = n + 1 →
        Chain G (univ.filter fun v => col v ∈ S) (n + 1) w ∧ bd w = ∑ x ∈ S, c (S.erase x) := by
      intro S
      by_cases hS : S ⊆ X ∧ #S = n + 1
      · obtain ⟨hSX, hSn⟩ := hS
        have he : ∀ x ∈ S, S.erase x ⊆ X ∧ #(S.erase x) = n := fun x hx =>
          ⟨(erase_subset _ _).trans hSX, by rw [card_erase_of_mem hx, hSn]; rfl⟩
        obtain ⟨w, h1, h2⟩ := h S hSX n (by omega) (∑ x ∈ S, c (S.erase x)) (by
          intro s hs
          rw [Finset.sum_apply] at hs
          obtain ⟨x, hx, hs⟩ := exists_ne_zero_of_sum_ne_zero hs
          obtain ⟨h1, h2⟩ := (hc _ (he x hx).1 (he x hx).2.le).1 s hs
          refine ⟨ind_mono (fun v hv => ?_) h1, h2.trans (he x hx).2⟩
          exact mem_filter.2 ⟨mem_univ _, (mem_erase.1 (mem_filter.1 hv).2).2⟩) (by
          rw [bd_sum, sum_congr rfl fun x hx => (hc _ (he x hx).1 (he x hx).2.le).2]
          funext s
          simp only [Finset.sum_apply, Pi.zero_apply]
          exact sum_sum_erase S (fun x y => c ((S.erase x).erase y) s) fun x y => by
            rw [erase_right_comm])
        exact ⟨w, fun _ _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun h1 h2 => (hS ⟨h1, h2⟩).elim⟩
    choose d hd using key
    refine ⟨fun S => if #S = n + 1 then d S else c S, by simpa using hc0, fun S hSX hS => ?_⟩
    have he : ∀ x ∈ S, ¬#(S.erase x) = n + 1 := fun x hx => by
      have := card_erase_add_one hx
      omega
    by_cases hSn : #S = n + 1
    · simp only [hSn, ite_true]
      rw [sum_congr rfl fun x hx => ite_eq_right (he x hx)]
      exact hd S hSX hSn
    · simp only [hSn, ite_false]
      rw [sum_congr rfl fun x hx => ite_eq_right (he x hx)]
      exact hc S hSX (by omega)

theorem sum_mul_bd (g z : Finset V → ZMod 2) :
    ∑ t, g t * bd z t = ∑ s, z s * ∑ v ∈ s, g (s.erase v) := by
  have h1 : ∀ t, g t * bd z t = ∑ v, if v ∉ t then g t * z (insert v t) else 0 := fun t => by
    rw [bd, mul_sum]
    exact sum_congr rfl fun v _ => by by_cases hv : v ∈ t <;> simp [hv]
  have h2 : ∀ s, z s * ∑ v ∈ s, g (s.erase v) = ∑ v, if v ∈ s then z s * g (s.erase v) else 0 :=
    fun s => by rw [mul_sum, sum_ite_mem, univ_inter]
  rw [sum_congr rfl fun t _ => h1 t, sum_congr rfl fun s _ => h2 s, sum_comm,
    sum_comm (s := (univ : Finset (Finset V)))]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun t => insert v t) (fun s => s.erase v) ?_ ?_ ?_ ?_ ?_
  · intro t _
    exact mem_filter.2 ⟨mem_univ _, mem_insert_self _ _⟩
  · intro s _
    exact mem_filter.2 ⟨mem_univ _, notMem_erase _ _⟩
  · intro t ht
    exact erase_insert (mem_filter.1 ht).2
  · intro s hs
    exact insert_erase (mem_filter.1 hs).2
  · intro t ht
    rw [erase_insert (mem_filter.1 ht).2, mul_comm]

theorem parity (col : V → A) (s : Finset V) (S : Finset A) (hs : #s = #S)
    (hsub : s.image col ⊆ S) (x : A) (hx : x ∈ S) :
    (∑ v ∈ s, if (s.erase v).image col = S.erase x then (1 : ZMod 2) else 0) =
      if s.image col = S then 1 else 0 := by
  by_cases him : s.image col = S
  · have hinj : Set.InjOn col s := card_image_iff.1 (by rw [him, hs])
    obtain ⟨v, hv, hvx⟩ := mem_image.1 (him.symm ▸ hx)
    rw [ite_eq_left him, sum_eq_single_of_mem v hv]
    · refine ite_eq_left ?_
      ext a
      simp only [mem_image, mem_erase, ← him]
      constructor
      · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
        exact ⟨fun h => h1 (hinj h2 hv (h.trans hvx.symm)), w, h2, rfl⟩
      · rintro ⟨h1, w, h2, rfl⟩
        exact ⟨w, ⟨fun h => h1 (h ▸ hvx), h2⟩, rfl⟩
    · intro w hw hwv
      refine ite_eq_right fun h => ?_
      have h1 : x ∈ (s.erase w).image col := mem_image.2 ⟨v, mem_erase.2 ⟨hwv.symm, hv⟩, hvx⟩
      rw [h] at h1
      exact (mem_erase.1 h1).1 rfl
  · rw [ite_eq_right him]
    by_cases hex : ∃ v ∈ s, (s.erase v).image col = S.erase x
    · obtain ⟨v, hv, hvS⟩ := hex
      have hvx : col v ≠ x := by
        intro h
        apply him
        rw [← insert_erase hv, image_insert, hvS, h, insert_erase hx]
      have h1 : col v ∈ (s.erase v).image col := by
        rw [hvS]
        exact mem_erase.2 ⟨hvx, hsub (mem_image_of_mem _ hv)⟩
      obtain ⟨w, hw, hwv⟩ := mem_image.1 h1
      obtain ⟨hne, hws⟩ := mem_erase.1 hw
      have hinj : Set.InjOn col (s.erase v) := card_image_iff.1 (by
        rw [hvS, card_erase_of_mem hx, card_erase_of_mem hv, hs])
      have hwS : (s.erase w).image col = S.erase x := by
        rw [← hvS]
        ext a
        simp only [mem_image, mem_erase]
        constructor
        · rintro ⟨p, ⟨h2, h3⟩, rfl⟩
          by_cases hpv : p = v
          · exact ⟨w, ⟨hne, hws⟩, by rw [hwv, hpv]⟩
          · exact ⟨p, ⟨hpv, h3⟩, rfl⟩
        · rintro ⟨p, ⟨h2, h3⟩, rfl⟩
          by_cases hpw : p = w
          · exact ⟨v, ⟨hne.symm, hv⟩, by rw [hpw, hwv]⟩
          · exact ⟨p, ⟨hpw, h3⟩, rfl⟩
      rw [← sum_subset (s₁ := {v, w}) (by
        intro p hp
        rcases mem_insert.1 hp with rfl | hp
        · exact hv
        · exact mem_singleton.1 hp ▸ hws), sum_pair hne.symm, ite_eq_left hvS, ite_eq_left hwS]
      · exact CharTwo.add_self_eq_zero _
      · intro p hp hpn
        refine ite_eq_right fun h => ?_
        have hpv : p ≠ v := fun h => hpn (by simp [h])
        have hpw : p ≠ w := fun h => hpn (by simp [h])
        have h2 : col p ∈ (s.erase p).image col := by
          rw [h, ← hvS]
          exact mem_image_of_mem _ (mem_erase.2 ⟨hpv, hp⟩)
        obtain ⟨q, hq, hqp⟩ := mem_image.1 h2
        obtain ⟨hqne, hqs⟩ := mem_erase.1 hq
        by_cases hqv : q = v
        · exact hpw (hinj (mem_erase.2 ⟨hpv, hp⟩) hw (by rw [← hqp, hqv, hwv]))
        · exact hqne (hinj (mem_erase.2 ⟨hqv, hqs⟩) (mem_erase.2 ⟨hpv, hp⟩) hqp)
    · exact sum_eq_zero fun v hv => ite_eq_right fun h => hex ⟨v, hv, h⟩

theorem fullyColoured (V A : Type*) [Fintype V] : FullyColoured V A := by
  intro G col X h
  obtain ⟨c, hc0, hc⟩ := exists_chains G col X h #X
  have key : ∀ n, ∀ S ⊆ X, #S = n → (∑ s, (if s.image col = S then 1 else 0) * c S s) = 1 := by
    intro n
    induction n with
    | zero =>
      intro S _ hS
      obtain rfl := card_eq_zero.1 hS
      rw [hc0, sum_eq_single ∅]
      · simp
      · intro s _ hs
        simp [hs]
      · simp
    | succ n ih =>
      intro S hSX hS
      obtain ⟨x, hx⟩ : S.Nonempty := card_pos.1 (by omega)
      have hle : ∀ y ∈ S, S.erase y ⊆ X ∧ #(S.erase y) ≤ #X := fun y _ =>
        ⟨(erase_subset _ _).trans hSX, card_le_card ((erase_subset _ _).trans hSX)⟩
      obtain ⟨h1, h2⟩ := hc S hSX (card_le_card hSX)
      have h3 := sum_mul_bd (fun t => if t.image col = S.erase x then 1 else 0) (c S)
      have h4 : ∀ t, (if t.image col = S.erase x then (1 : ZMod 2) else 0) * bd (c S) t =
          (if t.image col = S.erase x then 1 else 0) * c (S.erase x) t := by
        intro t
        by_cases ht : t.image col = S.erase x
        · rw [h2, Finset.sum_apply, sum_eq_single_of_mem x hx]
          intro y hy hyx
          by_contra hne
          have h5 := ((hc _ (hle y hy).1 (hle y hy).2).1 t hne).1.1
          obtain ⟨v, hv, hvy⟩ := mem_image.1 (ht.symm ▸ mem_erase.2 ⟨hyx, hy⟩ : y ∈ t.image col)
          exact (mem_erase.1 (mem_filter.1 (h5 hv)).2).1 hvy
        · simp [ht]
      rw [sum_congr rfl fun t _ => h4 t, ih _ (hle x hx).1 (by rw [card_erase_of_mem hx, hS]; rfl)]
        at h3
      refine Eq.trans (sum_congr rfl fun s _ => ?_) h3.symm
      by_cases hs : c S s = 0
      · simp [hs]
      · obtain ⟨⟨h5, -⟩, h6⟩ := h1 s hs
        have h7 : s.image col ⊆ S := fun a ha => by
          obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
          exact (mem_filter.1 (h5 hv)).2
        rw [parity col s S h6 h7 x hx, mul_comm]
  have h1 := key _ X subset_rfl rfl
  obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
  have him : s.image col = X := by
    by_contra h'
    simp [h'] at hs
  obtain ⟨h2, h3⟩ := (hc X subset_rfl le_rfl).1 s (right_ne_zero_of_mul hs)
  exact ⟨s, h2.2, h3, him⟩

theorem theorem322 : Theorem322.{u} :=
  theorem322_of (fun V _ => deleteOrExplode V) fun V A _ => fullyColoured V A

theorem theorem322_without_pairs : Theorem322WithoutPairs.{u} :=
  withoutPairs_of_theorem322 theorem322

end Colours

end FullColouring

end Erdos167.WeightedFourColorableStability.Szestopalow322

end

namespace Erdos167.WeightedFourColorableStability

universe u

def Disj {A B C : Type u} (e f : A × B × C) : Prop :=
  e.1 ≠ f.1 ∧ e.2.1 ≠ f.2.1 ∧ e.2.2 ≠ f.2.2

def IsMatching {A B C : Type u} (M : Finset (A × B × C)) : Prop :=
  (M : Set (A × B × C)).Pairwise Disj

def IsCover {A B C : Type u} (H : Finset (A × B × C)) (S : Finset (A ⊕ B ⊕ C)) : Prop :=
  ∀ e ∈ H, .inl e.1 ∈ S ∨ .inr (.inl e.2.1) ∈ S ∨ .inr (.inr e.2.2) ∈ S

noncomputable def matchingNumber {A B C : Type u} (H : Finset (A × B × C)) : ℕ :=
  sSup {n | ∃ M ⊆ H, IsMatching M ∧ #M = n}

noncomputable def coverNumber {A B C : Type u} (H : Finset (A × B × C)) : ℕ :=
  sInf {n | ∃ S, IsCover H S ∧ #S = n}

def PropertyX {A B C : Type u} (H : Finset (A × B × C)) : Prop :=
  ∀ a a' b b' c c', a ≠ a' → b ≠ b' → c ≠ c' →
    (a, b, c') ∈ H → (a, b', c) ∈ H → (a', b, c) ∈ H → (a', b', c') ∈ H

def IsR {A B C : Type u} (T : Set (A × B × C)) : Prop :=
  ∃ a a' b b' c c', a ≠ a' ∧ b ≠ b' ∧ c ≠ c' ∧
    T = {(a, b, c'), (a, b', c), (a', b, c)}

noncomputable def packingNumberR {A B C : Type u} (H : Finset (A × B × C)) : ℕ :=
  sSup {n | ∃ K : Finset (Finset (A × B × C)), (∀ T ∈ K, T ⊆ H ∧ IsR (T : Set (A × B × C))) ∧
    (K : Set (Finset (A × B × C))).Pairwise (fun T T' => ∀ e ∈ T, ∀ f ∈ T', Disj e f) ∧ #K = n}

def SzestopalowTheorem322 : Prop :=
  ∀ (A B C : Type u) (H : Finset (A × B × C)),
    ∃ M₁ ⊆ H, ∃ M₂ ⊆ H, Disjoint M₁ M₂ ∧ IsMatching M₁ ∧ IsMatching M₂ ∧
      coverNumber H ≤ #M₁ + #M₂ ∧
      (∀ e f, (e ∈ M₁ ∨ e ∈ M₂) → (f ∈ M₁ ∨ f ∈ M₂) → e.1 = f.1 → e = f) ∧
      ∀ e f, (e ∈ M₁ ∨ e ∈ M₂) → (f ∈ M₁ ∨ f ∈ M₂) → e.2 = f.2 → e = f

open scoped Classical in
def IsWeightedCliquePacking {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℕ) (k : ℕ)
    (T : Multiset (Finset V)) : Prop :=
  (∀ t ∈ T, G.IsNClique k t) ∧ ∀ e ∈ G.edgeSet, T.countP (fun t => ∀ x ∈ e, x ∈ t) ≤ w e

noncomputable def weightedCliquePacking {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℕ)
    (k : ℕ) : ℕ :=
  sSup {n | ∃ T, IsWeightedCliquePacking G w k T ∧ T.card = n}

def IsWeightedTriangleCover {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℕ)
    (D : Finset (Sym2 V)) : Prop :=
  (D : Set (Sym2 V)) ⊆ G.edgeSet ∧
    ∀ t, G.IsNClique 3 t → (∀ e ∈ G.edgeSet, (∀ x ∈ e, x ∈ t) → 0 < w e) →
      ∃ e ∈ D, ∀ x ∈ e, x ∈ t

noncomputable def weightedTriangleCover {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℕ) : ℕ :=
  sInf {n | ∃ D, IsWeightedTriangleCover G w D ∧ ∑ e ∈ D, w e = n}

def RainbowTriangles {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ col : Sym2 V → Fin 3, ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
    col s(x, y) ≠ col s(y, z) ∧ col s(y, z) ≠ col s(x, z) ∧ col s(x, y) ≠ col s(x, z)

def Theorem1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℕ),
    G.Colorable 4 ∨ RainbowTriangles G →
      (weightedTriangleCover G w : ℝ) ≤ 2 * weightedCliquePacking G w 3 -
        c * (weightedCliquePacking G w 3 - weightedCliquePacking G w 4)

def Theorem2 : Prop :=
  ∃ C : ℝ, ∀ (A B C' : Type u) (H : Finset (A × B × C')), PropertyX H →
    (matchingNumber H : ℝ) - packingNumberR H ≤ C * (2 * matchingNumber H - coverNumber H)

def Corollary3 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (A B C : Type u) (H : Finset (A × B × C)),
    (∀ T ⊆ H, ¬IsR (T : Set (A × B × C))) → (coverNumber H : ℝ) ≤ (2 - c) * matchingNumber H

def E6 : Finset (Sym2 (Fin 4)) := {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)}

open scoped Classical in
theorem k4_count {k c : ℕ}
    (hc : ∀ t : Finset (Fin 4), #t = k → ∑ e ∈ E6, (if ∀ x ∈ e, x ∈ t then 1 else 0) = c)
    (T : Multiset (Finset (Fin 4))) (hT : ∀ t ∈ T, #t = k) :
    ∑ e ∈ E6, T.countP (fun t => ∀ x ∈ e, x ∈ t) = c * T.card := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons t T ih =>
    simp only [Multiset.countP_cons, sum_add_distrib, Multiset.card_cons]
    rw [ih fun s hs => hT s (Multiset.mem_cons_of_mem hs), hc t (hT t (Multiset.mem_cons_self t T))]
    ring

theorem E6_edge : ∀ e ∈ E6, e ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := by
  intro e he
  simp only [E6, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem k4_packing_le {k c : ℕ} (w : Sym2 (Fin 4) → ℕ)
    (hc : ∀ t : Finset (Fin 4), #t = k → #(E6.filter fun e => ∀ x ∈ e, x ∈ t) = c)
    {T : Multiset (Finset (Fin 4))} (hT : IsWeightedCliquePacking ⊤ w k T) :
    c * T.card ≤ ∑ e ∈ E6, w e := by
  classical
  rw [← k4_count (fun t ht => ?_) T fun t ht => (hT.1 t ht).card_eq]
  · exact sum_le_sum fun e he => by convert hT.2 e (E6_edge e he)
  · rw [← hc t ht, card_filter]

theorem k4_triangle_packing : weightedCliquePacking (⊤ : SimpleGraph (Fin 4)) (fun _ => 2) 3 = 4 := by
  refine IsGreatest.csSup_eq ⟨⟨{{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}, ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · intro t ht
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;>
      exact SimpleGraph.is3Clique_triple_iff.2 (by decide)
  · intro e he
    have key : ∀ x y : Fin 4, x ≠ y → Multiset.countP (fun t => ∀ z ∈ s(x, y), z ∈ t)
        ({{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Multiset (Finset (Fin 4))) ≤ 2 := by decide
    induction e using Sym2.ind with
    | _ x y => convert key x y (by simpa using he)
  · rintro m ⟨T, hT, rfl⟩
    have := k4_packing_le (c := 3) _ (by decide) hT
    simp only [sum_const, smul_eq_mul, show #E6 = 6 by decide] at this
    omega

theorem k4_k4_packing : weightedCliquePacking (⊤ : SimpleGraph (Fin 4)) (fun _ => 2) 4 = 2 := by
  refine IsGreatest.csSup_eq ⟨⟨{univ, univ}, ⟨?_, fun e _ => ?_⟩, rfl⟩, ?_⟩
  · intro t ht
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at ht
    rw [ht]
    exact ⟨fun x _ y _ h => h, by simp⟩
  · refine le_trans (le_of_eq ?_)
      (Multiset.countP_le_card (fun t : Finset (Fin 4) => ∀ x ∈ e, x ∈ t) {univ, univ})
    congr
  · rintro m ⟨T, hT, rfl⟩
    have := k4_packing_le (c := 6) _ (by decide) hT
    simp only [sum_const, smul_eq_mul, show #E6 = 6 by decide] at this
    omega

theorem k4_triangle_cover : weightedTriangleCover (⊤ : SimpleGraph (Fin 4)) (fun _ => 2) = 4 := by
  refine IsLeast.csInf_eq ⟨⟨{s(0, 1), s(2, 3)}, ⟨?_, ?_⟩, by decide⟩, ?_⟩
  · intro e he
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl <;> simp
  · intro t ht _
    have key : ∀ t : Finset (Fin 4), #t = 3 →
        ∃ e ∈ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))), ∀ x ∈ e, x ∈ t := by decide
    exact key t ht.card_eq
  · rintro m ⟨D, ⟨-, h⟩, rfl⟩
    by_contra hlt
    rw [sum_const, smul_eq_mul] at hlt
    obtain ⟨e, he⟩ := card_le_one_iff_subset_singleton.1 (by omega : #D ≤ 1)
    have key : ∀ x y : Fin 4, x ≠ y → ∃ t : Finset (Fin 4), #t = 3 ∧ ¬∀ z ∈ s(x, y), z ∈ t := by
      decide
    obtain ⟨t₀, ht₀⟩ : ∃ t : Finset (Fin 4), #t = 3 ∧ ¬∀ z ∈ e, z ∈ t := by
      induction e using Sym2.ind with
      | _ x y =>
        by_cases hxy : x = y
        · subst hxy
          have : ∀ x : Fin 4, ∃ t : Finset (Fin 4), #t = 3 ∧ ¬∀ z ∈ s(x, x), z ∈ t := by decide
          exact this x
        · exact key x y hxy
    obtain ⟨e', h1, h2⟩ := h t₀ ⟨fun x _ y _ h => h, ht₀.1⟩ fun _ _ _ => by simp
    rw [mem_singleton.1 (he h1)] at h2
    exact ht₀.2 h2

theorem zero_weight {V : Type u} (G : SimpleGraph V) :
    weightedCliquePacking G (fun _ => 0) 3 = 0 ∧ weightedTriangleCover G (fun _ => 0) = 0 := by
  classical
  constructor
  · refine Nat.le_zero.1 (csSup_le ⟨0, 0, ⟨by simp, by simp⟩, rfl⟩ ?_)
    rintro n ⟨T, ⟨h1, h2⟩, rfl⟩
    rw [Nat.le_zero, Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
    intro t ht
    obtain ⟨a, b, c, h3, -, -, rfl⟩ := SimpleGraph.is3Clique_iff.1 (h1 t ht)
    have h4 := h2 s(a, b) h3
    rw [Nat.le_zero, Multiset.countP_eq_zero] at h4
    exact h4 _ ht (by simp)
  · refine Nat.le_zero.1 (Nat.sInf_le ⟨∅, ⟨by simp, fun t ht h => ?_⟩, by simp⟩)
    obtain ⟨a, b, c, h3, -, -, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    exact absurd (h s(a, b) h3 (by simp)) (by simp)

def F0 : Finset (Bool × Bool × Bool) :=
  {(false, false, true), (false, true, false), (true, false, false), (true, true, true)}

theorem F0_meet : ∀ e ∈ F0, ∀ f ∈ F0, ¬Disj e f := by unfold Disj; decide

theorem F0_X : PropertyX F0 := by
  intro a a' b b' c c' h1 h2 h3
  have key : ∀ x y : Bool, x ≠ y → y = !x := by decide
  rw [key a a' h1, key b b' h2, key c c' h3]
  revert a b c
  have h : ∀ a b c : Bool, (a, b, !c) ∈ F0 → (a, !b, c) ∈ F0 → (!a, b, c) ∈ F0 →
      (!a, !b, !c) ∈ F0 := by decide
  intro a b c _ _ _
  exact h a b c

def R0 : Finset (Bool × Bool × Bool) :=
  {(false, false, true), (false, true, false), (true, false, false)}

theorem R0_isR : IsR (R0 : Set (Bool × Bool × Bool)) :=
  ⟨false, true, false, true, false, true, by simp, by simp, by simp, by simp [R0]⟩

theorem F0_matching : matchingNumber F0 = 1 := by
  refine IsGreatest.csSup_eq ⟨⟨{(false, false, true)}, by decide, by simp [IsMatching], rfl⟩, ?_⟩
  rintro m ⟨M, h1, h2, rfl⟩
  refine card_le_one.2 fun e he f hf => ?_
  by_contra hne
  exact F0_meet e (h1 he) f (h1 hf) (h2 he hf hne)

theorem F0_cover : coverNumber F0 = 2 := by
  refine IsLeast.csInf_eq ⟨⟨{.inl false, .inl true}, ?_, by decide⟩, ?_⟩
  · unfold IsCover; decide
  · rintro m ⟨S, h, rfl⟩
    by_contra hlt
    obtain ⟨x, hx⟩ := card_le_one_iff_subset_singleton.1 (by omega : #S ≤ 1)
    have key : ∀ x : Bool ⊕ Bool ⊕ Bool, ∃ e ∈ F0, .inl e.1 ≠ x ∧ .inr (.inl e.2.1) ≠ x ∧
        .inr (.inr e.2.2) ≠ x := by decide
    obtain ⟨e, he, h1, h2, h3⟩ := key x
    rcases h e he with h' | h' | h'
    exacts [h1 (mem_singleton.1 (hx h')), h2 (mem_singleton.1 (hx h')), h3 (mem_singleton.1 (hx h'))]

theorem F0_packing : packingNumberR F0 = 1 := by
  refine IsGreatest.csSup_eq ⟨⟨{R0}, fun T hT => ?_, by simp, rfl⟩, ?_⟩
  · rw [mem_singleton.1 hT]
    exact ⟨by decide, R0_isR⟩
  · rintro m ⟨K, h1, h2, rfl⟩
    have key : ∀ T ∈ K, ∃ e, e ∈ T := by
      intro T hT
      obtain ⟨-, a, a', b, b', c, c', -, -, -, h⟩ := h1 T hT
      exact ⟨(a, b, c'), by rw [← mem_coe, h]; simp⟩
    refine card_le_one.2 fun T hT T' hT' => ?_
    by_contra hne
    obtain ⟨e, he⟩ := key T hT
    obtain ⟨f, hf⟩ := key T' hT'
    exact F0_meet e ((h1 T hT).1 he) f ((h1 T' hT').1 hf) (h2 hT hT' hne e he f hf)

theorem F0_szestopalow : ∃ M₁ ⊆ F0, ∃ M₂ ⊆ F0, Disjoint M₁ M₂ ∧ IsMatching M₁ ∧ IsMatching M₂ ∧
    coverNumber F0 ≤ #M₁ + #M₂ ∧
      (∀ e f, (e ∈ M₁ ∨ e ∈ M₂) → (f ∈ M₁ ∨ f ∈ M₂) → e.1 = f.1 → e = f) ∧
      ∀ e f, (e ∈ M₁ ∨ e ∈ M₂) → (f ∈ M₁ ∨ f ∈ M₂) → e.2 = f.2 → e = f :=
  ⟨{(false, false, true)}, by decide, {(true, false, false)}, by decide, by decide,
    by simp [IsMatching], by simp [IsMatching], by rw [F0_cover]; decide, by decide, by decide⟩

end Erdos167.WeightedFourColorableStability

section

open scoped Classical

namespace Erdos167.WeightedFourColorableStability

structure Hyp (E V : Type*) where
  lab : E → V
  pt : Bool → E → V
  hcls : ∀ e f, pt false e ≠ pt true f
  hlp : ∀ e f s, lab e ≠ pt s f
  X : ∀ e f g, pt false e = pt false f → pt true e = pt true g → lab f = lab g →
    lab e ≠ lab f → pt true f ≠ pt true e → pt false g ≠ pt false e →
    ∃ h, lab h = lab e ∧ pt false h = pt false g ∧ pt true h = pt true f

variable {E V : Type*} {𝓗 : Hyp E V}

theorem bool_ne {s t : Bool} (h : ¬s = t) : s = !t := by cases s <;> cases t <;> simp_all

namespace Hyp

theorem ptne (s : Bool) (e f : E) : 𝓗.pt s e ≠ 𝓗.pt (!s) f := by
  cases s
  · exact 𝓗.hcls e f
  · exact fun h => 𝓗.hcls f e h.symm

theorem X' (s : Bool) {e f g : E} (h1 : 𝓗.pt s e = 𝓗.pt s f) (h2 : 𝓗.pt (!s) e = 𝓗.pt (!s) g)
    (h3 : 𝓗.lab f = 𝓗.lab g) (h4 : 𝓗.lab f ≠ 𝓗.lab e) (h5 : 𝓗.pt (!s) f ≠ 𝓗.pt (!s) e)
    (h6 : 𝓗.pt s g ≠ 𝓗.pt s e) :
    ∃ h, 𝓗.lab h = 𝓗.lab e ∧ 𝓗.pt s h = 𝓗.pt s g ∧ 𝓗.pt (!s) h = 𝓗.pt (!s) f := by
  cases s
  · exact 𝓗.X e f g h1 h2 h3 h4.symm h5 h6
  · obtain ⟨h, a, b, c⟩ := 𝓗.X e g f h2 h1 h3.symm (h3 ▸ h4.symm) h6 h5
    exact ⟨h, a, c, b⟩

variable (𝓗) in
def Meet (e f : E) : Prop := 𝓗.lab e = 𝓗.lab f ∨ ∃ s, 𝓗.pt s e = 𝓗.pt s f

variable (𝓗) in
def In (x : V) (e : E) : Prop := 𝓗.lab e = x ∨ ∃ s, 𝓗.pt s e = x

theorem Meet.symm {e f : E} (h : 𝓗.Meet e f) : 𝓗.Meet f e := by
  rcases h with h | ⟨s, h⟩
  exacts [.inl h.symm, .inr ⟨s, h.symm⟩]

theorem Meet.self (e : E) : 𝓗.Meet e e := .inl rfl

theorem Meet.exists_in {e f : E} (h : 𝓗.Meet e f) : ∃ x, 𝓗.In x e ∧ 𝓗.In x f := by
  rcases h with h | ⟨s, h⟩
  exacts [⟨_, .inl h, .inl rfl⟩, ⟨_, .inr ⟨s, h⟩, .inr ⟨s, rfl⟩⟩]

theorem meet_of_in {x : V} {e f : E} (h : 𝓗.In x e) (h' : 𝓗.In x f) : 𝓗.Meet e f := by
  rcases h with h | ⟨s, h⟩ <;> rcases h' with h' | ⟨s', h'⟩
  · exact .inl (h.trans h'.symm)
  · exact (𝓗.hlp _ _ _ (h.trans h'.symm)).elim
  · exact (𝓗.hlp _ _ _ (h'.trans h.symm)).elim
  · by_cases hs : s' = s
    · subst hs; exact .inr ⟨s', h.trans h'.symm⟩
    · obtain rfl := bool_ne hs
      exact (𝓗.ptne _ _ _ (h.trans h'.symm)).elim

theorem in_lab (e : E) : 𝓗.In (𝓗.lab e) e := .inl rfl
theorem in_pt (s : Bool) (e : E) : 𝓗.In (𝓗.pt s e) e := .inr ⟨s, rfl⟩

theorem in_iff (s : Bool) (x : V) (e : E) :
    𝓗.In x e ↔ x = 𝓗.lab e ∨ x = 𝓗.pt s e ∨ x = 𝓗.pt (!s) e := by
  unfold In
  constructor
  · rintro (h | ⟨s', h⟩)
    · exact .inl h.symm
    · by_cases hs : s' = s
      · subst hs; exact .inr (.inl h.symm)
      · obtain rfl := bool_ne hs
        exact .inr (.inr h.symm)
  · rintro (h | h | h)
    exacts [.inl h.symm, .inr ⟨_, h.symm⟩, .inr ⟨_, h.symm⟩]

end Hyp

theorem pt_cls {s s' : Bool} {a a' : E} (h : 𝓗.pt s a = 𝓗.pt s' a') : s = s' := by
  by_contra hs
  rw [bool_ne hs] at h
  exact 𝓗.ptne _ _ _ h.symm

structure Path (𝓗 : Hyp E V) where
  j : ℕ
  hj : 1 ≤ j
  s : Bool
  v : ℕ → V
  e : ℕ → E
  p0 : ∀ n, n < 2 * j → 𝓗.pt (s ^^ decide (n % 2 = 1)) (e n) = v n
  p1 : ∀ n, n < 2 * j → 𝓗.pt (s ^^ decide ((n + 1) % 2 = 1)) (e n) = v (n + 1)
  vi : ∀ n n', n ≤ 2 * j → n' ≤ 2 * j → v n = v n' → n = n'
  li : ∀ n n', n < 2 * j → n' < 2 * j → 𝓗.lab (e n) = 𝓗.lab (e n') → n = n'

namespace Path

variable (K : Path 𝓗)

def c (m : ℕ) : Bool := K.s ^^ decide (m % 2 = 1)

theorem c_succ (m : ℕ) : K.c (m + 1) = !K.c m := by
  unfold c
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have : (m + 1) % 2 = 1 := by omega
    cases K.s <;> simp [h, this]
  · have : (m + 1) % 2 = 0 := by omega
    cases K.s <;> simp [h, this]

theorem c_eq {m n : ℕ} (h : m % 2 = n % 2) : K.c m = K.c n := by simp [c, h]

theorem c_ne {m n : ℕ} (h : m % 2 ≠ n % 2) : K.c m = !K.c n := by
  rw [← c_succ]; exact K.c_eq (by omega)

theorem pt0 {n : ℕ} (h : n < 2 * K.j) : 𝓗.pt (K.c n) (K.e n) = K.v n := K.p0 n h
theorem pt1 {n : ℕ} (h : n < 2 * K.j) : 𝓗.pt (!K.c n) (K.e n) = K.v (n + 1) := by
  rw [← c_succ]; exact K.p1 n h

theorem in_e {n : ℕ} (h : n < 2 * K.j) (x : V) :
    𝓗.In x (K.e n) ↔ x = 𝓗.lab (K.e n) ∨ x = K.v n ∨ x = K.v (n + 1) := by
  rw [𝓗.in_iff (K.c n), K.pt0 h, K.pt1 h]

theorem v_pt {m : ℕ} (h : m ≤ 2 * K.j) : ∃ n, n < 2 * K.j ∧ 𝓗.pt (K.c m) (K.e n) = K.v m := by
  rcases Nat.lt_or_ge m (2 * K.j) with h' | h'
  · exact ⟨m, h', K.pt0 h'⟩
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := K.hj; omega⟩
    exact ⟨n, h, by rw [c_succ]; exact K.pt1 h⟩

theorem v_ne_lab {m : ℕ} (h : m ≤ 2 * K.j) (f : E) : 𝓗.lab f ≠ K.v m := by
  obtain ⟨n, -, h'⟩ := K.v_pt h
  rw [← h']; exact 𝓗.hlp _ _ _

theorem v_cls {m : ℕ} (h : m ≤ 2 * K.j) (f : E) : 𝓗.pt (!K.c m) f ≠ K.v m := by
  obtain ⟨n, -, h'⟩ := K.v_pt h
  rw [← h']; exact (𝓗.ptne _ _ _).symm

def rev : Path 𝓗 where
  j := K.j
  hj := K.hj
  s := K.s
  v n := K.v (2 * K.j - n)
  e n := K.e (2 * K.j - 1 - n)
  p0 n h := by
    have := K.p1 (2 * K.j - 1 - n) (by omega)
    rw [show 2 * K.j - 1 - n + 1 = 2 * K.j - n by omega] at this
    rw [← this]; congr 3; simp only [eq_iff_iff]; omega
  p1 n h := by
    have := K.p0 (2 * K.j - 1 - n) (by omega)
    rw [show 2 * K.j - (n + 1) = 2 * K.j - 1 - n by omega, ← this]
    congr 3; simp only [eq_iff_iff]; omega
  vi n n' h h' hh := by
    have := K.vi _ _ (by omega) (by omega) hh
    omega
  li n n' h h' hh := by
    have := K.li _ _ (by omega) (by omega) hh
    omega

theorem pt_inj {n n' : ℕ} (h : n < 2 * K.j) (h' : n' < 2 * K.j) (s : Bool)
    (he : 𝓗.pt s (K.e n) = 𝓗.pt s (K.e n')) (hp : n % 2 = n' % 2) : n = n' := by
  by_cases hs : s = K.c n
  · have hs' : s = K.c n' := hs.trans (K.c_eq hp)
    have a := K.pt0 h
    have b := K.pt0 h'
    rw [← hs] at a; rw [← hs'] at b
    exact K.vi _ _ (by omega) (by omega) (a.symm.trans (he.trans b))
  · have hs := bool_ne hs
    have hs' : s = !K.c n' := hs.trans (by rw [K.c_eq hp])
    have a := K.pt1 h
    have b := K.pt1 h'
    rw [← hs] at a; rw [← hs'] at b
    have := K.vi _ _ (by omega) (by omega) (a.symm.trans (he.trans b))
    omega

theorem pt_mem {n : ℕ} (h : n < 2 * K.j) (s : Bool) :
    ∃ m ≤ 2 * K.j, (m = n ∨ m = n + 1) ∧ 𝓗.pt s (K.e n) = K.v m := by
  by_cases hs : s = K.c n
  · exact ⟨n, by omega, .inl rfl, by rw [hs]; exact K.pt0 h⟩
  · have hs := bool_ne hs
    exact ⟨n + 1, by omega, .inr rfl, by rw [hs]; exact K.pt1 h⟩

end Path

structure Sys (𝓗 : Hyp E V) where
  ι : Type
  fι : Fintype ι
  P : ι → Path 𝓗
  cyc : Bool → Finset E
  pv : ∀ k k' n n', k ≠ k' → n ≤ 2 * (P k).j → n' ≤ 2 * (P k').j → (P k).v n ≠ (P k').v n'
  pl : ∀ k k' n n', k ≠ k' → n < 2 * (P k).j → n' < 2 * (P k').j →
    𝓗.lab ((P k).e n) ≠ 𝓗.lab ((P k').e n')
  cl : ∀ o o' h h', h ∈ cyc o → h' ∈ cyc o' → 𝓗.lab h = 𝓗.lab h' → h = h' ∧ o = o'
  cp : ∀ o s h h', h ∈ cyc o → h' ∈ cyc o → 𝓗.pt s h = 𝓗.pt s h' → h = h'
  c2 : ∀ o s h, h ∈ cyc o → ∃ h' ∈ cyc (!o), 𝓗.pt s h' = 𝓗.pt s h
  cv : ∀ o s h k n, h ∈ cyc o → n ≤ 2 * (P k).j → 𝓗.pt s h ≠ (P k).v n
  cpl : ∀ o h k n, h ∈ cyc o → n < 2 * (P k).j → 𝓗.lab h ≠ 𝓗.lab ((P k).e n)

attribute [instance] Sys.fι

namespace Sys

variable (Q : Sys 𝓗)

def On : Option Q.ι → Bool → E → Prop
  | none, o, h => h ∈ Q.cyc o
  | some k, o, h => ∃ n, n < 2 * (Q.P k).j ∧ h = (Q.P k).e n ∧ o = ((Q.P k).s ^^ decide (n % 2 = 1))

def Tch (x : V) (c : Option Q.ι) (o : Bool) : Prop := ∃ h, Q.On c o h ∧ 𝓗.In x h

def Fr (x : V) : Prop := ∀ c o, ¬Q.Tch x c o

def J (x : V) : Prop := ∃ c, Q.Tch x c true ∧ Q.Tch x c false

theorem parity_of {s : Bool} {n n' : ℕ}
    (h : (s ^^ decide (n % 2 = 1)) = (s ^^ decide (n' % 2 = 1))) : n % 2 = n' % 2 := by
  have h2 : (n % 2 = 1) ↔ (n' % 2 = 1) := by
    cases s <;> simpa using h
  omega

variable {Q}

theorem On_lab {c c' o o'} {h h' : E} (H : Q.On c o h) (H' : Q.On c' o' h')
    (hh : 𝓗.lab h = 𝓗.lab h') : c = c' ∧ o = o' ∧ h = h' := by
  rcases c with _ | k <;> rcases c' with _ | k'
  · obtain ⟨a, b⟩ := Q.cl _ _ _ _ H H' hh
    exact ⟨rfl, b, a⟩
  · obtain ⟨n, a, rfl, -⟩ := H'
    exact (Q.cpl _ _ _ _ H a hh).elim
  · obtain ⟨n, a, rfl, -⟩ := H
    exact (Q.cpl _ _ _ _ H' a hh.symm).elim
  · obtain ⟨n, a, rfl, b⟩ := H
    obtain ⟨n', a', rfl, b'⟩ := H'
    by_cases hk : k = k'
    · subst hk
      obtain rfl := (Q.P k).li _ _ a a' hh
      exact ⟨rfl, b.trans b'.symm, rfl⟩
    · exact (Q.pl _ _ _ _ hk a a' hh).elim

theorem On_pt {c c' o o'} {h h' : E} {s : Bool} (H : Q.On c o h) (H' : Q.On c' o' h')
    (hh : 𝓗.pt s h = 𝓗.pt s h') : c = c' ∧ (o = o' → h = h') := by
  rcases c with _ | k <;> rcases c' with _ | k'
  · exact ⟨rfl, fun ho => by subst ho; exact Q.cp _ _ _ _ H H' hh⟩
  · obtain ⟨n, a, rfl, -⟩ := H'
    obtain ⟨m, hm, -, h2⟩ := (Q.P k').pt_mem a s
    exact (Q.cv _ _ _ _ _ H hm (hh.trans h2)).elim
  · obtain ⟨n, a, rfl, -⟩ := H
    obtain ⟨m, hm, -, h2⟩ := (Q.P k).pt_mem a s
    exact (Q.cv _ _ _ _ _ H' hm (hh.symm.trans h2)).elim
  · obtain ⟨n, a, rfl, b⟩ := H
    obtain ⟨n', a', rfl, b'⟩ := H'
    by_cases hk : k = k'
    · subst hk
      refine ⟨rfl, fun ho => ?_⟩
      rw [b, b'] at ho
      rw [(Q.P k).pt_inj a a' s hh (parity_of ho)]
    · obtain ⟨m, hm, -, h2⟩ := (Q.P k).pt_mem a s
      obtain ⟨m', hm', -, h2'⟩ := (Q.P k').pt_mem a' s
      exact (Q.pv _ _ _ _ hk hm hm' (h2.symm.trans (hh.trans h2'))).elim

theorem On_meet {c c' o o'} {h h' : E} (H : Q.On c o h) (H' : Q.On c' o' h')
    (hh : 𝓗.Meet h h') : c = c' ∧ (o = o' → h = h') := by
  rcases hh with hh | ⟨s, hh⟩
  · have := On_lab H H' hh
    exact ⟨this.1, fun _ => this.2.2⟩
  · exact On_pt H H' hh

theorem On_uniq {c c' o o'} {h : E} (H : Q.On c o h) (H' : Q.On c' o' h) : c = c' ∧ o = o' := by
  have := On_lab H H' rfl
  exact ⟨this.1, this.2.1⟩

theorem Tch_comp {x c c' o o'} (H : Q.Tch x c o) (H' : Q.Tch x c' o') : c = c' := by
  obtain ⟨h, a, b⟩ := H
  obtain ⟨h', a', b'⟩ := H'
  exact (On_meet a a' (𝓗.meet_of_in b b')).1

theorem Tch_uniq {x c c' o o'} (hx : ¬Q.J x) (H : Q.Tch x c o) (H' : Q.Tch x c' o') :
    c = c' ∧ o = o' := by
  obtain rfl := Tch_comp H H'
  refine ⟨rfl, ?_⟩
  by_contra h
  apply hx
  cases o <;> cases o' <;> simp at h
  exacts [⟨c, H', H⟩, ⟨c, H, H'⟩]

theorem Tch_lab {f : E} {c o} (H : Q.Tch (𝓗.lab f) c o) : ∃ h, Q.On c o h ∧ 𝓗.lab h = 𝓗.lab f := by
  obtain ⟨h, a, b | ⟨s, b⟩⟩ := H
  · exact ⟨h, a, b⟩
  · exact (𝓗.hlp _ _ _ b.symm).elim

theorem Tch_pt {f : E} {s c o} (H : Q.Tch (𝓗.pt s f) c o) :
    ∃ h, Q.On c o h ∧ 𝓗.pt s h = 𝓗.pt s f := by
  obtain ⟨h, a, b | ⟨s', b⟩⟩ := H
  · exact (𝓗.hlp _ _ _ b).elim
  · by_cases hs : s' = s
    · subst hs; exact ⟨h, a, b⟩
    · obtain rfl := bool_ne hs
      exact (𝓗.ptne _ _ _ b.symm).elim

theorem not_J_lab (f : E) : ¬Q.J (𝓗.lab f) := by
  rintro ⟨c, h1, h2⟩
  obtain ⟨h, a, b⟩ := Tch_lab h1
  obtain ⟨h', a', b'⟩ := Tch_lab h2
  exact absurd (On_lab a a' (b.trans b'.symm)).2.1 (by simp)

theorem Fr.not_J {x} (h : Q.Fr x) : ¬Q.J x := fun ⟨c, h1, _⟩ => h c _ h1

theorem Tch_of_meet {c o} {f h : E} (H : Q.On c o h) (hm : 𝓗.Meet f h) (s : Bool) :
    Q.Tch (𝓗.lab f) c o ∨ Q.Tch (𝓗.pt s f) c o ∨ Q.Tch (𝓗.pt (!s) f) c o := by
  obtain ⟨x, h1, h2⟩ := hm.exists_in
  rcases (𝓗.in_iff s x f).1 h1 with rfl | rfl | rfl
  exacts [.inl ⟨h, H, h2⟩, .inr (.inl ⟨h, H, h2⟩), .inr (.inr ⟨h, H, h2⟩)]

variable (Q) in
def Vw (k : Q.ι) (K : Path 𝓗) (β : Bool) : Prop :=
  K.j = (Q.P k).j ∧
    ∀ o h, Q.On (some k) o h ↔ ∃ n, n < 2 * K.j ∧ h = K.e n ∧ o = (β ^^ decide (n % 2 = 1))

theorem Vw.self (k : Q.ι) : Q.Vw k (Q.P k) (Q.P k).s := ⟨rfl, fun _ _ => Iff.rfl⟩

theorem Vw.rev {k K β} (h : Q.Vw k K β) : Q.Vw k K.rev (!β) := by
  refine ⟨h.1, fun o e => (h.2 o e).trans ⟨?_, ?_⟩⟩
  · rintro ⟨n, hn, rfl, rfl⟩
    refine ⟨2 * K.j - 1 - n, by simp only [Path.rev]; omega, ?_, ?_⟩
    · simp only [Path.rev]; congr 1; omega
    · have : (2 * K.j - 1 - n) % 2 = 1 ↔ ¬ n % 2 = 1 := by omega
      by_cases h' : n % 2 = 1 <;> simp [this, h']
  · rintro ⟨n, hn, rfl, rfl⟩
    simp only [Path.rev] at hn ⊢
    refine ⟨2 * K.j - 1 - n, by omega, rfl, ?_⟩
    have : (2 * K.j - 1 - n) % 2 = 1 ↔ ¬ n % 2 = 1 := by omega
    by_cases h' : n % 2 = 1 <;> simp [this, h']

section view
variable {k : Q.ι} {K : Path 𝓗} {β : Bool}

theorem Vw.on (h : Q.Vw k K β) {n : ℕ} (hn : n < 2 * K.j) :
    Q.On (some k) (β ^^ decide (n % 2 = 1)) (K.e n) := (h.2 _ _).2 ⟨n, hn, rfl, rfl⟩

theorem Vw.tch0 (h : Q.Vw k K β) {n : ℕ} (hn : n < 2 * K.j) :
    Q.Tch (K.v n) (some k) (β ^^ decide (n % 2 = 1)) :=
  ⟨_, h.on hn, (K.in_e hn _).2 (.inr (.inl rfl))⟩

theorem Vw.tch1 (h : Q.Vw k K β) {n : ℕ} (hn : n < 2 * K.j) :
    Q.Tch (K.v (n + 1)) (some k) (β ^^ decide (n % 2 = 1)) :=
  ⟨_, h.on hn, (K.in_e hn _).2 (.inr (.inr rfl))⟩

theorem Vw.tchl (h : Q.Vw k K β) {n : ℕ} (hn : n < 2 * K.j) :
    Q.Tch (𝓗.lab (K.e n)) (some k) (β ^^ decide (n % 2 = 1)) := ⟨_, h.on hn, 𝓗.in_lab _⟩

theorem Vw.exT (h : Q.Vw k K β) {n : ℕ} (hn : n ≤ 2 * K.j) : ∃ o, Q.Tch (K.v n) (some k) o := by
  rcases Nat.lt_or_ge n (2 * K.j) with h' | h'
  · exact ⟨_, h.tch0 h'⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := K.hj; omega⟩
    exact ⟨_, h.tch1 hn⟩

theorem Vw.comp_v (h : Q.Vw k K β) {n : ℕ} (hn : n ≤ 2 * K.j) {c o} (H : Q.Tch (K.v n) c o) :
    c = some k := by
  obtain ⟨o', h'⟩ := h.exT hn
  exact Tch_comp H h'

theorem Vw.comp_l (h : Q.Vw k K β) {n : ℕ} (hn : n < 2 * K.j) {c o}
    (H : Q.Tch (𝓗.lab (K.e n)) c o) : c = some k ∧ o = (β ^^ decide (n % 2 = 1)) :=
  Tch_uniq (not_J_lab _) H (h.tchl hn)

theorem Vw.of_tch_lab (h : Q.Vw k K β) {f : E} {o} (H : Q.Tch (𝓗.lab f) (some k) o) :
    ∃ n, n < 2 * K.j ∧ 𝓗.lab f = 𝓗.lab (K.e n) ∧ o = (β ^^ decide (n % 2 = 1)) := by
  obtain ⟨e, a, b⟩ := Tch_lab H
  obtain ⟨n, hn, rfl, rfl⟩ := (h.2 _ _).1 a
  exact ⟨n, hn, b.symm, rfl⟩

theorem Vw.tch_v (h : Q.Vw k K β) {n : ℕ} (hn : n ≤ 2 * K.j) {c o} (H : Q.Tch (K.v n) c o) :
    ∃ m, m < 2 * K.j ∧ (m = n ∨ m + 1 = n) ∧ o = (β ^^ decide (m % 2 = 1)) := by
  obtain rfl := h.comp_v hn H
  obtain ⟨e, a, b⟩ := H
  obtain ⟨m, hm, rfl, rfl⟩ := (h.2 _ _).1 a
  refine ⟨m, hm, ?_, rfl⟩
  rcases (K.in_e hm _).1 b with b | b | b
  · exact (K.v_ne_lab hn _ b.symm).elim
  · exact .inl (K.vi _ _ (by omega) hn b.symm)
  · exact .inr (K.vi _ _ (by omega) hn b.symm)

theorem Vw.J_iff (h : Q.Vw k K β) {n : ℕ} (hn : n ≤ 2 * K.j) :
    Q.J (K.v n) ↔ 0 < n ∧ n < 2 * K.j := by
  constructor
  · rintro ⟨c, h1, h2⟩
    obtain ⟨m, a, b, d⟩ := h.tch_v hn h1
    obtain ⟨m', a', b', d'⟩ := h.tch_v hn h2
    by_contra hh
    obtain rfl : m = m' := by omega
    rw [← d] at d'; simp at d'
  · rintro ⟨h0, h1⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have a := h.tch1 (n := m) (by omega)
    have b := h.tch0 h1
    refine ⟨some k, ?_⟩
    have : (m + 1) % 2 = 1 ↔ ¬ m % 2 = 1 := by omega
    by_cases h' : m % 2 = 1 <;> cases β <;> simp_all

end view

theorem end_view {f : E} {s : Bool} {c o} (hJ : ¬Q.J (𝓗.pt s f)) (H : Q.Tch (𝓗.pt s f) c o) :
    ∃ k K, c = some k ∧ Q.Vw k K o ∧ 𝓗.pt s f = K.v 0 ∧ s = K.s := by
  obtain ⟨h, a, b⟩ := Tch_pt H
  rcases c with _ | k
  · exfalso
    obtain ⟨h', a', b'⟩ := Q.c2 o s h a
    have h1 : Q.Tch (𝓗.pt s f) none o := ⟨h, a, .inr ⟨s, b⟩⟩
    have h2 : Q.Tch (𝓗.pt s f) none (!o) := ⟨h', a', .inr ⟨s, b'.trans b⟩⟩
    exact hJ (by cases o <;> [exact ⟨_, h2, h1⟩; exact ⟨_, h1, h2⟩])
  · have key : ∀ (K : Path 𝓗) (β : Bool), Q.Vw k K β → 𝓗.pt s f = K.v 0 →
        ∃ k' K, some k = some k' ∧ Q.Vw k' K o ∧ 𝓗.pt s f = K.v 0 ∧ s = K.s := by
      intro K β hK h0
      refine ⟨k, K, rfl, ?_, h0, ?_⟩
      · rw [h0] at H
        obtain ⟨m, hm, h1, h2⟩ := hK.tch_v (by omega) H
        obtain rfl : m = 0 := by omega
        simp at h2; subst h2; exact hK
      · by_contra hs
        have h3 : s = !K.c 0 := by
          rw [bool_ne hs]; simp [Path.c]
        rw [h3] at h0
        exact K.v_cls (by omega) f h0
    obtain ⟨n, hn, rfl, rfl⟩ := a
    obtain ⟨m, hm, -, h2⟩ := (Q.P k).pt_mem hn s
    have hJ' := (Vw.self (Q := Q) k).J_iff hm
    rw [← h2, b] at hJ'
    have : m = 0 ∨ m = 2 * (Q.P k).j := by
      by_contra hh
      exact hJ (hJ'.2 (by omega))
    rcases this with rfl | rfl
    · exact key _ _ (Vw.self k) (b.symm.trans h2)
    · refine key _ _ (Vw.self k).rev (b.symm.trans (h2.trans ?_))
      simp [Path.rev]

end Sys

end Erdos167.WeightedFourColorableStability

end

section

open scoped Classical

set_option linter.unusedSectionVars false

namespace Erdos167.WeightedFourColorableStability

variable {E V : Type*} {𝓗 : Hyp E V}

def Hyp.Av (𝓗 : Hyp E V) (Z : Finset V) (h : E) : Prop := ∀ x, 𝓗.In x h → x ∉ Z

namespace Sys

variable [Fintype E]

noncomputable def side (Q : Sys 𝓗) (c : Option Q.ι) (o : Bool) : Finset E := univ.filter (Q.On c o)

structure Ctx (Q : Sys 𝓗) (Z : Finset V) (t : ℕ) : Prop where
  gain : ∀ (σ : Option Q.ι → Bool) (A : Finset E), (∀ a ∈ A, ∀ b ∈ A, 𝓗.Meet a b → a = b) →
    (∀ a ∈ A, 𝓗.Av Z a) → #A ≤ t →
    #A ≤ #(univ.filter fun m => (∃ c, Q.On c (σ c) m) ∧ ∃ a ∈ A, 𝓗.Meet a m)
  split : ∀ (k : Q.ι) (K : Path 𝓗) (β : Bool), Q.Vw k K β → ∀ h i, 𝓗.Av Z h →
    𝓗.pt K.s h = K.v 0 → Q.Fr (𝓗.pt (!K.s) h) → 𝓗.lab h = 𝓗.lab (K.e i) → i % 2 = 1 →
    i < 2 * K.j → i = 2 * K.j - 1
  swap : ∀ c o e h s, Q.On c o e → 𝓗.Av Z h → 𝓗.lab h = 𝓗.lab e → 𝓗.pt s h = 𝓗.pt s e →
    Q.J (𝓗.pt (!s) e) → ¬Q.Fr (𝓗.pt (!s) h)
  swap2 : ∀ (k : Q.ι) (K : Path 𝓗) (β : Bool), Q.Vw k K β → 2 ≤ K.j → ∀ g g', 𝓗.Av Z g →
    𝓗.Av Z g' → 𝓗.pt K.s g = K.v 0 → 𝓗.lab g = 𝓗.lab (K.e (2 * K.j - 1)) →
    𝓗.pt K.s g' = K.v (2 * K.j) → 𝓗.lab g' = 𝓗.lab (K.e 0) →
    𝓗.pt (!K.s) g' = 𝓗.pt (!K.s) g → ¬Q.Fr (𝓗.pt (!K.s) g)
  pair : ∀ c o e c' o' e', Q.On c o e → Q.On c' o' e' → (∀ s, 𝓗.pt s e = 𝓗.pt s e') → e = e'

variable {Q : Sys 𝓗} {Z : Finset V} {t : ℕ}

def Hit (Q : Sys 𝓗) (X : Set E) (c : Option Q.ι) (o : Bool) : Prop :=
  ∃ h ∈ X, ∃ m, Q.On c o m ∧ 𝓗.Meet h m

theorem Ctx.gen (C : Q.Ctx Z t) (D : Finset (Option Q.ι)) (o : Option Q.ι → Bool) (X Y : Finset E)
    (hXt : #X ≤ t) (hX : ∀ h ∈ X, 𝓗.Av Z h) (hY : ∀ h ∈ Y, ∃ c ∈ D, Q.On c (o c) h)
    (hd : ∀ h ∈ X, h ∉ Y) (hT : ∀ a, a ∈ X ∨ a ∈ Y → ∀ b, b ∈ X ∨ b ∈ Y → 𝓗.Meet a b → a = b)
    (hc : ∑ c ∈ D, #(Q.side c (o c)) < #X + #Y) :
    ∃ c, c ∉ D ∧ Q.Hit X c true ∧ Q.Hit X c false := by
  by_contra hcon
  push Not at hcon
  set σ : Option Q.ι → Bool := fun c => if c ∈ D then o c else if Q.Hit X c true then false else true
    with hσ
  have h1 := C.gain σ X (fun a ha b hb => hT a (.inl ha) b (.inl hb)) hX hXt
  set B := univ.filter fun m => (∃ c, Q.On c (σ c) m) ∧ ∃ a ∈ X, 𝓗.Meet a m with hB
  have h2 : ∀ m ∈ B, m ∈ D.biUnion (fun c => Q.side c (o c)) := by
    intro m hm
    obtain ⟨-, ⟨c, hc1⟩, a, ha, ham⟩ := mem_filter.1 hm
    by_cases hD : c ∈ D
    · exact mem_biUnion.2 ⟨c, hD, mem_filter.2 ⟨mem_univ _, by simpa [hσ, hD] using hc1⟩⟩
    · exfalso
      by_cases ht : Q.Hit X c true
      · exact hcon c hD ht ⟨a, ha, m, by simpa [hσ, hD, ht] using hc1, ham⟩
      · exact ht ⟨a, ha, m, by simpa [hσ, hD, ht] using hc1, ham⟩
  have h3 : ∀ m ∈ Y, m ∈ D.biUnion (fun c => Q.side c (o c)) := by
    intro m hm
    obtain ⟨c, hD, hc1⟩ := hY m hm
    exact mem_biUnion.2 ⟨c, hD, mem_filter.2 ⟨mem_univ _, hc1⟩⟩
  have h4 : Disjoint B Y := by
    refine disjoint_left.2 fun m hm hmY => ?_
    obtain ⟨-, -, a, ha, ham⟩ := mem_filter.1 hm
    have := hT a (.inl ha) m (.inr hmY) ham
    subst this
    exact hd a ha hmY
  have h5 : #B + #Y ≤ ∑ c ∈ D, #(Q.side c (o c)) := by
    rw [← card_union_of_disjoint h4]
    refine (card_le_card fun m hm => ?_).trans card_biUnion_le
    rcases mem_union.1 hm with h | h
    exacts [h2 m h, h3 m h]
  omega

theorem Vw.side_le {k : Q.ι} {K : Path 𝓗} {β : Bool} (h : Q.Vw k K β) :
    #(Q.side (some k) β) ≤ K.j := by
  have : Q.side (some k) β ⊆ (range K.j).image fun i => K.e (2 * i) := by
    intro e he
    obtain ⟨n, hn, rfl, h2⟩ := (h.2 _ _).1 (mem_filter.1 he).2
    have h3 : ¬ n % 2 = 1 := by
      intro h'; rw [h'] at h2; cases β <;> simp at h2
    exact mem_image.2 ⟨n / 2, mem_range.2 (by omega), by congr 1; omega⟩
  exact (card_le_card this).trans (card_image_le.trans (by simp))

def Clean (𝓗 : Hyp E V) (Z : Finset V) (L : ℕ) (K : Path 𝓗) : Prop :=
  K.j ≤ L ∧ ∀ n, n < 2 * K.j → 𝓗.Av Z (K.e n)

theorem Clean.rev {L : ℕ} {K : Path 𝓗} (h : Clean 𝓗 Z L K) : Clean 𝓗 Z L K.rev :=
  ⟨h.1, fun n hn => h.2 _ (by simp only [Path.rev] at hn ⊢; omega)⟩

theorem _root_.Erdos167.WeightedFourColorableStability.Path.meet_e (K : Path 𝓗) {n n' : ℕ} (h : n < 2 * K.j) (h' : n' < 2 * K.j)
    (hm : 𝓗.Meet (K.e n) (K.e n')) : n = n' ∨ n = n' + 1 ∨ n' = n + 1 := by
  rcases hm with hm | ⟨s, hm⟩
  · exact .inl (K.li _ _ h h' hm)
  · obtain ⟨m, a, b, c⟩ := K.pt_mem h s
    obtain ⟨m', a', b', c'⟩ := K.pt_mem h' s
    have := K.vi _ _ a a' (c.symm.trans (hm.trans c'))
    omega

theorem _root_.Erdos167.WeightedFourColorableStability.Path.meet_iff (K : Path 𝓗) {f : E} {n : ℕ} (h : n < 2 * K.j) (s : Bool)
    (hm : 𝓗.Meet f (K.e n)) : 𝓗.lab f = 𝓗.lab (K.e n) ∨ 𝓗.pt s f = K.v n ∨ 𝓗.pt s f = K.v (n + 1) ∨
      𝓗.pt (!s) f = K.v n ∨ 𝓗.pt (!s) f = K.v (n + 1) := by
  obtain ⟨x, h1, h2⟩ := hm.exists_in
  rcases (K.in_e h x).1 h2 with rfl | rfl | rfl <;> rcases (𝓗.in_iff s _ f).1 h1 with h3 | h3 | h3
  · exact .inl h3.symm
  · exact (𝓗.hlp _ _ _ h3).elim
  · exact (𝓗.hlp _ _ _ h3).elim
  · exact (K.v_ne_lab (by omega) _ h3.symm).elim
  · exact .inr (.inl h3.symm)
  · exact .inr (.inr (.inr (.inl h3.symm)))
  · exact (K.v_ne_lab (by omega) _ h3.symm).elim
  · exact .inr (.inr (.inl h3.symm))
  · exact .inr (.inr (.inr (.inr h3.symm)))

theorem union_ok {k : Q.ι} {K : Path 𝓗} {β : Bool} (hK : Q.Vw k K β) (X : List E) (I : Finset ℕ)
    (hP : X.Pairwise fun a b => ¬𝓗.Meet a b)
    (hI : ∀ n ∈ I, n < 2 * K.j) (hII : ∀ n ∈ I, n + 1 ∉ I)
    (hXI : ∀ h ∈ X, ∀ n ∈ I, ¬𝓗.Meet h (K.e n)) :
    (∀ a ∈ X.toFinset ∪ I.image K.e, ∀ b ∈ X.toFinset ∪ I.image K.e, 𝓗.Meet a b → a = b) ∧
      #(X.toFinset ∪ I.image K.e) = X.length + #I := by
  have hX : ∀ a ∈ X, ∀ b ∈ X, 𝓗.Meet a b → a = b := by
    intro a ha b hb hab
    by_contra hne
    haveI : Std.Symm fun a b => ¬𝓗.Meet a b := ⟨fun _ _ h h' => h h'.symm⟩
    exact hP.forall ha hb hne hab
  have hXn : X.Nodup := hP.imp fun {a b} h h' => h (by rw [h']; exact Hyp.Meet.self _)
  have hIm : ∀ n ∈ I, ∀ n' ∈ I, 𝓗.Meet (K.e n) (K.e n') → n = n' := by
    intro n hn n' hn' h
    rcases K.meet_e (hI _ hn) (hI _ hn') h with h | h | h
    · exact h
    · subst h; exact (hII _ hn' hn).elim
    · subst h; exact (hII _ hn hn').elim
  constructor
  · intro a ha b hb hab
    simp only [mem_union, List.mem_toFinset, mem_image] at ha hb
    rcases ha with ha | ⟨n, hn, rfl⟩ <;> rcases hb with hb | ⟨n', hn', rfl⟩
    · exact hX a ha b hb hab
    · exact (hXI _ ha _ hn' hab).elim
    · exact (hXI _ hb _ hn hab.symm).elim
    · rw [hIm _ hn _ hn' hab]
  · rw [card_union_of_disjoint, List.toFinset_card_of_nodup hXn, card_image_of_injOn]
    · intro n hn n' hn' h
      exact hIm n hn n' hn' (by rw [h]; exact Hyp.Meet.self _)
    · refine disjoint_left.2 fun a ha hb => ?_
      obtain ⟨n, hn, rfl⟩ := mem_image.1 hb
      exact hXI _ (List.mem_toFinset.1 ha) n hn (Hyp.Meet.self _)

theorem hit_of {k : Q.ι} {K : Path 𝓗} {β : Bool} (hK : Q.Vw k K β) {X : List E} {I : Finset ℕ}
    (hI : ∀ n ∈ I, n < 2 * K.j) {c : Option Q.ι} (hc : c ≠ some k) {o : Bool}
    (h : Q.Hit ((X.toFinset ∪ I.image K.e : Finset E) : Set E) c o) : Q.Hit {h | h ∈ X} c o := by
  obtain ⟨h, hh, m, h1, h2⟩ := h
  simp only [coe_union, Set.mem_union, mem_coe, List.mem_toFinset, mem_image] at hh
  rcases hh with hh | ⟨n, hn, rfl⟩
  · exact ⟨h, hh, m, h1, h2⟩
  · exact (hc (On_meet (hK.on (hI n hn)) h1 h2).1.symm).elim

theorem Ctx.ex1 {L : ℕ} (C : Q.Ctx Z t) (hL : 3 + 4 * L ≤ t) {k : Q.ι} {K : Path 𝓗} {β : Bool}
    (hK : Q.Vw k K β) (hc : Clean 𝓗 Z L K) (X : List E) (I : Finset ℕ)
    (hlen : X.length ≤ 3) (hX : ∀ h ∈ X, 𝓗.Av Z h) (hP : X.Pairwise fun a b => ¬𝓗.Meet a b)
    (hI : ∀ n ∈ I, n < 2 * K.j) (hII : ∀ n ∈ I, n + 1 ∉ I)
    (hXI : ∀ h ∈ X, ∀ n ∈ I, ¬𝓗.Meet h (K.e n))
    (hcard : K.j < X.length + #I) :
    ∃ c, c ≠ some k ∧ Q.Hit {h | h ∈ X} c true ∧ Q.Hit {h | h ∈ X} c false := by
  obtain ⟨h1, h2⟩ := union_ok hK X I hP hI hII hXI
  have h3 : #I ≤ 2 * K.j := by
    have := card_le_card (t := range (2 * K.j)) fun n hn => mem_range.2 (hI n hn)
    simpa using this
  have := hc.1
  obtain ⟨c, hcD, a, b⟩ := C.gen {some k} (fun _ => β) (X.toFinset ∪ I.image K.e) ∅
    (by omega) (by
      intro h hh
      simp only [mem_union, List.mem_toFinset, mem_image] at hh
      rcases hh with hh | ⟨n, hn, rfl⟩
      exacts [hX h hh, hc.2 n (hI n hn)]) (by simp) (by simp)
    (by simpa using h1) (by
      have := hK.side_le
      simp only [sum_singleton, card_empty]; omega)
  have hcD : c ≠ some k := by simpa using hcD
  exact ⟨c, hcD, hit_of hK hI hcD a, hit_of hK hI hcD b⟩

theorem Ctx.ex2 {L : ℕ} (C : Q.Ctx Z t) (hL : 3 + 4 * L ≤ t) {k k' : Q.ι} {K K' : Path 𝓗}
    {β β' : Bool} (hK : Q.Vw k K β) (hK' : Q.Vw k' K' β') (hne : k ≠ k') (hc : Clean 𝓗 Z L K)
    (X : List E) (I I' : Finset ℕ) (hc' : Clean 𝓗 Z L K' ∨ ∀ n ∈ I', n % 2 = 0)
    (hlen : X.length ≤ 3) (hX : ∀ h ∈ X, 𝓗.Av Z h) (hP : X.Pairwise fun a b => ¬𝓗.Meet a b)
    (hI : ∀ n ∈ I, n < 2 * K.j) (hII : ∀ n ∈ I, n + 1 ∉ I)
    (hI' : ∀ n ∈ I', n < 2 * K'.j) (hII' : ∀ n ∈ I', n + 1 ∉ I')
    (hXI : ∀ h ∈ X, ∀ n ∈ I, ¬𝓗.Meet h (K.e n))
    (hXI' : ∀ h ∈ X, ∀ n ∈ I', ¬𝓗.Meet h (K'.e n))
    (hcard : K.j + K'.j < X.length + #I + #I') :
    ∃ c, c ≠ some k ∧ c ≠ some k' ∧ Q.Hit {h | h ∈ X} c true ∧ Q.Hit {h | h ∈ X} c false := by
  obtain ⟨h1, h2⟩ := union_ok hK X I hP hI hII hXI
  obtain ⟨h1', h2'⟩ := union_ok hK' [] I' (by simp) hI' hII' (by simp)
  simp only [List.toFinset_nil, empty_union, List.length_nil, Nat.zero_add] at h1' h2'
  have h3 : #I ≤ 2 * K.j := by
    have := card_le_card (t := range (2 * K.j)) fun n hn => mem_range.2 (hI n hn)
    simpa using this
  have h3' : #I' ≤ 2 * K'.j := by
    have := card_le_card (t := range (2 * K'.j)) fun n hn => mem_range.2 (hI' n hn)
    simpa using this
  have hcL := hc.1
  set A := X.toFinset ∪ I.image K.e with hA
  set B := I'.image K'.e with hB
  have hAB : ∀ a ∈ A, ∀ b ∈ B, ¬𝓗.Meet a b := by
    intro a ha b hb hab
    simp only [hA, hB, mem_union, List.mem_toFinset, mem_image] at ha hb
    obtain ⟨n', hn', rfl⟩ := hb
    rcases ha with ha | ⟨n, hn, rfl⟩
    · exact hXI' _ ha _ hn' hab
    · have := (On_meet (hK.on (hI n hn)) (hK'.on (hI' n' hn')) hab).1
      exact hne (by simpa using this)
  have hAA : ∀ h ∈ A, 𝓗.Av Z h := by
    intro h hh
    simp only [hA, mem_union, List.mem_toFinset, mem_image] at hh
    rcases hh with hh | ⟨n, hn, rfl⟩
    exacts [hX h hh, hc.2 n (hI n hn)]
  have hT : ∀ a, a ∈ A ∨ a ∈ B → ∀ b, b ∈ A ∨ b ∈ B → 𝓗.Meet a b → a = b := by
    rintro a (ha | ha) b (hb | hb) hab
    exacts [h1 a ha b hb hab, (hAB _ ha _ hb hab).elim, (hAB _ hb _ ha hab.symm).elim,
      h1' a ha b hb hab]
  have hdis : ∀ h ∈ A, h ∉ B := fun h ha hb => hAB h ha h hb (Hyp.Meet.self _)
  have hs1 := hK.side_le
  have hs2 := hK'.side_le
  have hsk : (some k' : Option Q.ι) ≠ some k := by simpa using fun h => hne h.symm
  have hsum : ∑ c ∈ ({some k, some k'} : Finset (Option Q.ι)),
      #(Q.side c (if c = some k then β else β')) ≤ K.j + K'.j := by
    rw [sum_pair hsk.symm]
    simp only [ite_true, hsk, ite_false]
    omega
  rcases hc' with hc' | hc'
  · have hcL' := hc'.1
    obtain ⟨c, hcD, a, b⟩ := C.gen {some k, some k'} (fun c => if c = some k then β else β')
      (A ∪ B) ∅ (by rw [card_union_of_disjoint (disjoint_left.2 hdis)]; omega) (by
        intro h hh
        rcases mem_union.1 hh with hh | hh
        · exact hAA h hh
        · obtain ⟨n, hn, rfl⟩ := mem_image.1 hh
          exact hc'.2 n (hI' n hn)) (by simp) (by simp)
      (by simpa using hT) (by
        rw [card_union_of_disjoint (disjoint_left.2 hdis)]
        simp only [card_empty]; omega)
    simp only [mem_insert, mem_singleton, not_or] at hcD
    have key : ∀ o, Q.Hit ((A ∪ B : Finset E) : Set E) c o → Q.Hit (A : Set E) c o := by
      rintro o ⟨h, hh, m, h4, h5⟩
      rcases mem_union.1 (mem_coe.1 hh) with hh | hh
      · exact ⟨h, hh, m, h4, h5⟩
      · obtain ⟨n, hn, rfl⟩ := mem_image.1 hh
        exact (hcD.2 (On_meet (hK'.on (hI' n hn)) h4 h5).1.symm).elim
    exact ⟨c, hcD.1, hcD.2, hit_of hK hI hcD.1 (key _ a), hit_of hK hI hcD.1 (key _ b)⟩
  · obtain ⟨c, hcD, a, b⟩ := C.gen {some k, some k'} (fun c => if c = some k then β else β')
      A B (by omega) hAA (by
        intro h hh
        obtain ⟨n, hn, rfl⟩ := mem_image.1 hh
        refine ⟨some k', by simp, ?_⟩
        have := hK'.on (hI' n hn)
        simp only [hsk, ite_false]
        simpa [show ¬ n % 2 = 1 by have := hc' n hn; omega] using this) hdis hT (by omega)
    simp only [mem_insert, mem_singleton, not_or] at hcD
    exact ⟨c, hcD.1, hcD.2, hit_of hK hI hcD.1 a, hit_of hK hI hcD.1 b⟩

theorem card_ge {N a : ℕ} {p : ℕ → Prop} (φ : ℕ → ℕ) (h1 : ∀ i < a, φ i < N ∧ p (φ i))
    (h2 : ∀ i < a, ∀ i' < a, φ i = φ i' → i = i') : a ≤ #((range N).filter p) := by
  have := card_le_card_of_injOn (s := range a) (t := (range N).filter p) φ
    (by intro i hi; simpa using h1 i (by simpa using hi))
    (by intro i hi i' hi' h; exact h2 i (by simpa using hi) i' (by simpa using hi') h)
  simpa using this

theorem Vw.end_v {k : Q.ι} {K : Path 𝓗} {β : Bool} (hK : Q.Vw k K β) {f : E} {s o : Bool}
    (hJ : ¬Q.J (𝓗.pt s f)) (H : Q.Tch (𝓗.pt s f) (some k) o) :
    s = K.s ∧ (𝓗.pt s f = K.v 0 ∨ 𝓗.pt s f = K.v (2 * K.j)) := by
  obtain ⟨h, a, b⟩ := Tch_pt H
  obtain ⟨n, hn, rfl, rfl⟩ := (hK.2 _ _).1 a
  obtain ⟨m, hm, -, h2⟩ := K.pt_mem hn s
  have h3 : 𝓗.pt s f = K.v m := b.symm.trans h2
  have hJ' := hK.J_iff hm
  rw [← h3] at hJ'
  have h4 : m = 0 ∨ m = 2 * K.j := by
    by_contra hh
    exact hJ (hJ'.2 (by omega))
  refine ⟨?_, by rcases h4 with rfl | rfl <;> simp [h3]⟩
  have h5 : K.c m = K.s := by
    have : ¬ m % 2 = 1 := by omega
    simp [Path.c, this]
  by_contra hs
  have := bool_ne hs
  rw [this, ← h5] at h3
  exact K.v_cls hm f h3

theorem Ctx.special (C : Q.Ctx Z t) (ht : 1 ≤ t) {h : E} (ha : 𝓗.Av Z h)
    (hJ : ∀ s, ¬Q.J (𝓗.pt s h)) :
    ∃ k K β, Q.Vw k K β ∧ 𝓗.pt K.s h = K.v 0 ∧ ∃ n, n < 2 * K.j ∧ n % 2 = 1 ∧
      𝓗.lab h = 𝓗.lab (K.e n) := by
  obtain ⟨c, -, h1, h2⟩ := C.gen ∅ (fun _ => true) {h} ∅ (by simpa using ht) (by simpa using ha)
    (by simp) (by simp) (by simp) (by simp)
  have key : ∀ s o, Q.Tch (𝓗.pt s h) c o → Q.Tch (𝓗.lab h) c (!o) →
      ∃ k K β, Q.Vw k K β ∧ 𝓗.pt K.s h = K.v 0 ∧ ∃ n, n < 2 * K.j ∧ n % 2 = 1 ∧
      𝓗.lab h = 𝓗.lab (K.e n) := by
    intro s o h3 h4
    obtain ⟨k, K, rfl, hK, h5, rfl⟩ := end_view (hJ s) h3
    obtain ⟨n, hn, h6, h7⟩ := hK.of_tch_lab h4
    refine ⟨k, K, o, hK, h5, n, hn, ?_, h6⟩
    by_contra h8
    simp [h8] at h7
  have key2 : ∀ o, Q.Tch (𝓗.pt false h) c o → ∀ o', ¬Q.Tch (𝓗.pt true h) c o' := by
    intro o h3 o' h4
    obtain ⟨k, K, rfl, hK, -, h5⟩ := end_view (hJ _) h3
    have := (hK.end_v (hJ _) h4).1
    rw [← h5] at this
    simp at this
  obtain ⟨h', hh, m, a, b⟩ := h1
  obtain rfl : h' = h := by simpa using hh
  obtain ⟨h'', hh, m', a', b'⟩ := h2
  obtain rfl : h'' = h' := by simpa using hh
  rcases Tch_of_meet a b false with h3 | h3 | h3 <;>
    rcases Tch_of_meet a' b' false with h4 | h4 | h4
  · exact absurd (Tch_uniq (not_J_lab _) h3 h4).2 (by simp)
  · exact key _ _ h4 h3
  · exact key _ _ h4 h3
  · exact key _ _ h3 h4
  · exact absurd (Tch_uniq (hJ _) h3 h4).2 (by simp)
  · exact (key2 _ h3 _ h4).elim
  · exact key _ _ h3 h4
  · exact (key2 _ h4 _ h3).elim
  · exact absurd (Tch_uniq (hJ _) h3 h4).2 (by simp)

end Sys

end Erdos167.WeightedFourColorableStability

end

section

open scoped Classical

set_option linter.unusedSectionVars false

namespace Erdos167.WeightedFourColorableStability

variable {E V : Type*} [Fintype E] {𝓗 : Hyp E V}

theorem Path.c_zero (K : Path 𝓗) : K.c 0 = K.s := by simp [Path.c]
theorem Path.c_end (K : Path 𝓗) : K.c (2 * K.j) = K.s := by simp [Path.c]

theorem Path.meetA (K : Path 𝓗) {f : E} {m n : ℕ} (hm : m ≤ 2 * K.j) (hn : n < 2 * K.j)
    (hv : 𝓗.pt (K.c m) f = K.v m) (hw : ∀ i ≤ 2 * K.j, 𝓗.pt (!K.c m) f ≠ K.v i)
    (h : 𝓗.Meet f (K.e n)) : n = m ∨ n + 1 = m ∨ 𝓗.lab f = 𝓗.lab (K.e n) := by
  rcases K.meet_iff hn (K.c m) h with h | h | h | h | h
  · exact .inr (.inr h)
  · exact .inl (K.vi _ _ (by omega) hm (h.symm.trans hv))
  · exact .inr (.inl (K.vi _ _ (by omega) hm (h.symm.trans hv)))
  · exact (hw _ (by omega) h).elim
  · exact (hw _ (by omega) h).elim

theorem Path.meetB (K : Path 𝓗) {f : E} {m m' n : ℕ} (hm : m ≤ 2 * K.j) (hm' : m' ≤ 2 * K.j)
    (hn : n < 2 * K.j) (hv : 𝓗.pt (K.c m) f = K.v m)
    (hw : ∀ i ≤ 2 * K.j, 𝓗.pt (!K.c m) f = K.v i → i = m')
    (h : 𝓗.Meet f (K.e n)) :
    n = m ∨ n + 1 = m ∨ n = m' ∨ n + 1 = m' ∨ 𝓗.lab f = 𝓗.lab (K.e n) := by
  rcases K.meet_iff hn (K.c m) h with h | h | h | h | h
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inl (K.vi _ _ (by omega) hm (h.symm.trans hv))
  · exact .inr (.inl (K.vi _ _ (by omega) hm (h.symm.trans hv)))
  · exact .inr (.inr (.inl (hw _ (by omega) h)))
  · exact .inr (.inr (.inr (.inl (hw _ (by omega) h))))

theorem Path.meet0 (K : Path 𝓗) {f : E} {n : ℕ} (hn : n < 2 * K.j) (s : Bool)
    (hw : ∀ i ≤ 2 * K.j, 𝓗.pt s f ≠ K.v i) (hw' : ∀ i ≤ 2 * K.j, 𝓗.pt (!s) f ≠ K.v i)
    (h : 𝓗.Meet f (K.e n)) : 𝓗.lab f = 𝓗.lab (K.e n) := by
  rcases K.meet_iff hn s h with h | h | h | h | h
  · exact h
  · exact (hw _ (by omega) h).elim
  · exact (hw _ (by omega) h).elim
  · exact (hw' _ (by omega) h).elim
  · exact (hw' _ (by omega) h).elim

theorem not_meet (s : Bool) {a b : E} (h1 : 𝓗.lab a ≠ 𝓗.lab b) (h2 : 𝓗.pt s a ≠ 𝓗.pt s b)
    (h3 : 𝓗.pt (!s) a ≠ 𝓗.pt (!s) b) : ¬𝓗.Meet a b := by
  rintro (h | ⟨s', h⟩)
  · exact h1 h
  · by_cases hs : s' = s
    · subst hs; exact h2 h
    · obtain rfl := bool_ne hs; exact h3 h

namespace Sys

variable {Q : Sys 𝓗} {Z : Finset V} {t L : ℕ}

theorem Vw.fr_ne {k K β} (hK : Q.Vw k K β) {x : V} (hx : Q.Fr x) : ∀ i ≤ 2 * K.j, x ≠ K.v i := by
  rintro i hi rfl
  obtain ⟨o, h⟩ := hK.exT hi
  exact hx _ _ h

theorem Vw.nj_ne {k K β} (hK : Q.Vw k K β) {f : E} (hx : ¬Q.J (𝓗.pt (!K.s) f)) :
    ∀ i ≤ 2 * K.j, 𝓗.pt (!K.s) f ≠ K.v i := by
  intro i hi h
  have h1 := hK.J_iff hi
  rw [← h] at h1
  have h2 : i = 0 ∨ i = 2 * K.j := by
    by_contra hh; exact hx (h1.2 (by omega))
  have h3 : K.c i = K.s := by rcases h2 with rfl | rfl; exacts [K.c_zero, K.c_end]
  rw [← h3] at h
  exact K.v_cls hi f h

theorem Vw.other_ne {k k' K K' β β'} (hK : Q.Vw k K β) (hK' : Q.Vw k' K' β') (hne : k ≠ k')
    {i : ℕ} (hi : i ≤ 2 * K.j) : ∀ i' ≤ 2 * K'.j, K.v i ≠ K'.v i' := by
  intro i' hi' h
  obtain ⟨o, h1⟩ := hK.exT hi
  rw [h] at h1
  exact hne (by simpa using hK'.comp_v hi' h1)

theorem Vw.lab_ne {k k' K K' β β'} (hK : Q.Vw k K β) (hK' : Q.Vw k' K' β') (hne : k ≠ k')
    {i : ℕ} (hi : i < 2 * K.j) : ∀ i' < 2 * K'.j, 𝓗.lab (K.e i) ≠ 𝓗.lab (K'.e i') := by
  intro i' hi' h
  have h1 := hK.tchl hi
  rw [h] at h1
  exact hne (by simpa using (hK'.comp_l hi' h1).1)

theorem Ctx.path1 (C : Q.Ctx Z t) (hL : 3 + 4 * L ≤ t) {k : Q.ι} {K : Path 𝓗} {β : Bool}
    (hK : Q.Vw k K β) (hc : Clean 𝓗 Z L K) (X : List E) (p : ℕ → Prop) (a : ℕ) (φ : ℕ → ℕ)
    (hlen : X.length ≤ 3) (hX : ∀ h ∈ X, 𝓗.Av Z h) (hP : X.Pairwise fun a b => ¬𝓗.Meet a b)
    (hII : ∀ n, p n → ¬p (n + 1))
    (hXI : ∀ h ∈ X, ∀ n < 2 * K.j, p n → ¬𝓗.Meet h (K.e n))
    (h1 : ∀ i < a, φ i < 2 * K.j ∧ p (φ i)) (h2 : ∀ i < a, ∀ i' < a, φ i = φ i' → i = i')
    (hcard : K.j < X.length + a) :
    ∃ c, c ≠ some k ∧ Q.Hit {h | h ∈ X} c true ∧ Q.Hit {h | h ∈ X} c false := by
  have := card_ge φ h1 h2
  refine C.ex1 hL hK hc X ((range (2 * K.j)).filter p) hlen hX hP ?_ ?_ ?_ (by omega)
  · intro n hn; exact mem_range.1 (mem_filter.1 hn).1
  · intro n hn hn'; exact hII n (mem_filter.1 hn).2 (mem_filter.1 hn').2
  · intro h hh n hn; exact hXI h hh n (mem_range.1 (mem_filter.1 hn).1) (mem_filter.1 hn).2

theorem Ctx.path2 (C : Q.Ctx Z t) (hL : 3 + 4 * L ≤ t) {k k' : Q.ι} {K K' : Path 𝓗}
    {β β' : Bool} (hK : Q.Vw k K β) (hK' : Q.Vw k' K' β') (hne : k ≠ k') (hc : Clean 𝓗 Z L K)
    (X : List E) (p p' : ℕ → Prop) (a a' : ℕ) (φ φ' : ℕ → ℕ)
    (hc' : Clean 𝓗 Z L K' ∨ ∀ n, p' n → n % 2 = 0)
    (hlen : X.length ≤ 3) (hX : ∀ h ∈ X, 𝓗.Av Z h) (hP : X.Pairwise fun a b => ¬𝓗.Meet a b)
    (hII : ∀ n, p n → ¬p (n + 1)) (hII' : ∀ n, p' n → ¬p' (n + 1))
    (hXI : ∀ h ∈ X, ∀ n < 2 * K.j, p n → ¬𝓗.Meet h (K.e n))
    (hXI' : ∀ h ∈ X, ∀ n < 2 * K'.j, p' n → ¬𝓗.Meet h (K'.e n))
    (h1 : ∀ i < a, φ i < 2 * K.j ∧ p (φ i)) (h2 : ∀ i < a, ∀ i' < a, φ i = φ i' → i = i')
    (h1' : ∀ i < a', φ' i < 2 * K'.j ∧ p' (φ' i)) (h2' : ∀ i < a', ∀ i' < a', φ' i = φ' i' → i = i')
    (hcard : K.j + K'.j < X.length + a + a') :
    ∃ c, c ≠ some k ∧ c ≠ some k' ∧ Q.Hit {h | h ∈ X} c true ∧ Q.Hit {h | h ∈ X} c false := by
  have := card_ge φ h1 h2
  have := card_ge φ' h1' h2'
  refine C.ex2 hL hK hK' hne hc X ((range (2 * K.j)).filter p) ((range (2 * K'.j)).filter p')
    (hc'.imp id ?_) hlen hX hP ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  · intro h n hn; exact h n (mem_filter.1 hn).2
  · intro n hn; exact mem_range.1 (mem_filter.1 hn).1
  · intro n hn hn'; exact hII n (mem_filter.1 hn).2 (mem_filter.1 hn').2
  · intro n hn; exact mem_range.1 (mem_filter.1 hn).1
  · intro n hn hn'; exact hII' n (mem_filter.1 hn).2 (mem_filter.1 hn').2
  · intro h hh n hn; exact hXI h hh n (mem_range.1 (mem_filter.1 hn).1) (mem_filter.1 hn).2
  · intro h hh n hn; exact hXI' h hh n (mem_range.1 (mem_filter.1 hn).1) (mem_filter.1 hn).2

theorem Hit.nil {c o} : ¬Q.Hit {h | h ∈ ([] : List E)} c o := by
  rintro ⟨h, hh, -⟩; simp at hh

theorem Hit.cons {a : E} {X : List E} {c o} (h : Q.Hit {h | h ∈ a :: X} c o) (s : Bool) :
    Q.Tch (𝓗.lab a) c o ∨ Q.Tch (𝓗.pt s a) c o ∨ Q.Tch (𝓗.pt (!s) a) c o ∨
      Q.Hit {h | h ∈ X} c o := by
  obtain ⟨h, hh, m, h1, h2⟩ := h
  rcases List.mem_cons.1 hh with rfl | hh
  · rcases Tch_of_meet h1 h2 s with h | h | h
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h))]
  · exact .inr (.inr (.inr ⟨h, hh, m, h1, h2⟩))

theorem special_view {k K β} (hK : Q.Vw k K β) {h : E} {s o : Bool} (hJ : ¬Q.J (𝓗.pt s h))
    (h1 : Q.Tch (𝓗.pt s h) (some k) o) (h2 : Q.Tch (𝓗.lab h) (some k) (!o)) :
    s = K.s ∧ (𝓗.pt K.s h = K.v 0 ∧ (∃ n < 2 * K.j, n % 2 = 1 ∧ 𝓗.lab h = 𝓗.lab (K.e n)) ∨
      𝓗.pt K.s h = K.v (2 * K.j) ∧ (∃ n < 2 * K.j, n % 2 = 0 ∧ 𝓗.lab h = 𝓗.lab (K.e n))) := by
  obtain ⟨hs, h3⟩ := hK.end_v hJ h1
  obtain ⟨n, hn, h4, h5⟩ := hK.of_tch_lab h2
  subst hs
  have hj := K.hj
  refine ⟨rfl, ?_⟩
  rcases h3 with h3 | h3
  · refine .inl ⟨h3, n, hn, ?_, h4⟩
    rw [h3] at h1
    obtain ⟨m, hm, h6, h7⟩ := hK.tch_v (by omega) h1
    obtain rfl : m = 0 := by omega
    by_contra h8
    simp [h8] at h5 h7
    simp [h7] at h5
  · refine .inr ⟨h3, n, hn, ?_, h4⟩
    rw [h3] at h1
    obtain ⟨m, hm, h6, h7⟩ := hK.tch_v (by omega) h1
    have h9 : m % 2 = 1 := by omega
    by_contra h8
    have h8 : n % 2 = 1 := by omega
    simp [h8] at h5
    simp [h9] at h7
    simp [h7] at h5

theorem Ctx.special' (C : Q.Ctx Z t) (ht : 1 ≤ t) {h : E} (ha : 𝓗.Av Z h)
    (hJ : ∀ s, ¬Q.J (𝓗.pt s h)) :
    ∃ k s o, Q.Tch (𝓗.pt s h) (some k) o ∧ Q.Tch (𝓗.lab h) (some k) (!o) := by
  obtain ⟨k, K, β, hK, h1, n, hn, h2, h3⟩ := C.special ht ha hJ
  refine ⟨k, K.s, β, ?_, ?_⟩
  · rw [h1]
    simpa using hK.tch0 (n := 0) (by omega)
  · rw [h3]
    simpa [h2] using hK.tchl hn

theorem Ctx.lem32 (C : Q.Ctx Z t) (ht : 1 ≤ t) {k K β} (hK : Q.Vw k K β) {f g : E} {n : ℕ}
    (hn : n < 2 * K.j) (hZ : 𝓗.lab (K.e n) ∉ Z) (hf : 𝓗.Av Z f) (hg : 𝓗.Av Z g)
    (h1 : 𝓗.pt (K.c n) f = K.v n) (h2 : 𝓗.pt (!K.c n) g = K.v (n + 1))
    (hl : 𝓗.lab f = 𝓗.lab g) (hw : ¬Q.J (𝓗.pt (!K.c n) f)) (hw' : ¬Q.J (𝓗.pt (K.c n) g))
    (hll : 𝓗.lab f ≠ 𝓗.lab (K.e n)) (hu : 𝓗.pt (!K.c n) f ≠ K.v (n + 1))
    (hu' : 𝓗.pt (K.c n) g ≠ K.v n) :
    ∃ h, 𝓗.Av Z h ∧ 𝓗.lab h = 𝓗.lab (K.e n) ∧ 𝓗.pt (K.c n) h = 𝓗.pt (K.c n) g ∧
      𝓗.pt (!K.c n) h = 𝓗.pt (!K.c n) f ∧
      (𝓗.pt K.s h = K.v 0 ∧ n % 2 = 1 ∨ 𝓗.pt K.s h = K.v (2 * K.j) ∧ n % 2 = 0) := by
  obtain ⟨h, a1, a2, a3⟩ := 𝓗.X' (K.c n) ((K.pt0 hn).trans h1.symm) ((K.pt1 hn).trans h2.symm) hl
    hll (by rw [K.pt1 hn]; exact hu) (by rw [K.pt0 hn]; exact hu')
  have hJ : ∀ s, ¬Q.J (𝓗.pt s h) := by
    intro s
    by_cases hs : s = K.c n
    · subst hs; rw [a2]; exact hw'
    · obtain rfl := bool_ne hs; rw [a3]; exact hw
  have hAv : 𝓗.Av Z h := by
    intro x hx
    rcases (𝓗.in_iff (K.c n) _ _).1 hx with rfl | rfl | rfl
    · rw [a1]; exact hZ
    · rw [a2]; exact hg _ (𝓗.in_pt _ _)
    · rw [a3]; exact hf _ (𝓗.in_pt _ _)
  obtain ⟨k', s, o, b1, b2⟩ := C.special' ht hAv hJ
  have : (some k' : Option Q.ι) = some k := by
    rw [a1] at b2; exact (hK.comp_l hn b2).1
  obtain rfl : k' = k := by simpa using this
  obtain ⟨-, b3⟩ := special_view hK (hJ s) b1 b2
  refine ⟨h, hAv, a1, a2, a3, ?_⟩
  rcases b3 with ⟨b3, m, hm, b4, b5⟩ | ⟨b3, m, hm, b4, b5⟩
  · obtain rfl := K.li _ _ hn hm (a1.symm.trans b5)
    exact .inl ⟨b3, b4⟩
  · obtain rfl := K.li _ _ hn hm (a1.symm.trans b5)
    exact .inr ⟨b3, b4⟩

end Sys

end Erdos167.WeightedFourColorableStability

end

section

open scoped Classical

set_option linter.unusedSectionVars false

namespace Erdos167.WeightedFourColorableStability

variable {E V : Type*} [Fintype E] {𝓗 : Hyp E V}

namespace Sys

variable {Q : Sys 𝓗} {Z : Finset V} {t L : ℕ}

structure Opt (Q : Sys 𝓗) (Z : Finset V) (K : Path 𝓗) (m : ℕ) (f : E) : Prop where
  v : 𝓗.pt (K.c m) f = K.v m
  w : Q.Fr (𝓗.pt (!K.c m) f)
  av : 𝓗.Av Z f

def NC (K : Path 𝓗) (m : ℕ) (f : E) : Prop :=
  ∀ r < 2 * K.j, r % 2 = m % 2 → 𝓗.lab f ≠ 𝓗.lab (K.e r)

theorem Opt.hit {k K β} (hK : Q.Vw k K β) {m f} (hm : m ≤ 2 * K.j) (hf : Q.Opt Z K m f)
    {X : List E} {c o} (hc : c ≠ some k) (h : Q.Hit {h | h ∈ f :: X} c o) :
    Q.Tch (𝓗.lab f) c o ∨ Q.Hit {h | h ∈ X} c o := by
  rcases h.cons (K.c m) with h | h | h | h
  · exact .inl h
  · rw [hf.v] at h; exact (hc (hK.comp_v hm h)).elim
  · exact (hf.w _ _ h).elim
  · exact .inr h

theorem Opt.meet {k K β} (hK : Q.Vw k K β) {m f} (hm : m ≤ 2 * K.j) (hf : Q.Opt Z K m f)
    {n} (hn : n < 2 * K.j) (h : 𝓗.Meet f (K.e n)) :
    n = m ∨ n + 1 = m ∨ 𝓗.lab f = 𝓗.lab (K.e n) :=
  K.meetA hm hn hf.v (hK.fr_ne hf.w) h

theorem Opt.lab_ne (C : Q.Ctx Z t) {k K β} (hK : Q.Vw k K β) {m f} (hm : m + 1 < 2 * K.j)
    (hf : Q.Opt Z K m f) : 𝓗.lab f ≠ 𝓗.lab (K.e m) := fun h =>
  C.swap _ _ _ f (K.c m) (hK.on (n := m) (by omega)) hf.av h
    (hf.v.trans (K.pt0 (by omega)).symm)
    (by rw [K.pt1 (by omega)]; exact (hK.J_iff (by omega)).2 (by omega)) hf.w

theorem Opt.lab_ne' (C : Q.Ctx Z t) {k K β} (hK : Q.Vw k K β) {n f} (h1 : 1 ≤ n)
    (hn : n < 2 * K.j) (hf : Q.Opt Z K (n + 1) f) : 𝓗.lab f ≠ 𝓗.lab (K.e n) := by
  have hv := hf.v
  have hw := hf.w
  rw [K.c_succ] at hv hw
  exact fun h => C.swap _ _ _ f (!K.c n) (hK.on hn) hf.av h (hv.trans (K.pt1 hn).symm)
    (by rw [Bool.not_not, K.pt0 hn]; exact (hK.J_iff (by omega)).2 (by omega)) hw

theorem Tch_lab_K {k K β} (hK : Q.Vw k K β) {f r c o} (hr : r < 2 * K.j)
    (h : 𝓗.lab f = 𝓗.lab (K.e r)) (H : Q.Tch (𝓗.lab f) c o) : c = some k := by
  rw [h] at H; exact (hK.comp_l hr H).1

theorem Ctx.l51 (C : Q.Ctx Z t) (hL : 3 + 4 * L ≤ t) {k K β} (hK : Q.Vw k K β)
    (hc : Clean 𝓗 Z L K) {m f} (hm : m ≤ 2 * K.j) (hev : m % 2 = 0) (ha : 𝓗.Av Z f)
    (hv : 𝓗.pt (K.c m) f = K.v m) (hw : ∀ i ≤ 2 * K.j, 𝓗.pt (!K.c m) f ≠ K.v i)
    (hU : ∀ c, c ≠ some k → Q.Hit {h | h ∈ [f]} c true → Q.Hit {h | h ∈ [f]} c false → False) :
    ∃ r < 2 * K.j, 𝓗.lab f = 𝓗.lab (K.e r) ∧ (r % 2 = 0 ∧ r < m ∨ r % 2 = 1 ∧ m < r) := by
  by_contra! hcon
  obtain ⟨c, h1, h2, h3⟩ := C.path1 hL hK hc [f] (fun n => n % 2 = 0 ∧ n < m ∨ n % 2 = 1 ∧ m < n)
    K.j (fun i => if 2 * i < m then 2 * i else 2 * i + 1) (by simp) (by simpa using ha) (by simp)
    (by intro n; omega) (by
      intro h hh n hn hp hme
      obtain rfl : h = f := by simpa using hh
      rcases K.meetA hm hn hv hw hme with h | h | h
      · omega
      · omega
      · have := hcon n hn h; omega)
    (by intro i hi; split_ifs <;> omega)
    (by intro i hi i' hi' h; split_ifs at h <;> omega) (by simp)
  exact hU c h1 h2 h3

theorem Ctx.l51o (C : Q.Ctx Z t) (hL : 3 + 4 * L ≤ t) {k K β} (hK : Q.Vw k K β)
    (hc : Clean 𝓗 Z L K) {m f} (hm : m ≤ 2 * K.j) (hev : m % 2 = 0) (hf : Q.Opt Z K m f) :
    ∃ r < 2 * K.j, 𝓗.lab f = 𝓗.lab (K.e r) ∧ (r % 2 = 0 ∧ r < m ∨ r % 2 = 1 ∧ m < r) := by
  refine C.l51 hL hK hc hm hev hf.av hf.v (hK.fr_ne hf.w) fun c h1 h2 h3 => ?_
  rcases hf.hit hK hm h1 h2 with h2 | h2
  · rcases hf.hit hK hm h1 h3 with h3 | h3
    · exact absurd (Tch_uniq (not_J_lab _) h2 h3).2 (by simp)
    · exact Hit.nil h3
  · exact Hit.nil h2

theorem Ctx.l52 (C : Q.Ctx Z t) (hL : 3 + 4 * L ≤ t) {k K β} (hK : Q.Vw k K β)
    (hc : Clean 𝓗 Z L K) {m f f'} (hm : m + 1 < 2 * K.j) (ha : 𝓗.Av Z f) (ha' : 𝓗.Av Z f')
    (hv : 𝓗.pt (K.c m) f = K.v m) (hw : ∀ i ≤ 2 * K.j, 𝓗.pt (!K.c m) f ≠ K.v i)
    (hv' : 𝓗.pt (K.c (m + 1)) f' = K.v (m + 1))
    (hw' : ∀ i ≤ 2 * K.j, 𝓗.pt (!K.c (m + 1)) f' = K.v i → i = 2 * K.j ∧ m % 2 = 0)
    (hll : 𝓗.lab f ≠ 𝓗.lab f')
    (hU : ∀ c, c ≠ some k → Q.Hit {h | h ∈ [f, f']} c true → Q.Hit {h | h ∈ [f, f']} c false →
      False)
    (hs : NC K m f) : ∃ r < 2 * K.j, r % 2 = m % 2 ∧ 𝓗.lab f' = 𝓗.lab (K.e r) := by
  by_contra! hcon
  have hc1 : K.c (m + 1) = !K.c m := K.c_succ m
  obtain ⟨c, h1, h2, h3⟩ := C.path1 hL hK hc [f, f'] (fun n => n % 2 = m % 2 ∧ n ≠ m)
    (K.j - 1) (fun i => if 2 * i + m % 2 < m then 2 * i + m % 2 else 2 * i + 2 + m % 2) (by simp)
    (by simpa using ⟨ha, ha'⟩) (by
      simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
        false_imp_iff, implies_true, List.Pairwise.nil, and_true]
      refine not_meet (K.c m) hll ?_ ?_
      · intro h
        have h4 := hw' m (by omega) (by rw [hc1, Bool.not_not, ← h, hv])
        omega
      · intro h
        rw [hc1] at hv'
        exact hw (m + 1) (by omega) (h.trans hv'))
    (by intro n; omega) (by
      intro h hh n hn hp hme
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · rcases K.meetA (by omega) hn hv hw hme with h | h | h
        · omega
        · omega
        · exact hs n hn hp.1 h
      · by_cases hm2 : m % 2 = 0
        · rcases K.meetB (m' := 2 * K.j) (by omega) le_rfl hn hv' (fun i hi h => (hw' i hi h).1) hme
            with h | h | h | h | h
          · omega
          · omega
          · omega
          · omega
          · exact hcon n hn hp.1 h
        · rcases K.meetA (by omega) hn hv' (fun i hi h => hm2 (hw' i hi h).2) hme with h | h | h
          · omega
          · omega
          · exact hcon n hn hp.1 h)
    (by intro i hi; split_ifs <;> omega)
    (by intro i hi i' hi' h; split_ifs at h <;> omega) (by simp; omega)
  exact hU c h1 h2 h3

theorem NC_of {K : Path 𝓗} {m r : ℕ} {f : E} (hr : r < 2 * K.j) (h : 𝓗.lab f = 𝓗.lab (K.e r))
    (hp : r % 2 ≠ m % 2) : NC K m f := by
  intro r' hr' h1 h2
  have := K.li _ _ hr hr' (h.symm.trans h2)
  omega

theorem Ctx.optne (C : Q.Ctx Z t) (hL : 3 + 4 * L ≤ t) {k K β} (hK : Q.Vw k K β)
    (hc : Clean 𝓗 Z L K) {m f f'} (hm : m + 1 ≤ 2 * K.j) (hf : Q.Opt Z K m f)
    (hf' : Q.Opt Z K (m + 1) f') : 𝓗.lab f ≠ 𝓗.lab f' := by
  intro h
  have hc1 : K.c (m + 1) = !K.c m := K.c_succ m
  have hv' := hf'.v
  have hw' := hf'.w
  rw [hc1] at hv' hw'
  rw [Bool.not_not] at hw'
  have hll : 𝓗.lab f ≠ 𝓗.lab (K.e m) := by
    rcases Nat.lt_or_ge (m + 1) (2 * K.j) with h1 | h1
    · exact hf.lab_ne C hK h1
    · rw [h]; exact hf'.lab_ne' C hK (by omega) (by omega)
  obtain ⟨h, -, a1, a2, a3, a4⟩ := C.lem32 (by omega) hK (n := m) (by omega)
    (hc.2 m (by omega) _ (𝓗.in_lab _)) hf.av hf'.av hf.v hv' h hf.w.not_J hw'.not_J hll
    (hK.fr_ne hf.w _ hm) (hK.fr_ne hw' _ (by omega))
  have : Q.Fr (𝓗.pt K.s h) := by
    by_cases hs : K.s = K.c m
    · rw [hs, a2]; exact hw'
    · rw [bool_ne hs, a3]; exact hf.w
  rcases a4 with ⟨a4, -⟩ | ⟨a4, -⟩
  · exact hK.fr_ne this 0 (by omega) a4
  · exact hK.fr_ne this _ le_rfl a4

theorem Ctx.l52o (C : Q.Ctx Z t) (hL : 3 + 4 * L ≤ t) {k K β} (hK : Q.Vw k K β)
    (hc : Clean 𝓗 Z L K) {m f f'} (hm : m + 1 < 2 * K.j) (hf : Q.Opt Z K m f)
    (hf' : Q.Opt Z K (m + 1) f') (hs : NC K m f) :
    ∃ r < 2 * K.j, r % 2 = m % 2 ∧ 𝓗.lab f' = 𝓗.lab (K.e r) := by
  refine C.l52 hL hK hc hm hf.av hf'.av hf.v (hK.fr_ne hf.w) hf'.v
    (fun i hi h => (hK.fr_ne hf'.w i hi h).elim) (C.optne hL hK hc (by omega) hf hf') ?_ hs
  intro c hck h1 h2
  have h1 : Q.Tch (𝓗.lab f) c true ∨ Q.Tch (𝓗.lab f') c true := by
    rcases hf.hit hK (by omega) hck h1 with h | h
    · exact .inl h
    · rcases hf'.hit hK (by omega) hck h with h | h
      exacts [.inr h, (Hit.nil h).elim]
  have h2 : Q.Tch (𝓗.lab f) c false ∨ Q.Tch (𝓗.lab f') c false := by
    rcases hf.hit hK (by omega) hck h2 with h | h
    · exact .inl h
    · rcases hf'.hit hK (by omega) hck h with h | h
      exacts [.inr h, (Hit.nil h).elim]
  by_cases hev : m % 2 = 0
  · obtain ⟨r, hr, h3, -⟩ := C.l51o hL hK hc (by omega) hev hf
    have h4 : ∀ o, ¬Q.Tch (𝓗.lab f) c o := fun o h => hck (Tch_lab_K hK hr h3 h)
    exact absurd (Tch_uniq (not_J_lab _) (h1.resolve_left (h4 _)) (h2.resolve_left (h4 _))).2
      (by simp)
  · obtain ⟨r, hr, h3, -⟩ := C.l51o hL hK hc (m := m + 1) (by omega) (by omega) hf'
    have h4 : ∀ o, ¬Q.Tch (𝓗.lab f') c o := fun o h => hck (Tch_lab_K hK hr h3 h)
    exact absurd (Tch_uniq (not_J_lab _) (h1.resolve_right (h4 _)) (h2.resolve_right (h4 _))).2
      (by simp)

theorem Ctx.chain (C : Q.Ctx Z t) (hL : 3 + 4 * L ≤ t) {k K β} (hK : Q.Vw k K β)
    (hc : Clean 𝓗 Z L K) {f : ℕ → E} {a b : ℕ} (hb : b < 2 * K.j)
    (hf : ∀ m, a ≤ m → m ≤ b → Q.Opt Z K m (f m)) (ha : NC K a (f a)) :
    ∀ m, a < m → m ≤ b → ∃ r < 2 * K.j, r % 2 ≠ m % 2 ∧ 𝓗.lab (f m) = 𝓗.lab (K.e r) := by
  have key : ∀ d, a + d ≤ b → NC K (a + d) (f (a + d)) ∧ (0 < d →
      ∃ r < 2 * K.j, r % 2 ≠ (a + d) % 2 ∧ 𝓗.lab (f (a + d)) = 𝓗.lab (K.e r)) := by
    intro d
    induction d with
    | zero => exact fun _ => ⟨ha, by simp⟩
    | succ d ih =>
      intro hd
      obtain ⟨r, hr, h1, h2⟩ := C.l52o hL hK hc (m := a + d) (by omega) (hf _ (by omega) (by omega))
        (hf (a + d + 1) (by omega) (by omega)) (ih (by omega)).1
      exact ⟨NC_of hr h2 (by omega), fun _ => ⟨r, hr, by omega, h2⟩⟩
  intro m h1 h2
  have := (key (m - a) (by omega)).2 (by omega)
  rwa [show a + (m - a) = m by omega] at this

theorem Ctx.lemA (C : Q.Ctx Z t) (hL : 3 + 4 * L ≤ t) {k K β} (hK : Q.Vw k K β)
    (hc : Clean 𝓗 Z L K) {M : Set E}
    (hM : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → ∀ s, 𝓗.pt s a ≠ 𝓗.pt s b) {g : E} (hgM : g ∈ M)
    (hga : 𝓗.Av Z g) (hgv : 𝓗.pt K.s g = K.v 0) (hgJ : ¬Q.J (𝓗.pt (!K.s) g)) {i : ℕ}
    (hi : i < 2 * K.j) (hio : i % 2 = 1) (hgl : 𝓗.lab g = 𝓗.lab (K.e i)) {f : ℕ → E}
    (hf : ∀ m, 1 ≤ m → m ≤ i → f m ∈ M ∧ Q.Opt Z K m (f m)) :
    i = 1 ∧ ∃ k' o, k' ≠ k ∧ Q.Tch (𝓗.pt (!K.s) g) (some k') o ∧
      Q.Tch (𝓗.lab (f 1)) (some k') (!o) := by
  have hgw := hK.nj_ne hgJ
  have hc0 := K.c_zero
  have hgv0 : 𝓗.pt (K.c 0) g = K.v 0 := by rw [hc0]; exact hgv
  have hgw0 : ∀ i ≤ 2 * K.j, 𝓗.pt (!K.c 0) g ≠ K.v i := by rw [hc0]; exact hgw
  obtain ⟨h1M, h1o⟩ := hf 1 le_rfl (by omega)
  have hc1 : K.c 1 = !K.s := by rw [← hc0]; exact K.c_succ 0
  have h1v := h1o.v
  have h1w := h1o.w
  rw [hc1] at h1v h1w
  rw [Bool.not_not] at h1w
  have hll : 𝓗.lab g ≠ 𝓗.lab (f 1) := by
    intro h
    obtain ⟨h, -, a1, a2, a3, a4⟩ := C.lem32 (by omega) hK (n := 0) (by omega)
      (hc.2 0 (by omega) _ (𝓗.in_lab _)) hga h1o.av hgv0 (by rw [hc0]; exact h1v) h
      (by rw [hc0]; exact hgJ) (by rw [hc0]; exact h1w.not_J)
      (fun h5 => by have := K.li _ _ hi (by omega) (hgl.symm.trans h5); omega)
      (hgw0 _ (by omega)) (by rw [hc0]; exact hK.fr_ne h1w _ (by omega))
    rw [hc0] at a2
    have hfr : Q.Fr (𝓗.pt K.s h) := by rw [a2]; exact h1w
    rcases a4 with ⟨a4, -⟩ | ⟨a4, -⟩
    · exact hK.fr_ne hfr 0 (by omega) a4
    · exact hK.fr_ne hfr _ le_rfl a4
  have hgh : ∀ {X : List E} {c o}, c ≠ some k → Q.Hit {h | h ∈ g :: X} c o →
      Q.Tch (𝓗.pt (!K.s) g) c o ∨ Q.Hit {h | h ∈ X} c o := by
    intro X c o hck h
    rcases h.cons K.s with h | h | h | h
    · exact (hck (Tch_lab_K hK hi hgl h)).elim
    · rw [hgv] at h; exact (hck (hK.comp_v (by omega) h)).elim
    · exact .inl h
    · exact .inr h
  have hgm : ∀ m, 1 ≤ m → m ≤ i → 𝓗.lab g ≠ 𝓗.lab (f m) → ¬𝓗.Meet g (f m) := by
    intro m h1 h2 h3
    have h4 := hM g hgM (f m) (hf m h1 h2).1 (fun h => h3 (by rw [← h]))
    exact not_meet true h3 (h4 _) (h4 _)
  have hnc : NC K 1 (f 1) := by
    intro r hr hr1 hrl
    obtain ⟨c, h1, h2, h3⟩ := C.path1 hL hK hc [g, f 1] (fun n => n % 2 = 0 ∧ 2 ≤ n)
      (K.j - 1) (fun i => 2 * i + 2) (by simp) (by simpa using ⟨hga, h1o.av⟩)
      (by simpa using hgm 1 le_rfl (by omega) hll) (by intro n; omega) (by
        intro h hh n hn hp hme
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl
        · rcases K.meetA (by omega) hn hgv0 hgw0 hme with h | h | h
          · omega
          · omega
          · have := K.li _ _ hi hn (hgl.symm.trans h); omega
        · rcases h1o.meet hK (by omega) hn hme with h | h | h
          · omega
          · omega
          · have := K.li _ _ hr hn (hrl.symm.trans h); omega)
      (by intro i hi; omega) (by intro i hi i' hi' h; omega) (by simp; omega)
    have key : ∀ o, Q.Hit {h | h ∈ [g, f 1]} c o → Q.Tch (𝓗.pt (!K.s) g) c o := by
      intro o h
      rcases hgh h1 h with h | h
      · exact h
      · rcases h1o.hit hK (by omega) h1 h with h | h
        exacts [(h1 (Tch_lab_K hK hr hrl h)).elim, (Hit.nil h).elim]
    exact absurd (Tch_uniq hgJ (key _ h2) (key _ h3)).2 (by simp)
  have hi1 : i = 1 := by
    by_contra hi1
    obtain ⟨r, hr, hr1, hrl⟩ := C.chain hL hK hc hi (fun m h1 h2 => (hf m h1 h2).2) hnc i
      (by omega) le_rfl
    have hio' := (hf i (by omega) le_rfl).2
    have hlgi : 𝓗.lab g ≠ 𝓗.lab (f i) := by
      intro h
      have := K.li _ _ hi hr (hgl.symm.trans (h.trans hrl)); omega
    obtain ⟨c, h1, h2, h3⟩ := C.path1 hL hK hc [g, f i] (fun n => n % 2 = 1 ∧ n ≠ i)
      (K.j - 1) (fun t => if 2 * t + 1 < i then 2 * t + 1 else 2 * t + 3) (by simp)
      (by simpa using ⟨hga, hio'.av⟩)
      (by simpa using hgm i (by omega) le_rfl hlgi) (by intro n; omega) (by
        intro h hh n hn hp hme
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl
        · rcases K.meetA (by omega) hn hgv0 hgw0 hme with h | h | h
          · omega
          · omega
          · have := K.li _ _ hi hn (hgl.symm.trans h); omega
        · rcases hio'.meet hK (by omega) hn hme with h | h | h
          · omega
          · omega
          · have := K.li _ _ hr hn (hrl.symm.trans h); omega)
      (by intro i hi; split_ifs <;> omega) (by intro i hi i' hi' h; split_ifs at h <;> omega)
      (by simp; omega)
    have key : ∀ o, Q.Hit {h | h ∈ [g, f i]} c o → Q.Tch (𝓗.pt (!K.s) g) c o := by
      intro o h
      rcases hgh h1 h with h | h
      · exact h
      · rcases hio'.hit hK (by omega) h1 h with h | h
        exacts [(h1 (Tch_lab_K hK hr hrl h)).elim, (Hit.nil h).elim]
    exact absurd (Tch_uniq hgJ (key _ h2) (key _ h3)).2 (by simp)
  subst hi1
  refine ⟨rfl, ?_⟩
  obtain ⟨c, h1, h2, h3⟩ := C.path1 hL hK hc [g, f 1] (fun n => n % 2 = 1 ∧ 3 ≤ n)
    (K.j - 1) (fun i => 2 * i + 3) (by simp) (by simpa using ⟨hga, h1o.av⟩)
    (by simpa using hgm 1 le_rfl (by omega) hll) (by intro n; omega) (by
      intro h hh n hn hp hme
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · rcases K.meetA (by omega) hn hgv0 hgw0 hme with h | h | h
        · omega
        · omega
        · have := K.li _ _ hi hn (hgl.symm.trans h); omega
      · rcases h1o.meet hK (by omega) hn hme with h | h | h
        · omega
        · omega
        · exact hnc n hn (by omega) h)
    (by intro i hi; omega) (by intro i hi i' hi' h; omega) (by simp; omega)
  have key : ∀ o, Q.Hit {h | h ∈ [g, f 1]} c o →
      Q.Tch (𝓗.pt (!K.s) g) c o ∨ Q.Tch (𝓗.lab (f 1)) c o := by
    intro o h
    rcases hgh h1 h with h | h
    · exact .inl h
    · rcases h1o.hit hK (by omega) h1 h with h | h
      exacts [.inr h, (Hit.nil h).elim]
  have main : ∀ o, Q.Tch (𝓗.pt (!K.s) g) c o → Q.Tch (𝓗.lab (f 1)) c (!o) →
      ∃ k' o, k' ≠ k ∧ Q.Tch (𝓗.pt (!K.s) g) (some k') o ∧ Q.Tch (𝓗.lab (f 1)) (some k') (!o) := by
    intro o a b
    obtain ⟨k', -, rfl, -⟩ := end_view hgJ a
    exact ⟨k', o, by simpa using h1, a, b⟩
  rcases key _ h2 with a | a <;> rcases key _ h3 with b | b
  · exact absurd (Tch_uniq hgJ a b).2 (by simp)
  · exact main _ a b
  · exact main _ b a
  · exact absurd (Tch_uniq (not_J_lab _) a b).2 (by simp)

theorem Ctx.splitEnd (C : Q.Ctx Z t) {k K β} (hK : Q.Vw k K β) {h : E} {i : ℕ} (ha : 𝓗.Av Z h)
    (hv : 𝓗.pt K.s h = K.v (2 * K.j)) (hw : Q.Fr (𝓗.pt (!K.s) h)) (hi : i < 2 * K.j)
    (hl : 𝓗.lab h = 𝓗.lab (K.e i)) (hp : i % 2 = 0) : i = 0 := by
  have := C.split k K.rev _ hK.rev h (2 * K.j - 1 - i) ha (by simpa [Path.rev] using hv)
    (by simpa [Path.rev] using hw)
    (by simp only [Path.rev]; rw [hl]; congr 2; omega) (by omega) (by simp only [Path.rev]; omega)
  simp only [Path.rev] at this
  omega

theorem Ctx.lemA' (C : Q.Ctx Z t) (hL : 3 + 4 * L ≤ t) {k K β} (hK : Q.Vw k K β)
    (hc : Clean 𝓗 Z L K) {g g' : E} (hga : 𝓗.Av Z g) (hga' : 𝓗.Av Z g')
    (hgv : 𝓗.pt K.s g = K.v 0) (hgJ : ¬Q.J (𝓗.pt (!K.s) g))
    (hgv' : 𝓗.pt K.s g' = K.v (2 * K.j)) (hgJ' : ¬Q.J (𝓗.pt (!K.s) g'))
    (hgg : 𝓗.pt (!K.s) g ≠ 𝓗.pt (!K.s) g') {i i' : ℕ}
    (hi : i < 2 * K.j) (hio : i % 2 = 1) (hgl : 𝓗.lab g = 𝓗.lab (K.e i))
    (hi' : i' < 2 * K.j) (hio' : i' % 2 = 0) (hgl' : 𝓗.lab g' = 𝓗.lab (K.e i')) :
    ¬Q.Fr (𝓗.pt (!K.s) g) ∧ ¬Q.Fr (𝓗.pt (!K.s) g') := by
  rcases Nat.lt_or_ge i i' with h | h
  · constructor
    · intro hw
      have := C.split k K β hK g i hga hgv hw hgl hio hi
      omega
    · intro hw
      have := C.splitEnd hK hga' hgv' hw hi' hgl' hio'
      omega
  · have hc0 := K.c_zero
    have hc2 := K.c_end
    obtain ⟨c, h1, h2, h3⟩ := C.path1 hL hK hc [g, g']
      (fun n => n % 2 = 1 ∧ n < i ∨ n % 2 = 0 ∧ i < n)
      (K.j - 1) (fun t => if 2 * t + 1 < i then 2 * t + 1 else 2 * t + 2) (by simp)
      (by simpa using ⟨hga, hga'⟩) (by
        simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
          false_imp_iff, implies_true, List.Pairwise.nil, and_true]
        refine not_meet K.s ?_ ?_ hgg
        · intro h; have := K.li _ _ hi hi' (hgl.symm.trans (h.trans hgl')); omega
        · intro h
          have h1 := K.hj
          have := K.vi _ _ (by omega) le_rfl (hgv.symm.trans (h.trans hgv')); omega)
      (by intro n; omega) (by
        intro h hh n hn hp hme
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl
        · rcases K.meetA (m := 0) (by omega) hn (by rw [hc0]; exact hgv)
            (by rw [hc0]; exact hK.nj_ne hgJ) hme with h | h | h
          · omega
          · omega
          · have := K.li _ _ hi hn (hgl.symm.trans h); omega
        · rcases K.meetA (m := 2 * K.j) le_rfl hn (by rw [hc2]; exact hgv')
            (by rw [hc2]; exact hK.nj_ne hgJ') hme with h | h | h
          · omega
          · omega
          · have := K.li _ _ hi' hn (hgl'.symm.trans h); omega)
      (by intro i hi; split_ifs <;> omega) (by intro i hi i' hi' h; split_ifs at h <;> omega)
      (by simp; omega)
    have key : ∀ o, Q.Hit {h | h ∈ [g, g']} c o →
        Q.Tch (𝓗.pt (!K.s) g) c o ∨ Q.Tch (𝓗.pt (!K.s) g') c o := by
      intro o h
      rcases h.cons K.s with h | h | h | h
      · exact (h1 (Tch_lab_K hK hi hgl h)).elim
      · rw [hgv] at h; exact (h1 (hK.comp_v (by omega) h)).elim
      · exact .inl h
      · rcases h.cons K.s with h | h | h | h
        · exact (h1 (Tch_lab_K hK hi' hgl' h)).elim
        · rw [hgv'] at h; exact (h1 (hK.comp_v (by omega) h)).elim
        · exact .inr h
        · exact (Hit.nil h).elim
    rcases key _ h2 with a | a <;> rcases key _ h3 with b | b
    · exact absurd (Tch_uniq hgJ a b).2 (by simp)
    · exact ⟨fun h => h _ _ a, fun h => h _ _ b⟩
    · exact ⟨fun h => h _ _ b, fun h => h _ _ a⟩
    · exact absurd (Tch_uniq hgJ' a b).2 (by simp)

end Sys

end Erdos167.WeightedFourColorableStability

end

section

open scoped Classical

set_option linter.unusedSectionVars false

namespace Erdos167.WeightedFourColorableStability

variable {E V : Type*} [Fintype E] {𝓗 : Hyp E V}

namespace Sys

variable {Q : Sys 𝓗} {Z : Finset V} {t L : ℕ}

theorem cls_ne {K K' : Path 𝓗} {g : E} (hgb : 𝓗.pt (!K.s) g = K'.v 0) : K'.s = !K.s := by
  apply bool_ne
  intro h
  have := K'.v_cls (m := 0) (by omega) g
  rw [K'.c_zero, h] at this
  exact this hgb

theorem Ctx.lemA2a (C : Q.Ctx Z t) (hL : 3 + 4 * L ≤ t) {k k' K K' β β'} (hK : Q.Vw k K β)
    (hK' : Q.Vw k' K' β') (hne : k ≠ k') (hc : Clean 𝓗 Z L K) {g f₁ g' : E} {i : ℕ}
    (hga : 𝓗.Av Z g) (hgv : 𝓗.pt K.s g = K.v 0) (hgb : 𝓗.pt (!K.s) g = K'.v 0)
    (hgl : 𝓗.lab g = 𝓗.lab (K.e 1)) (h1o : Q.Opt Z K 1 f₁)
    (hi : i < 2 * K'.j) (hio : i % 2 = 1) (hl1 : 𝓗.lab f₁ = 𝓗.lab (K'.e i))
    (hga' : 𝓗.Av Z g') (hgv' : 𝓗.pt K'.s g' = K'.v (2 * K'.j)) (hgw' : Q.Fr (𝓗.pt (!K'.s) g'))
    (hgl' : 𝓗.lab g' = 𝓗.lab (K'.e 0)) (hM : 𝓗.pt K.s f₁ ≠ 𝓗.pt K.s g') : False := by
  have hs := cls_ne hgb
  have hj := K.hj
  have hj' := K'.hj
  have hc0 := K.c_zero
  have hc0' := K'.c_zero
  have hc1 : K.c 1 = !K.s := by rw [← hc0]; exact K.c_succ 0
  have h1v := h1o.v
  have h1w := h1o.w
  rw [hc1] at h1v h1w
  rw [Bool.not_not] at h1w
  have hgv2 := hgv'
  have hgw2 := hgw'
  rw [hs] at hgv2 hgw2
  rw [Bool.not_not] at hgw2
  obtain ⟨c, h1, h1', h2, h3⟩ := C.path2 hL hK hK' hne hc [g, f₁, g']
    (fun n => n % 2 = 0 ∧ 2 ≤ n) (fun n => n % 2 = 0 ∧ 2 ≤ n) (K.j - 1) (K'.j - 1)
    (fun i => 2 * i + 2) (fun i => 2 * i + 2) (.inr fun n hn => hn.1) (by simp)
    (by simpa using ⟨hga, h1o.av, hga'⟩) (by
      simp only [List.pairwise_cons, List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq,
        List.not_mem_nil, false_imp_iff, implies_true, List.Pairwise.nil, and_true, or_false]
      refine ⟨⟨not_meet K.s ?_ ?_ ?_, not_meet K.s ?_ ?_ ?_⟩, not_meet K.s ?_ ?_ ?_⟩
      · rw [hgl, hl1]; exact hK.lab_ne hK' hne (by omega) _ hi
      · rw [hgv]; exact (hK.fr_ne h1w 0 (by omega)).symm
      · rw [hgb, h1v]; exact (hK.other_ne hK' hne (by omega) 0 (by omega)).symm
      · rw [hgl, hgl']; exact hK.lab_ne hK' hne (by omega) _ (by omega)
      · rw [hgv]; exact (hK.fr_ne hgw2 0 (by omega)).symm
      · rw [hgb, hgv2]
        intro h; have := K'.vi _ _ (by omega) le_rfl h; omega
      · rw [hl1, hgl']
        intro h; have := K'.li _ _ hi (by omega) h; omega
      · exact hM
      · rw [h1v, hgv2]; exact hK.other_ne hK' hne (by omega) _ le_rfl)
    (by intro n; omega) (by intro n; omega) (by
      intro h hh n hn hp hme
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · rcases K.meetA (m := 0) (by omega) hn (by rw [hc0]; exact hgv) (by
          rw [hc0, hgb]; exact fun i hi => (hK.other_ne hK' hne hi 0 (by omega)).symm) hme
          with h | h | h
        · omega
        · omega
        · have := K.li _ _ (by omega) hn (hgl.symm.trans h); omega
      · rcases h1o.meet hK (by omega) hn hme with h | h | h
        · omega
        · omega
        · exact hK.lab_ne hK' hne hn _ hi (h.symm.trans hl1)
      · have := K.meet0 hn K.s (hK.fr_ne hgw2) (by
          rw [hgv2]; exact fun i hi => (hK.other_ne hK' hne hi _ le_rfl).symm) hme
        exact hK.lab_ne hK' hne hn 0 (by omega) (this.symm.trans hgl'))
    (by
      intro h hh n hn hp hme
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · rcases K'.meetA (m := 0) (by omega) hn (by rw [hc0', hs]; exact hgb) (by
          rw [hc0', hs, Bool.not_not, hgv]; exact hK.other_ne hK' hne (by omega)) hme
          with h | h | h
        · omega
        · omega
        · exact hK.lab_ne hK' hne (by omega) _ hn (hgl.symm.trans h)
      · have := K'.meet0 hn K.s (hK'.fr_ne h1w) (by
          rw [h1v]; exact hK.other_ne hK' hne (by omega)) hme
        have := K'.li _ _ hi hn (hl1.symm.trans this); omega
      · rcases K'.meetA (m := 2 * K'.j) le_rfl hn (by rw [K'.c_end]; exact hgv')
          (by rw [K'.c_end]; exact hK'.fr_ne hgw') hme with h | h | h
        · omega
        · omega
        · have := K'.li _ _ (by omega) hn (hgl'.symm.trans h); omega)
    (by intro i hi; omega) (by intro i hi i' hi' h; omega)
    (by intro i hi; omega) (by intro i hi i' hi' h; omega) (by simp; omega)
  rcases h2.cons K.s with h | h | h | h
  · exact h1 (Tch_lab_K hK (by omega) hgl h)
  · rw [hgv] at h; exact h1 (hK.comp_v (by omega) h)
  · rw [hgb] at h; exact h1' (hK'.comp_v (by omega) h)
  · rcases h1o.hit hK (by omega) h1 h with h | h
    · exact h1' (Tch_lab_K hK' hi hl1 h)
    · rcases h.cons K'.s with h | h | h | h
      · exact h1' (Tch_lab_K hK' (by omega) hgl' h)
      · rw [hgv'] at h; exact h1' (hK'.comp_v le_rfl h)
      · exact hgw' _ _ h
      · exact Hit.nil h

theorem Ctx.lemA2core (C : Q.Ctx Z t) (hL : 3 + 4 * L ≤ t) {k k' K K' β β'} (hK : Q.Vw k K β)
    (hK' : Q.Vw k' K' β') (hne : k ≠ k') (hc : Clean 𝓗 Z L K) (hc' : Clean 𝓗 Z L K')
    {g f₁ f₂ : E} {i m m₀ r₀ : ℕ}
    (hm₀ : m₀ ≤ 2 * K.j) (hme₀ : m₀ % 2 = 0) (hr₀ : r₀ < 2 * K.j)
    (hga : 𝓗.Av Z g) (hgv : 𝓗.pt K.s g = K.v m₀) (hgb : 𝓗.pt (!K.s) g = K'.v 0)
    (hgl : 𝓗.lab g = 𝓗.lab (K.e r₀)) (h1o : Q.Opt Z K 1 f₁)
    (hi : i < 2 * K'.j) (hl1 : 𝓗.lab f₁ = 𝓗.lab (K'.e i))
    (hm : m < 2 * K'.j) (hmo : m % 2 = 1) (h2o : Q.Opt Z K' m f₂)
    (p p' : ℕ → Prop) (φ φ' : ℕ → ℕ)
    (hlr : 𝓗.lab f₂ ≠ 𝓗.lab (K.e r₀)) (hli : 𝓗.lab f₂ ≠ 𝓗.lab (K'.e i))
    (hII : ∀ n, p n → ¬p (n + 1)) (hII' : ∀ n, p' n → ¬p' (n + 1))
    (hp : ∀ n < 2 * K.j, p n → 2 ≤ n ∧ n ≠ m₀ ∧ n + 1 ≠ m₀ ∧ n ≠ r₀ ∧ 𝓗.lab f₂ ≠ 𝓗.lab (K.e n))
    (hp' : ∀ n < 2 * K'.j, p' n → 1 ≤ n ∧ n ≠ i ∧ n ≠ m ∧ n + 1 ≠ m ∧
      𝓗.lab f₂ ≠ 𝓗.lab (K'.e n))
    (h1 : ∀ i < K.j - 1, φ i < 2 * K.j ∧ p (φ i))
    (h2 : ∀ i < K.j - 1, ∀ i' < K.j - 1, φ i = φ i' → i = i')
    (h1' : ∀ i < K'.j - 1, φ' i < 2 * K'.j ∧ p' (φ' i))
    (h2' : ∀ i < K'.j - 1, ∀ i' < K'.j - 1, φ' i = φ' i' → i = i') : False := by
  have hs := cls_ne hgb
  have hj := K.hj
  have hj' := K'.hj
  have hc0 := K.c_zero
  have hc0' := K'.c_zero
  have hcm : K.c m₀ = K.s := by rw [← hc0]; exact K.c_eq (by omega)
  have hc1 : K.c 1 = !K.s := by rw [← hc0]; exact K.c_succ 0
  have hcm' : K'.c m = K.s := by
    rw [K'.c_ne (n := 0) (by omega), hc0', hs, Bool.not_not]
  have h1v := h1o.v
  have h1w := h1o.w
  rw [hc1] at h1v h1w
  rw [Bool.not_not] at h1w
  have h2v := h2o.v
  have h2w := h2o.w
  rw [hcm'] at h2v h2w
  obtain ⟨c, h1, h1', h2, h3⟩ := C.path2 hL hK hK' hne hc [g, f₁, f₂] p p' (K.j - 1) (K'.j - 1)
    φ φ' (.inl hc') (by simp)
    (by simpa using ⟨hga, h1o.av, h2o.av⟩) (by
      simp only [List.pairwise_cons, List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq,
        List.not_mem_nil, false_imp_iff, implies_true, List.Pairwise.nil, and_true, or_false]
      refine ⟨⟨not_meet K.s ?_ ?_ ?_, not_meet K.s ?_ ?_ ?_⟩, not_meet K.s ?_ ?_ ?_⟩
      · rw [hgl, hl1]; exact hK.lab_ne hK' hne hr₀ _ hi
      · rw [hgv]; exact (hK.fr_ne h1w _ hm₀).symm
      · rw [hgb, h1v]; exact (hK.other_ne hK' hne (by omega) 0 (by omega)).symm
      · rw [hgl]; exact hlr.symm
      · rw [hgv, h2v]; exact hK.other_ne hK' hne hm₀ _ (by omega)
      · rw [hgb]; exact (hK'.fr_ne h2w _ (by omega)).symm
      · rw [hl1]; exact hli.symm
      · rw [h2v]; exact hK'.fr_ne h1w _ (by omega)
      · rw [h1v]; exact (hK.fr_ne h2w _ (by omega)).symm)
    hII hII' (by
      intro h hh n hn hpn hme
      obtain ⟨q1, q2, q3, q4, q5⟩ := hp n hn hpn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · rcases K.meetA (m := m₀) hm₀ hn (by rw [hcm]; exact hgv) (by
          rw [hcm, hgb]; exact fun i hi => (hK.other_ne hK' hne hi 0 (by omega)).symm) hme
          with h | h | h
        · exact q2 h
        · exact q3 h
        · exact q4 (K.li _ _ hr₀ hn (hgl.symm.trans h)).symm
      · rcases h1o.meet hK (by omega) hn hme with h | h | h
        · omega
        · omega
        · exact hK.lab_ne hK' hne hn _ hi (h.symm.trans hl1)
      · exact q5 (K.meet0 hn K.s (by
          rw [h2v]; exact fun i hi => (hK.other_ne hK' hne hi _ (by omega)).symm)
          (hK.fr_ne h2w) hme))
    (by
      intro h hh n hn hpn hme
      obtain ⟨q1, q2, q3, q4, q5⟩ := hp' n hn hpn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · rcases K'.meetA (m := 0) (by omega) hn (by rw [hc0', hs]; exact hgb) (by
          rw [hc0', hs, Bool.not_not, hgv]; exact hK.other_ne hK' hne (by omega)) hme
          with h | h | h
        · omega
        · omega
        · exact hK.lab_ne hK' hne hr₀ _ hn (hgl.symm.trans h)
      · have := K'.meet0 hn K.s (hK'.fr_ne h1w) (by
          rw [h1v]; exact hK.other_ne hK' hne (by omega)) hme
        exact q2 (K'.li _ _ hi hn (hl1.symm.trans this)).symm
      · rcases h2o.meet hK' (by omega) hn hme with h | h | h
        · exact q3 h
        · exact q4 h
        · exact q5 h)
    h1 h2 h1' h2' (by simp; omega)
  have key : ∀ o, Q.Hit {h | h ∈ [g, f₁, f₂]} c o → Q.Tch (𝓗.lab f₂) c o := by
    intro o h2
    rcases h2.cons K.s with h | h | h | h
    · exact (h1 (Tch_lab_K hK hr₀ hgl h)).elim
    · rw [hgv] at h; exact (h1 (hK.comp_v hm₀ h)).elim
    · rw [hgb] at h; exact (h1' (hK'.comp_v (by omega) h)).elim
    · rcases h1o.hit hK (by omega) h1 h with h | h
      · exact (h1' (Tch_lab_K hK' hi hl1 h)).elim
      · rcases h2o.hit hK' (by omega) h1' h with h | h
        · exact h
        · exact (Hit.nil h).elim
  exact absurd (Tch_uniq (not_J_lab _) (key _ h2) (key _ h3)).2 (by simp)

theorem Ctx.lemA2i (C : Q.Ctx Z t) (hL : 3 + 4 * L ≤ t) {k k' K K' β β'} (hK : Q.Vw k K β)
    (hK' : Q.Vw k' K' β') (hne : k ≠ k') (hc : Clean 𝓗 Z L K) (hc' : Clean 𝓗 Z L K')
    {g f₁ f₂ : E} {i : ℕ}
    (hga : 𝓗.Av Z g) (hgv : 𝓗.pt K.s g = K.v 0) (hgb : 𝓗.pt (!K.s) g = K'.v 0)
    (hgl : 𝓗.lab g = 𝓗.lab (K.e 1)) (h1o : Q.Opt Z K 1 f₁)
    (hi : i < 2 * K'.j) (hio : i % 2 = 1) (hl1 : 𝓗.lab f₁ = 𝓗.lab (K'.e i))
    (h2o : Q.Opt Z K' i f₂) (hnc : NC K' i f₂) : False := by
  have hj := K.hj
  have hj' := K'.hj
  have hp' : ∀ n < 2 * K'.j, (n % 2 = 1 ∧ n ≠ i) → 1 ≤ n ∧ n ≠ i ∧ n ≠ i ∧ n + 1 ≠ i ∧
      𝓗.lab f₂ ≠ 𝓗.lab (K'.e n) := fun n hn h =>
    ⟨by omega, h.2, h.2, by omega, hnc n hn (by omega)⟩
  have hφ1 : ∀ t < K'.j - 1, (if 2 * t + 1 < i then 2 * t + 1 else 2 * t + 3) < 2 * K'.j ∧
      ((if 2 * t + 1 < i then 2 * t + 1 else 2 * t + 3) % 2 = 1 ∧
      (if 2 * t + 1 < i then 2 * t + 1 else 2 * t + 3) ≠ i) := by
    intro t ht; split_ifs <;> omega
  have hφ2 : ∀ t < K'.j - 1, ∀ t' < K'.j - 1, (if 2 * t + 1 < i then 2 * t + 1 else 2 * t + 3) =
      (if 2 * t' + 1 < i then 2 * t' + 1 else 2 * t' + 3) → t = t' := by
    intro t ht t' ht' h; split_ifs at h <;> omega
  have core := @Ctx.lemA2core E V _ 𝓗 Q Z t L C hL k k' K K' β β' hK hK' hne hc hc'
  by_cases hA : ∃ r < 2 * K.j, 𝓗.lab f₂ = 𝓗.lab (K.e r)
  · obtain ⟨r, hr, hrl⟩ := hA
    have hrn : ∀ n < 2 * K.j, n ≠ r → 𝓗.lab f₂ ≠ 𝓗.lab (K.e n) := fun n hn h h' =>
      h (K.li _ _ hn hr (h'.symm.trans hrl))
    by_cases hr1 : r = 1
    · subst hr1
      obtain ⟨g', a1, a2, a3⟩ := 𝓗.X' (K.c 0) (e := K.e 0) (f := g) (g := K.e 1)
        (by rw [K.pt0 (by omega), K.c_zero, hgv])
        (by rw [K.pt1 (by omega), ← K.c_succ, K.pt0 (by omega)]) hgl
        (fun h => by have := K.li _ _ (by omega) (by omega) (hgl.symm.trans h); omega)
        (by rw [K.pt1 (by omega), K.c_zero, hgb]
            exact (hK.other_ne hK' hne (by omega) 0 (by omega)).symm)
        (by have := K.pt1 (n := 1) (by omega)
            rw [K.c_succ, Bool.not_not] at this
            rw [this, K.pt0 (by omega)]
            exact fun h => by have := K.vi _ _ (by omega) (by omega) h; omega)
      have hv2 : 𝓗.pt (K.c 0) (K.e 1) = K.v 2 := by
        have := K.pt1 (n := 1) (by omega)
        rwa [K.c_succ, Bool.not_not] at this
      rw [K.c_zero] at a2 a3 hv2
      refine core (g := g') (m₀ := 2) (r₀ := 0) (by omega) (by omega) (by omega) ?_
        (a2.trans hv2) (a3.trans hgb) a1 h1o hi hl1 hi hio h2o
        (fun n => n % 2 = 1 ∧ 3 ≤ n) (fun n => n % 2 = 1 ∧ n ≠ i) (fun t => 2 * t + 3)
        (fun t => if 2 * t + 1 < i then 2 * t + 1 else 2 * t + 3) (hrn 0 (by omega) (by omega))
        (hnc i hi rfl) (by intro n; omega) (by intro n; omega)
        (fun n hn h => ⟨by omega, by omega, by omega, by omega, hrn n hn (by omega)⟩) hp'
        (by intro t ht; omega) (by intro t ht t' ht' h; omega) hφ1 hφ2
      intro x hx
      rcases (𝓗.in_iff K.s _ _).1 hx with rfl | rfl | rfl
      · rw [a1]; exact hc.2 0 (by omega) _ (𝓗.in_lab _)
      · rw [a2]; exact hc.2 1 (by omega) _ (𝓗.in_pt _ _)
      · rw [a3]; exact hga _ (𝓗.in_pt _ _)
    · by_cases hr0 : r % 2 = 0
      · exact core (m₀ := 0) (r₀ := 1) (by omega) (by omega) (by omega) hga hgv hgb hgl h1o hi hl1
          hi hio h2o (fun n => n % 2 = 1 ∧ 3 ≤ n) (fun n => n % 2 = 1 ∧ n ≠ i) (fun t => 2 * t + 3)
          (fun t => if 2 * t + 1 < i then 2 * t + 1 else 2 * t + 3) (hrn 1 (by omega) (by omega))
          (hnc i hi rfl) (by intro n; omega) (by intro n; omega)
          (fun n hn h => ⟨by omega, by omega, by omega, by omega, hrn n hn (by omega)⟩) hp'
          (by intro t ht; omega) (by intro t ht t' ht' h; omega) hφ1 hφ2
      · exact core (m₀ := 0) (r₀ := 1) (by omega) (by omega) (by omega) hga hgv hgb hgl h1o hi hl1
          hi hio h2o (fun n => n % 2 = 0 ∧ 2 ≤ n) (fun n => n % 2 = 1 ∧ n ≠ i) (fun t => 2 * t + 2)
          (fun t => if 2 * t + 1 < i then 2 * t + 1 else 2 * t + 3) (hrn 1 (by omega) (by omega))
          (hnc i hi rfl) (by intro n; omega) (by intro n; omega)
          (fun n hn h => ⟨by omega, by omega, by omega, by omega, hrn n hn (by omega)⟩) hp'
          (by intro t ht; omega) (by intro t ht t' ht' h; omega) hφ1 hφ2
  · push Not at hA
    exact core (m₀ := 0) (r₀ := 1) (by omega) (by omega) (by omega) hga hgv hgb hgl h1o hi hl1
      hi hio h2o (fun n => n % 2 = 0 ∧ 2 ≤ n) (fun n => n % 2 = 1 ∧ n ≠ i) (fun t => 2 * t + 2)
      (fun t => if 2 * t + 1 < i then 2 * t + 1 else 2 * t + 3) (hA 1 (by omega))
      (hnc i hi rfl) (by intro n; omega) (by intro n; omega)
      (fun n hn h => ⟨by omega, by omega, by omega, by omega, hA n hn⟩) hp'
      (by intro t ht; omega) (by intro t ht t' ht' h; omega) hφ1 hφ2

theorem Ctx.lemA2iii (C : Q.Ctx Z t) (hL : 3 + 4 * L ≤ t) {k k' K K' β β'} (hK : Q.Vw k K β)
    (hK' : Q.Vw k' K' β') (hne : k ≠ k') (hc : Clean 𝓗 Z L K) (hc' : Clean 𝓗 Z L K')
    {g f₁ f₂ : E} {i m r : ℕ}
    (hga : 𝓗.Av Z g) (hgv : 𝓗.pt K.s g = K.v 0) (hgb : 𝓗.pt (!K.s) g = K'.v 0)
    (hgl : 𝓗.lab g = 𝓗.lab (K.e 1)) (h1o : Q.Opt Z K 1 f₁)
    (hi : i < 2 * K'.j) (hio : i % 2 = 1) (hl1 : 𝓗.lab f₁ = 𝓗.lab (K'.e i))
    (hmi : m ≤ i) (hmo : m % 2 = 1)
    (h2o : Q.Opt Z K' m f₂) (hr : r < 2 * K'.j) (hro : r % 2 = 1) (hrl : 𝓗.lab f₂ = 𝓗.lab (K'.e r)) :
    r = i ∨ r < m := by
  have hj := K.hj
  have hj' := K'.hj
  by_contra! hcon
  have hrn : ∀ n < 2 * K'.j, n ≠ r → 𝓗.lab f₂ ≠ 𝓗.lab (K'.e n) := fun n hn h h' =>
      h (K'.li _ _ hn hr (h'.symm.trans hrl))
  have hK0 : ∀ n < 2 * K.j, 𝓗.lab f₂ ≠ 𝓗.lab (K.e n) := fun n hn h =>
    hK.lab_ne hK' hne hn _ hr (h.symm.trans hrl)
  exact C.lemA2core hL hK hK' hne hc hc' (m₀ := 0) (r₀ := 1) (by omega) (by omega) (by omega)
    hga hgv hgb hgl h1o hi hl1 (m := m) (by omega) hmo h2o
    (fun n => n % 2 = 0 ∧ 2 ≤ n) (fun n => n % 2 = 1 ∧ n + 2 ≤ m ∨ n % 2 = 0 ∧ m < n)
    (fun t => 2 * t + 2) (fun t => if 2 * t + 3 ≤ m then 2 * t + 1 else 2 * t + 2)
    (hK0 _ (by omega)) (hrn i hi (by omega)) (by intro n; omega) (by intro n; omega)
    (fun n hn h => ⟨by omega, by omega, by omega, by omega, hK0 n hn⟩)
    (fun n hn h => ⟨by omega, by omega, by omega, by omega, hrn n hn (by omega)⟩)
    (by intro t ht; omega) (by intro t ht t' ht' h; omega)
    (by intro t ht; split_ifs <;> omega) (by intro t ht t' ht' h; split_ifs at h <;> omega)

theorem Ctx.lemA2b (C : Q.Ctx Z t) (hL : 3 + 4 * L ≤ t) {k k' K K' β β'} (hK : Q.Vw k K β)
    (hK' : Q.Vw k' K' β') (hne : k ≠ k') (hc : Clean 𝓗 Z L K) (hc' : Clean 𝓗 Z L K')
    {g f₁ : E} {i : ℕ}
    (hga : 𝓗.Av Z g) (hgv : 𝓗.pt K.s g = K.v 0) (hgb : 𝓗.pt (!K.s) g = K'.v 0)
    (hgl : 𝓗.lab g = 𝓗.lab (K.e 1)) (h1o : Q.Opt Z K 1 f₁)
    (hi : i < 2 * K'.j) (hio : i % 2 = 1) (hl1 : 𝓗.lab f₁ = 𝓗.lab (K'.e i)) {f : ℕ → E}
    (hf : ∀ m, 1 ≤ m → m < 2 * K'.j → Q.Opt Z K' m (f m)) :
    K'.j = 1 ∧ 𝓗.lab (f 1) = 𝓗.lab (K'.e 1) := by
  have hj := K.hj
  have hj' := K'.hj
  have hcross : ¬NC K' i (f i) := fun h =>
    C.lemA2i hL hK hK' hne hc hc' hga hgv hgb hgl h1o hi hio hl1 (hf i (by omega) hi) h
  have hi1 : i = 1 := by
    by_contra hi1
    have hf2 := hf 2 (by omega) (by omega)
    have hn2 : ¬NC K' 2 (f 2) := fun h2 => by
      obtain ⟨r, hr, hp, hl⟩ := C.chain hL hK' hc' hi
        (fun n h4 h5 => hf n (by omega) (by omega)) h2 i (by omega) le_rfl
      exact hcross (NC_of hr hl hp)
    obtain ⟨r, hr, hl, hp⟩ := C.l51o hL hK' hc' (m := 2) (by omega) (by omega) hf2
    have hr0 : r = 0 := by
      rcases hp with hp | hp
      · omega
      · exact (hn2 (NC_of hr hl (by omega))).elim
    subst hr0
    have hc2 : K'.c 2 = !K'.c 1 := K'.c_succ 1
    have hc1 : K'.c 1 = !K'.c 0 := K'.c_succ 0
    have hv2 := hf2.v
    have hw2 := hf2.w
    rw [hc2] at hv2 hw2
    rw [Bool.not_not] at hw2
    have q0 : 𝓗.pt (K'.c 1) (K'.e 0) = K'.v 1 := by rw [hc1]; exact K'.pt1 (by omega)
    have q0' : 𝓗.pt (!K'.c 1) (K'.e 0) = K'.v 0 := by
      rw [hc1, Bool.not_not]; exact K'.pt0 (by omega)
    have q1 := K'.pt0 (n := 1) (by omega)
    have q1' := K'.pt1 (n := 1) (by omega)
    obtain ⟨h, a1, a2, a3⟩ := 𝓗.X' (K'.c 1) (q1.trans q0.symm) (q1'.trans hv2.symm) hl.symm
      (fun h => by have := K'.li _ _ (by omega) (by omega) h; omega)
      (by rw [q0', q1']; exact fun h => by have := K'.vi _ _ (by omega) (by omega) h; omega)
      (by rw [q1]; exact hK'.fr_ne hw2 _ (by omega))
    have hs1 : (!K'.c 1) = K'.s := by rw [hc1, Bool.not_not, K'.c_zero]
    have hs2 : (!K'.s) = K'.c 1 := by rw [← hs1, Bool.not_not]
    have hAv : 𝓗.Av Z h := by
      intro x hx
      rcases (𝓗.in_iff (K'.c 1) _ _).1 hx with rfl | rfl | rfl
      · rw [a1]; exact hc'.2 1 (by omega) _ (𝓗.in_lab _)
      · rw [a2]; exact hf2.av _ (𝓗.in_pt _ _)
      · rw [a3]; exact hc'.2 0 (by omega) _ (𝓗.in_pt _ _)
    have := C.split k' K' β' hK' h 1 hAv (by rw [← hs1, a3, q0']) (by rw [hs2, a2]; exact hw2)
      a1 (by omega) (by omega)
    omega
  subst hi1
  have hf1 := hf 1 le_rfl hi
  have hl : 𝓗.lab (f 1) = 𝓗.lab (K'.e 1) := by
    unfold NC at hcross
    push Not at hcross
    obtain ⟨r, hr, hro, hrl⟩ := hcross
    rcases C.lemA2iii hL hK hK' hne hc hc' hga hgv hgb hgl h1o hi hio hl1 le_rfl hio hf1 hr
      (by omega) hrl with rfl | h
    · exact hrl
    · omega
  refine ⟨?_, hl⟩
  by_contra h
  exact hf1.lab_ne C hK' (by omega) hl

end Sys

end Erdos167.WeightedFourColorableStability

end

section

open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Erdos167.WeightedFourColorableStability

variable {E V : Type*} [Fintype E] {𝓗 : Hyp E V}

namespace Sys

variable {Q : Sys 𝓗} {Z : Finset V} {t L : ℕ}

def SpF (Q : Sys 𝓗) (k : Q.ι) (g : E) : Prop :=
  ∃ s o, ¬Q.J (𝓗.pt s g) ∧ Q.Fr (𝓗.pt (!s) g) ∧ Q.Tch (𝓗.pt s g) (some k) o ∧
    Q.Tch (𝓗.lab g) (some k) (!o)

theorem nm_of {M : Set E} (hM : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → ∀ s, 𝓗.pt s a ≠ 𝓗.pt s b) {a b : E}
    (ha : a ∈ M) (hb : b ∈ M) (h : 𝓗.lab a ≠ 𝓗.lab b) : ¬𝓗.Meet a b := by
  have := hM a ha b hb (fun h' => h (by rw [h']))
  exact not_meet true h (this _) (this _)

theorem Ctx.lemBlock (C : Q.Ctx Z t) (hL : 3 + 4 * L ≤ t) {k k' K K' β β'} (hK : Q.Vw k K β)
    (hK' : Q.Vw k' K' β') (hne : k ≠ k') (hc : Clean 𝓗 Z L K)
    {M : Set E} (hM : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → ∀ s, 𝓗.pt s a ≠ 𝓗.pt s b)
    (hMa : ∀ a ∈ M, 𝓗.Av Z a) {g f g' : E} {i μ : ℕ}
    (hgM : g ∈ M) (hgv : 𝓗.pt K.s g = K.v 0) (hgw : Q.Fr (𝓗.pt (!K.s) g))
    (hgl : 𝓗.lab g = 𝓗.lab (K.e (2 * K.j - 1)))
    (hμ0 : 0 < μ) (hμ : μ < 2 * K.j) (hfM : f ∈ M) (hfv : 𝓗.pt (K.c μ) f = K.v μ)
    (hfw : 𝓗.pt (!K.c μ) f = K'.v 0) (hi : i < 2 * K'.j) (hio : i % 2 = 1)
    (hfl : 𝓗.lab f = 𝓗.lab (K'.e i)) (hgM' : g' ∈ M) (hgF : Q.SpF k' g') : False := by
  have hj := K.hj
  have hj' := K'.hj
  have hc0 := K.c_zero
  have hc0' := K'.c_zero
  have hs : K'.s = !K.c μ := by
    apply bool_ne
    intro h
    have := K'.v_cls (m := 0) (by omega) f
    rw [K'.c_zero, h] at this
    exact this hfw
  obtain ⟨s, o, q1, q2, q3, q4⟩ := hgF
  obtain ⟨rfl, q5⟩ := special_view hK' q1 q3 q4
  have hfg : f ≠ g' := by
    rintro rfl
    rw [hs, Bool.not_not, hfv] at q2
    exact hK.fr_ne q2 μ (by omega) rfl
  obtain ⟨hgv', r, hr, hrp, hrl⟩ : 𝓗.pt K'.s g' = K'.v (2 * K'.j) ∧
      ∃ n < 2 * K'.j, n % 2 = 0 ∧ 𝓗.lab g' = 𝓗.lab (K'.e n) := by
    rcases q5 with ⟨q5, -⟩ | q5
    · refine (hM f hfM g' hgM' hfg K'.s ?_).elim
      rw [q5, hs, hfw]
    · exact q5
  obtain rfl := C.splitEnd hK' (hMa _ hgM') hgv' q2 hr hrl hrp
  have hKK := fun {n n'} (hn : n < 2 * K.j) (hn' : n' < 2 * K'.j) => hK.lab_ne hK' hne hn n' hn'
  have hvv := fun {n n'} (hn : n ≤ 2 * K.j) (hn' : n' ≤ 2 * K'.j) => hK.other_ne hK' hne hn n' hn'
  have hgK : ∀ n < 2 * K.j, 𝓗.Meet g (K.e n) → n = 0 ∨ n = 2 * K.j - 1 := by
    intro n hn hme
    rcases K.meetA (m := 0) (by omega) hn (by rw [hc0]; exact hgv)
      (by rw [hc0]; exact hK.fr_ne hgw) hme with h | h | h
    · exact .inl h
    · omega
    · exact .inr (K.li _ _ hn (by omega) (h.symm.trans hgl))
  have hfK : ∀ n < 2 * K.j, 𝓗.Meet f (K.e n) → n = μ ∨ n + 1 = μ := by
    intro n hn hme
    rcases K.meetA (m := μ) (by omega) hn hfv
      (by rw [hfw]; exact fun i hi => (hvv hi (by omega)).symm) hme with h | h | h
    · exact .inl h
    · exact .inr h
    · exact (hKK hn hi (h.symm.trans hfl)).elim
  have hgK2 : ∀ n < 2 * K.j, ¬𝓗.Meet g' (K.e n) := by
    intro n hn hme
    have := K.meet0 hn K'.s (by rw [hgv']; exact fun i hi => (hvv hi le_rfl).symm)
      (hK.fr_ne q2) hme
    exact hKK hn hr (this.symm.trans hrl)
  have hgK' : ∀ n < 2 * K'.j, ¬𝓗.Meet g (K'.e n) := by
    intro n hn hme
    have := K'.meet0 hn K.s (by rw [hgv]; exact fun i hi => hvv (by omega) hi)
      (hK'.fr_ne hgw) hme
    exact hKK (by omega) hn (hgl.symm.trans this)
  have hfK' : ∀ n < 2 * K'.j, 𝓗.Meet f (K'.e n) → n = 0 ∨ n = i := by
    intro n hn hme
    rcases K'.meetA (m := 0) (by omega) hn (by rw [hc0', hs]; exact hfw)
      (by rw [hc0', hs, Bool.not_not, hfv]; exact fun i hi => hvv (by omega) hi) hme with h | h | h
    · exact .inl h
    · omega
    · exact .inr (K'.li _ _ hn hi (h.symm.trans hfl))
  have hgK2' : ∀ n < 2 * K'.j, 𝓗.Meet g' (K'.e n) → n + 1 = 2 * K'.j ∨ n = 0 := by
    intro n hn hme
    rcases K'.meetA (m := 2 * K'.j) le_rfl hn (by rw [K'.c_end]; exact hgv')
      (by rw [K'.c_end]; exact hK'.fr_ne q2) hme with h | h | h
    · omega
    · exact .inl h
    · exact .inr (K'.li _ _ hn hr (h.symm.trans hrl))
  have hog : ∀ {X : List E} {c o}, c ≠ some k → Q.Hit {h | h ∈ g :: X} c o →
      Q.Hit {h | h ∈ X} c o := by
    intro X c o hck h
    rcases h.cons K.s with h | h | h | h
    · exact (hck (Tch_lab_K hK (by omega) hgl h)).elim
    · rw [hgv] at h; exact (hck (hK.comp_v (by omega) h)).elim
    · exact (hgw _ _ h).elim
    · exact h
  have hofg : ∀ {c o}, c ≠ some k → c ≠ some k' → ¬Q.Hit {h | h ∈ [f, g']} c o := by
    intro c o hck hck' h
    rcases h.cons (K.c μ) with h | h | h | h
    · exact hck' (Tch_lab_K hK' hi hfl h)
    · rw [hfv] at h; exact hck (hK.comp_v (by omega) h)
    · rw [hfw] at h; exact hck' (hK'.comp_v (by omega) h)
    · rcases h.cons K'.s with h | h | h | h
      · exact hck' (Tch_lab_K hK' hr hrl h)
      · rw [hgv'] at h; exact hck' (hK'.comp_v le_rfl h)
      · exact q2 _ _ h
      · exact Hit.nil h
  have nfg : ¬𝓗.Meet f g' := nm_of hM hfM hgM' (by
    rw [hfl, hrl]; intro h; have := K'.li _ _ hi hr h; omega)
  by_cases hμp : μ % 2 = 1
  · obtain ⟨c, h1, h1', h2, h3⟩ := C.path2 hL hK hK' hne hc [g, f, g']
      (fun n => n % 2 = 1 ∧ n + 2 ≤ μ ∨ n % 2 = 0 ∧ μ < n) (fun n => n % 2 = 0 ∧ 2 ≤ n)
      (K.j - 1) (K'.j - 1)
      (fun t => if 2 * t + 3 ≤ μ then 2 * t + 1 else 2 * t + 2) (fun t => 2 * t + 2)
      (.inr fun n hn => hn.1) (by simp)
      (by simpa using ⟨hMa _ hgM, hMa _ hfM, hMa _ hgM'⟩) (by
        simpa using ⟨⟨nm_of hM hgM hfM (by rw [hgl, hfl]; exact hKK (by omega) hi),
          nm_of hM hgM hgM' (by rw [hgl, hrl]; exact hKK (by omega) hr)⟩, nfg⟩)
      (by intro n; omega) (by intro n; omega) (by
        intro h hh n hn hp hme
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl
        · have := hgK n hn hme; omega
        · have := hfK n hn hme; omega
        · exact hgK2 n hn hme) (by
        intro h hh n hn hp hme
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl
        · exact hgK' n hn hme
        · have := hfK' n hn hme; omega
        · have := hgK2' n hn hme; omega)
      (by intro t ht; split_ifs <;> omega) (by intro t ht t' ht' h; split_ifs at h <;> omega)
      (by intro t ht; omega) (by intro t ht t' ht' h; omega) (by simp; omega)
    exact hofg h1 h1' (hog h1 h2)
  · obtain ⟨c, h1, h1', h2, h3⟩ := C.path2 hL hK hK' hne hc [f, g']
      (fun n => n % 2 = 0 ∧ n < μ ∨ n % 2 = 1 ∧ μ < n) (fun n => n % 2 = 0 ∧ 2 ≤ n)
      K.j (K'.j - 1)
      (fun t => if 2 * t < μ then 2 * t else 2 * t + 1) (fun t => 2 * t + 2)
      (.inr fun n hn => hn.1) (by simp)
      (by simpa using ⟨hMa _ hfM, hMa _ hgM'⟩) (by simpa using nfg)
      (by intro n; omega) (by intro n; omega) (by
        intro h hh n hn hp hme
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl
        · have := hfK n hn hme; omega
        · exact hgK2 n hn hme) (by
        intro h hh n hn hp hme
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl
        · have := hfK' n hn hme; omega
        · have := hgK2' n hn hme; omega)
      (by intro t ht; split_ifs <;> omega) (by intro t ht t' ht' h; split_ifs at h <;> omega)
      (by intro t ht; omega) (by intro t ht t' ht' h; omega) (by simp; omega)
    exact hofg h1 h1' h2

theorem Ctx.lemBfree (C : Q.Ctx Z t) (hL : 3 + 4 * L ≤ t) {k K β} (hK : Q.Vw k K β)
    (hc : Clean 𝓗 Z L K)
    {M : Set E} (hM : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → ∀ s, 𝓗.pt s a ≠ 𝓗.pt s b)
    (hMa : ∀ a ∈ M, 𝓗.Av Z a) {g : E} (hj2 : 2 ≤ K.j)
    (hgM : g ∈ M) (hgv : 𝓗.pt K.s g = K.v 0) (hgw : Q.Fr (𝓗.pt (!K.s) g))
    (hgl : 𝓗.lab g = 𝓗.lab (K.e (2 * K.j - 1))) {f : ℕ → E} {μ : ℕ}
    (hfM : ∀ m, 1 ≤ m → m < 2 * K.j → f m ∈ M)
    (hfv : ∀ m, 1 ≤ m → m < 2 * K.j → 𝓗.pt (K.c m) (f m) = K.v m)
    (hfw : ∀ m, 1 ≤ m → m < 2 * K.j → m ≠ μ → Q.Fr (𝓗.pt (!K.c m) (f m)))
    (hfJ : ∀ m, 1 ≤ m → m < 2 * K.j → ¬Q.J (𝓗.pt (!K.c m) (f m)))
    (hun : ∀ m, 1 ≤ m → m < 2 * K.j → ∀ c o, c ≠ some k → Q.Tch (𝓗.pt (!K.c m) (f m)) c o →
      Q.Tch (𝓗.lab (f m)) c (!o) → False) : False := by
  have hc0 := K.c_zero
  have hc1 : ∀ m, K.c (m + 1) = !K.c m := K.c_succ
  have hwK : ∀ m, 1 ≤ m → m < 2 * K.j → ∀ i ≤ 2 * K.j, 𝓗.pt (!K.c m) (f m) = K.v i →
      i = 2 * K.j ∧ m % 2 = 1 := by
    intro m h1 h2 i hi h
    have h3 := hK.J_iff hi
    rw [← h] at h3
    have h4 : i = 0 ∨ i = 2 * K.j := by
      by_contra hh; exact hfJ m h1 h2 (h3.2 (by omega))
    have h5 : K.c i = K.s := by rcases h4 with rfl | rfl; exacts [K.c_zero, K.c_end]
    have h6 : (!K.c m) = K.s := by
      by_contra hh
      have := bool_ne hh
      rw [this, ← h5] at h
      exact K.v_cls hi _ h
    have h7 : m % 2 = 1 := by
      by_contra hh
      rw [K.c_eq (m := m) (n := 0) (by omega), hc0] at h6
      simp at h6
    refine ⟨?_, h7⟩
    rcases h4 with rfl | rfl
    · exfalso
      by_cases hg : g = f m
      · rw [← h6, Bool.not_not, hg, hfv m h1 h2] at hgw
        exact hK.fr_ne hgw m (by omega) rfl
      · refine hM g hgM (f m) (hfM m h1 h2) hg K.s ?_
        rw [hgv, ← h6, h]
    · rfl
  have hhit : ∀ m, 1 ≤ m → m < 2 * K.j → ∀ {X : List E} {c o}, c ≠ some k →
      Q.Hit {h | h ∈ f m :: X} c o →
      Q.Tch (𝓗.lab (f m)) c o ∨ Q.Tch (𝓗.pt (!K.c m) (f m)) c o ∨ Q.Hit {h | h ∈ X} c o := by
    intro m h1 h2 X c o hck h
    rcases h.cons (K.c m) with h | h | h | h
    · exact .inl h
    · rw [hfv m h1 h2] at h; exact (hck (hK.comp_v (by omega) h)).elim
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have hU : ∀ m, 1 ≤ m → m < 2 * K.j → ∀ c, c ≠ some k → Q.Hit {h | h ∈ [f m]} c true →
      Q.Hit {h | h ∈ [f m]} c false → False := by
    intro m h1 h2 c hck h3 h4
    rcases hhit m h1 h2 hck h3 with h3 | h3 | h3 <;> rcases hhit m h1 h2 hck h4 with h4 | h4 | h4
    · exact absurd (Tch_uniq (not_J_lab _) h3 h4).2 (by simp)
    · exact hun m h1 h2 c _ hck h4 h3
    · exact Hit.nil h4
    · exact hun m h1 h2 c _ hck h3 h4
    · exact absurd (Tch_uniq (hfJ m h1 h2) h3 h4).2 (by simp)
    · exact Hit.nil h4
    · exact Hit.nil h3
    · exact Hit.nil h3
    · exact Hit.nil h3
  have hog : ∀ {X : List E} {c o}, c ≠ some k → Q.Hit {h | h ∈ g :: X} c o →
      Q.Hit {h | h ∈ X} c o := by
    intro X c o hck h
    rcases h.cons K.s with h | h | h | h
    · exact (hck (Tch_lab_K hK (by omega) hgl h)).elim
    · rw [hgv] at h; exact (hck (hK.comp_v (by omega) h)).elim
    · exact (hgw _ _ h).elim
    · exact h
  have hgK : ∀ n < 2 * K.j, 𝓗.Meet g (K.e n) → n = 0 ∨ n = 2 * K.j - 1 := by
    intro n hn hme
    rcases K.meetA (m := 0) (by omega) hn (by rw [hc0]; exact hgv)
      (by rw [hc0]; exact hK.fr_ne hgw) hme with h | h | h
    · exact .inl h
    · omega
    · exact .inr (K.li _ _ hn (by omega) (h.symm.trans hgl))
  have hfK : ∀ m, 1 ≤ m → m < 2 * K.j → ∀ n < 2 * K.j, 𝓗.Meet (f m) (K.e n) →
      n = m ∨ n + 1 = m ∨ (n = 2 * K.j - 1 ∧ m % 2 = 1) ∨ 𝓗.lab (f m) = 𝓗.lab (K.e n) := by
    intro m h1 h2 n hn hme
    rcases K.meet_iff hn (K.c m) hme with h | h | h | h | h
    · exact .inr (.inr (.inr h))
    · exact .inl (K.vi _ _ (by omega) (by omega) (h.symm.trans (hfv m h1 h2)))
    · exact .inr (.inl (K.vi _ _ (by omega) (by omega) (h.symm.trans (hfv m h1 h2))))
    · have := hwK m h1 h2 _ (by omega) h; omega
    · have := hwK m h1 h2 _ (by omega) h; omega
  have ha : ∀ m, 1 ≤ m → m < 2 * K.j → m % 2 = 0 →
      ∃ r < 2 * K.j, 𝓗.lab (f m) = 𝓗.lab (K.e r) ∧ (r % 2 = 0 ∧ r < m ∨ r % 2 = 1 ∧ m < r) := by
    intro m h1 h2 h3
    exact C.l51 hL hK hc (by omega) h3 (hMa _ (hfM m h1 h2)) (hfv m h1 h2)
      (fun i hi h => by have := hwK m h1 h2 i hi h; omega) (hU m h1 h2)
  have hb : ∀ m, 1 ≤ m → m < 2 * K.j → m % 2 = 1 →
      ∃ r < 2 * K.j, 𝓗.lab (f m) = 𝓗.lab (K.e r) ∧
        (r = 2 * K.j - 1 ∨ r % 2 = 1 ∧ r < m ∨ r % 2 = 0 ∧ m < r) := by
    intro m h1 h2 h3
    by_contra! hcon
    obtain ⟨c, q1, q2, q3⟩ := C.path1 hL hK hc [g, f m]
      (fun n => n % 2 = 1 ∧ n + 2 ≤ m ∨ n % 2 = 0 ∧ m < n) (K.j - 1)
      (fun t => if 2 * t + 3 ≤ m then 2 * t + 1 else 2 * t + 2) (by simp)
      (by simpa using ⟨hMa _ hgM, hMa _ (hfM m h1 h2)⟩) (by
        simpa using nm_of hM hgM (hfM m h1 h2) (fun h =>
          (hcon (2 * K.j - 1) (by omega) (h.symm.trans hgl)).1 rfl))
      (by intro n; omega) (by
        intro h hh n hn hp hme
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl
        · have := hgK n hn hme; omega
        · rcases hfK m h1 h2 n hn hme with h | h | h | h
          · omega
          · omega
          · omega
          · have := hcon n hn h; omega)
      (by intro t ht; split_ifs <;> omega) (by intro t ht t' ht' h; split_ifs at h <;> omega)
      (by simp; omega)
    exact hU m h1 h2 c q1 (hog q1 q2) (hog q1 q3)
  have hlK : ∀ m, 1 ≤ m → m < 2 * K.j → ∃ r < 2 * K.j, 𝓗.lab (f m) = 𝓗.lab (K.e r) := by
    intro m h1 h2
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · obtain ⟨r, a, b, -⟩ := ha m h1 h2 h; exact ⟨r, a, b⟩
    · obtain ⟨r, a, b, -⟩ := hb m h1 h2 h; exact ⟨r, a, b⟩
  have hcc : ∀ m, 1 ≤ m → m + 1 < 2 * K.j → 𝓗.lab (f m) ≠ 𝓗.lab (f (m + 1)) := by
    intro m h1 h2 h
    have hv' := hfv (m + 1) (by omega) h2
    have hJ' := hfJ (m + 1) (by omega) h2
    rw [hc1] at hv' hJ'
    rw [Bool.not_not] at hJ'
    have hJ0 := (hK.J_iff (n := m) (by omega)).2 (by omega)
    have hJ1 := (hK.J_iff (n := m + 1) (by omega)).2 (by omega)
    have hll : 𝓗.lab (f m) ≠ 𝓗.lab (K.e m) := by
      intro h5
      by_cases hm : m = μ
      · have h6 := hfw (m + 1) (by omega) h2 (by omega)
        rw [hc1] at h6
        exact C.swap _ _ _ (f (m + 1)) (!K.c m) (hK.on (n := m) (by omega))
          (hMa _ (hfM (m + 1) (by omega) h2)) (h.symm.trans h5) (hv'.trans (K.pt1 (by omega)).symm)
          (by rw [Bool.not_not, K.pt0 (by omega)]; exact hJ0) h6
      · exact C.swap _ _ _ (f m) (K.c m) (hK.on (n := m) (by omega))
          (hMa _ (hfM m h1 (by omega))) h5 ((hfv m h1 (by omega)).trans (K.pt0 (by omega)).symm)
          (by rw [K.pt1 (by omega)]; exact hJ1) (hfw m h1 (by omega) hm)
    obtain ⟨h, hAv, a1, a2, a3, a4⟩ := C.lem32 (by omega) hK (n := m) (by omega)
      (hc.2 m (by omega) _ (𝓗.in_lab _)) (hMa _ (hfM m h1 (by omega)))
      (hMa _ (hfM (m + 1) (by omega) h2)) (hfv m h1 (by omega)) hv' h
      (hfJ m h1 (by omega)) hJ' hll (fun h5 => hfJ m h1 (by omega) (h5 ▸ hJ1))
      (fun h5 => hJ' (h5 ▸ hJ0))
    rcases a4 with ⟨a4, a5⟩ | ⟨a4, a5⟩
    · have hs : K.s = !K.c m := by rw [← hc0]; exact K.c_ne (by omega)
      rw [hs, a3] at a4
      have := hwK m h1 (by omega) 0 (by omega) a4; omega
    · have hs : K.s = K.c m := by rw [← hc0]; exact K.c_eq (by omega)
      have h5 : m + 1 = μ := by
        by_contra hh
        have h6 := hfw (m + 1) (by omega) h2 hh
        rw [hc1, Bool.not_not, ← a2, ← hs, a4] at h6
        exact hK.fr_ne h6 _ le_rfl rfl
      have := C.splitEnd hK hAv a4 (by rw [hs, a3]; exact hfw m h1 (by omega) (by omega))
        (i := m) (by omega) a1 a5
      omega
  have hd : ∀ m, 1 ≤ m → m + 1 < 2 * K.j → NC K m (f m) →
      𝓗.pt (!K.c m) (f m) ≠ K.v (2 * K.j) →
      ∃ r < 2 * K.j, r % 2 = m % 2 ∧ 𝓗.lab (f (m + 1)) = 𝓗.lab (K.e r) := by
    intro m h1 h2 h3 h4
    refine C.l52 hL hK hc h2 (hMa _ (hfM m h1 (by omega))) (hMa _ (hfM (m + 1) (by omega) h2))
      (hfv m h1 (by omega)) (fun i hi h => ?_) (hfv (m + 1) (by omega) h2) (fun i hi h => ?_)
      (hcc m h1 h2) (fun c hck h5 h6 => ?_) h3
    · have := (hwK m h1 (by omega) i hi h).1
      exact h4 (this ▸ h)
    · have := hwK (m + 1) (by omega) h2 i hi h; omega
    · obtain ⟨r, hr, hrl⟩ := hlK m h1 (by omega)
      obtain ⟨r', hr', hrl'⟩ := hlK (m + 1) (by omega) h2
      have key : ∀ o, Q.Hit {h | h ∈ [f m, f (m + 1)]} c o →
          Q.Tch (𝓗.pt (!K.c m) (f m)) c o ∨ Q.Tch (𝓗.pt (!K.c (m + 1)) (f (m + 1))) c o := by
        intro o h
        rcases hhit m h1 (by omega) hck h with h | h | h
        · exact (hck (Tch_lab_K hK hr hrl h)).elim
        · exact .inl h
        · rcases hhit (m + 1) (by omega) h2 hck h with h | h | h
          · exact (hck (Tch_lab_K hK hr' hrl' h)).elim
          · exact .inr h
          · exact (Hit.nil h).elim
      by_cases hm : m = μ
      · have h7 := hfw (m + 1) (by omega) h2 (by omega)
        exact absurd (Tch_uniq (hfJ m h1 (by omega)) ((key _ h5).resolve_right (h7 _ _))
          ((key _ h6).resolve_right (h7 _ _))).2 (by simp)
      · have h7 := hfw m h1 (by omega) hm
        exact absurd (Tch_uniq (hfJ (m + 1) (by omega) h2) ((key _ h5).resolve_left (h7 _ _))
          ((key _ h6).resolve_left (h7 _ _))).2 (by simp)
  have he : ∃ r < 2 * K.j, r % 2 ≠ 1 % 2 ∧ 𝓗.lab (f 1) = 𝓗.lab (K.e r) := by
    obtain ⟨r, hr, hrl, hrr⟩ := hb 1 le_rfl (by omega) rfl
    rcases hrr with rfl | hrr | hrr
    · exfalso
      have hv' := hfv 1 le_rfl (by omega)
      have hJ' := hfJ 1 le_rfl (by omega)
      have h01 : K.c 1 = !K.c 0 := hc1 0
      have hwK1 := hwK 1 le_rfl (by omega) 0 (by omega)
      rw [h01] at hv' hJ' hwK1
      rw [Bool.not_not] at hJ' hwK1
      obtain ⟨h, hAv, a1, a2, a3, a4⟩ := C.lem32 (by omega) hK (n := 0) (by omega)
        (hc.2 0 (by omega) _ (𝓗.in_lab _)) (hMa _ hgM) (hMa _ (hfM 1 le_rfl (by omega)))
        (by rw [hc0]; exact hgv) hv' (hgl.trans hrl.symm) (by rw [hc0]; exact hgw.not_J) hJ'
        (fun h5 => by have := K.li _ _ (by omega) (by omega) (hgl.symm.trans h5); omega)
        (by rw [hc0]; exact hK.fr_ne hgw _ (by omega)) (fun h5 => by have := hwK1 h5; omega)
      rcases a4 with ⟨-, a5⟩ | ⟨a4, -⟩
      · omega
      · rw [hc0] at a3
        exact C.swap2 k K β hK hj2 g h (hMa _ hgM) hAv hgv hgl a4 a1 a3 hgw
    · omega
    · exact ⟨r, hr, by omega, hrl⟩
  by_cases hst : ∃ r < 2 * K.j, r % 2 ≠ (2 * K.j - 1) % 2 ∧
      𝓗.lab (f (2 * K.j - 1)) = 𝓗.lab (K.e r)
  · obtain ⟨r, hr, hrp, hrl⟩ := hst
    obtain ⟨c, q1, q2, q3⟩ := C.path1 hL hK hc [g, f (2 * K.j - 1)]
      (fun n => n % 2 = 1 ∧ n ≠ 2 * K.j - 1) (K.j - 1) (fun t => 2 * t + 1) (by simp)
      (by simpa using ⟨hMa _ hgM, hMa _ (hfM (2 * K.j - 1) (by omega) (by omega))⟩) (by
        simpa using nm_of hM hgM (hfM (2 * K.j - 1) (by omega) (by omega)) (fun h => by
          have := K.li _ _ hr (by omega) (hrl.symm.trans (h.symm.trans hgl)); omega))
      (by intro n; omega) (by
        intro h hh n hn hp hme
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl
        · have := hgK n hn hme; omega
        · rcases hfK _ (by omega) (by omega) n hn hme with h | h | h | h
          · omega
          · omega
          · omega
          · have := K.li _ _ hr hn (hrl.symm.trans h); omega)
      (by intro t ht; omega) (by intro t ht t' ht' h; omega) (by simp; omega)
    exact hU _ (by omega) (by omega) c q1 (hog q1 q2) (hog q1 q3)
  · have hex : ∃ m, 1 ≤ m ∧ m < 2 * K.j ∧ ¬∃ r < 2 * K.j, r % 2 ≠ m % 2 ∧
        𝓗.lab (f m) = 𝓗.lab (K.e r) := ⟨2 * K.j - 1, by omega, by omega, hst⟩
    obtain ⟨m, ⟨hm1, hm2, hm3⟩, hmin⟩ := Nat.findX hex
    have hm4 : m ≠ 1 := by rintro rfl; exact hm3 he
    obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
    obtain ⟨r, hr, hrp, hrl⟩ : ∃ r < 2 * K.j, r % 2 ≠ a % 2 ∧ 𝓗.lab (f a) = 𝓗.lab (K.e r) := by
      by_contra hh
      exact hmin a (by omega) ⟨by omega, by omega, hh⟩
    have haw : 𝓗.pt (!K.c a) (f a) = K.v (2 * K.j) := by
      by_contra hh
      obtain ⟨r', hr', h5, h6⟩ := hd a (by omega) hm2 (NC_of hr hrl hrp) hh
      exact hm3 ⟨r', hr', by omega, h6⟩
    have hao := (hwK a (by omega) (by omega) _ le_rfl haw).2
    have haμ : a = μ := by
      by_contra hh
      have := hfw a (by omega) (by omega) hh
      rw [haw] at this
      exact hK.fr_ne this _ le_rfl rfl
    have har : a < r := by
      obtain ⟨r', hr', h5, h6⟩ := hb a (by omega) (by omega) hao
      have := K.li _ _ hr hr' (hrl.symm.trans h5); omega
    obtain ⟨q, hq, hql, hqq⟩ := ha (a + 1) (by omega) hm2 (by omega)
    have hqp : q % 2 = 0 ∧ q < a + 1 := by
      by_contra hh
      exact hm3 ⟨q, hq, by omega, hql⟩
    have ngf : 𝓗.lab g ≠ 𝓗.lab (f a) := fun h => by
      have := K.li _ _ hr (by omega) (hrl.symm.trans (h.symm.trans hgl)); omega
    have ngf' : 𝓗.lab g ≠ 𝓗.lab (f (a + 1)) := fun h => by
      have := K.li _ _ hq (by omega) (hql.symm.trans (h.symm.trans hgl)); omega
    have nff' : 𝓗.lab (f a) ≠ 𝓗.lab (f (a + 1)) := fun h => by
      have := K.li _ _ hq hr (hql.symm.trans (h.symm.trans hrl)); omega
    have m1 := hfM a (by omega) (by omega)
    have m2 := hfM (a + 1) (by omega) hm2
    obtain ⟨c, q1, q2, q3⟩ := C.path1 hL hK hc [g, f a, f (a + 1)]
      (fun n => n % 2 = 1 ∧ n + 2 ≤ a ∨ n % 2 = 1 ∧ a + 2 ≤ n ∧ n < r ∨ n % 2 = 0 ∧ r + 2 ≤ n)
      (K.j - 2)
      (fun t => if 2 * t + 3 ≤ a then 2 * t + 1 else if 2 * t + 3 < r then 2 * t + 3 else 2 * t + 4)
      (by simp) (by simpa using ⟨hMa _ hgM, hMa _ m1, hMa _ m2⟩)
      (by simpa using ⟨⟨nm_of hM hgM m1 ngf, nm_of hM hgM m2 ngf'⟩, nm_of hM m1 m2 nff'⟩)
      (by intro n; omega) (by
        intro h hh n hn hp hme
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl
        · have := hgK n hn hme; omega
        · rcases hfK _ (by omega) (by omega) n hn hme with h | h | h | h
          · omega
          · omega
          · omega
          · have := K.li _ _ hr hn (hrl.symm.trans h); omega
        · rcases hfK _ (by omega) (by omega) n hn hme with h | h | h | h
          · omega
          · omega
          · omega
          · have := K.li _ _ hq hn (hql.symm.trans h); omega)
      (by intro t ht; split_ifs <;> omega) (by intro t ht t' ht' h; split_ifs at h <;> omega)
      (by simp; omega)
    rcases hhit a (by omega) (by omega) q1 (hog q1 q2) with h | h | h
    · exact q1 (Tch_lab_K hK hr hrl h)
    · rw [haw] at h; exact q1 (hK.comp_v le_rfl h)
    · rcases hhit (a + 1) (by omega) hm2 q1 h with h | h | h
      · exact q1 (Tch_lab_K hK hq hql h)
      · exact hfw (a + 1) (by omega) hm2 (by omega) _ _ h
      · exact Hit.nil h

theorem Ctx.lemB (C : Q.Ctx Z t) (hL : 3 + 4 * L ≤ t) {k K β} (hK : Q.Vw k K β)
    (hc : Clean 𝓗 Z L K)
    {M : Set E} (hM : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → ∀ s, 𝓗.pt s a ≠ 𝓗.pt s b)
    (hMa : ∀ a ∈ M, 𝓗.Av Z a) {g : E} (hj2 : 2 ≤ K.j)
    (hgM : g ∈ M) (hgv : 𝓗.pt K.s g = K.v 0) (hgw : Q.Fr (𝓗.pt (!K.s) g)) {i₀ : ℕ}
    (hi₀ : i₀ < 2 * K.j) (hio₀ : i₀ % 2 = 1)
    (hgl : 𝓗.lab g = 𝓗.lab (K.e i₀)) {f : ℕ → E} {μ : ℕ}
    (hfM : ∀ m, 1 ≤ m → m < 2 * K.j → f m ∈ M)
    (hfv : ∀ m, 1 ≤ m → m < 2 * K.j → 𝓗.pt (K.c m) (f m) = K.v m)
    (hfw : ∀ m, 1 ≤ m → m < 2 * K.j → m ≠ μ → Q.Fr (𝓗.pt (!K.c m) (f m)))
    (hfJ : ∀ m, 1 ≤ m → m < 2 * K.j → ¬Q.J (𝓗.pt (!K.c m) (f m))) :
    1 ≤ μ ∧ μ < 2 * K.j ∧ ∃ k' o, k' ≠ k ∧ Q.Tch (𝓗.pt (!K.c μ) (f μ)) (some k') o ∧
      ∀ g' ∈ M, ¬Q.SpF k' g' := by
  obtain rfl := C.split k K β hK g i₀ (hMa _ hgM) hgv hgw hgl hio₀ hi₀
  by_contra hcon
  refine C.lemBfree hL hK hc hM hMa hj2 hgM hgv hgw hgl hfM hfv hfw hfJ ?_
  intro m h1 h2 c o hck h3 h4
  have hmμ : m = μ := by
    by_contra hh; exact hfw m h1 h2 hh _ _ h3
  subst hmμ
  obtain ⟨k', K', rfl, hK', h5, h6⟩ := end_view (hfJ m h1 h2) h3
  obtain ⟨i, hi, hil, hip⟩ := hK'.of_tch_lab h4
  have hkk : k ≠ k' := by rintro rfl; exact hck rfl
  refine hcon ⟨h1, h2, k', o, hkk.symm, h3, fun g' hg' hF => ?_⟩
  refine C.lemBlock hL hK hK' hkk hc hM hMa hgM hgv hgw hgl h1 h2 (hfM m h1 h2) (hfv m h1 h2)
    h5 hi ?_ hil hg' hF
  by_contra h8
  simp [h8] at hip

end Sys

end Erdos167.WeightedFourColorableStability

end

section

open scoped Classical

set_option linter.unusedSectionVars false

namespace Erdos167.WeightedFourColorableStability

variable {E V : Type*} {𝓗 : Hyp E V}

def IsM (𝓗 : Hyp E V) (A : Finset E) : Prop := ∀ a ∈ A, ∀ b ∈ A, 𝓗.Meet a b → a = b

namespace Sys

noncomputable def half (Q : Sys 𝓗) : ℕ := ∑ k, (Q.P k).j + #(Q.cyc false)

theorem v_tch (Q : Sys 𝓗) {k : Q.ι} {n : ℕ} (h : n ≤ 2 * (Q.P k).j) :
    ∃ o, Q.Tch ((Q.P k).v n) (some k) o := (Vw.self k).exT h

theorem l_tch (Q : Sys 𝓗) {k : Q.ι} {n : ℕ} (h : n < 2 * (Q.P k).j) :
    ∃ o, Q.Tch (𝓗.lab ((Q.P k).e n)) (some k) o := ⟨_, (Vw.self k).tchl h⟩

def add (Q : Sys 𝓗) (K : Path 𝓗) (hv : ∀ n ≤ 2 * K.j, Q.Fr (K.v n))
    (hl : ∀ n < 2 * K.j, Q.Fr (𝓗.lab (K.e n))) : Sys 𝓗 where
  ι := Option Q.ι
  fι := inferInstance
  P x := x.elim K Q.P
  cyc := Q.cyc
  pv := by
    rintro (_ | k) (_ | k') n n' h1 h2 h3 h4
    · exact h1 rfl
    · obtain ⟨o, h5⟩ := Q.v_tch h3
      exact hv n h2 _ _ (h4 ▸ h5)
    · obtain ⟨o, h5⟩ := Q.v_tch h2
      exact hv n' h3 _ _ (h4 ▸ h5)
    · exact Q.pv _ _ _ _ (fun h => h1 (by rw [h])) h2 h3 h4
  pl := by
    rintro (_ | k) (_ | k') n n' h1 h2 h3 h4
    · exact h1 rfl
    · obtain ⟨o, h5⟩ := Q.l_tch h3
      exact hl n h2 _ _ (h4 ▸ h5)
    · obtain ⟨o, h5⟩ := Q.l_tch h2
      exact hl n' h3 _ _ (h4 ▸ h5)
    · exact Q.pl _ _ _ _ (fun h => h1 (by rw [h])) h2 h3 h4
  cl := Q.cl
  cp := Q.cp
  c2 := Q.c2
  cv := by
    rintro o s h (_ | k) n h1 h2 h3
    · exact hv n h2 none o ⟨h, h1, .inr ⟨s, h3⟩⟩
    · exact Q.cv _ _ _ _ _ h1 h2 h3
  cpl := by
    rintro o h (_ | k) n h1 h2 h3
    · exact hl n h2 none o ⟨h, h1, .inl h3⟩
    · exact Q.cpl _ _ _ _ h1 h2 h3

theorem add_half (Q : Sys 𝓗) (K : Path 𝓗) (hv hl) : (Q.add K hv hl).half = Q.half + K.j := by
  change ∑ k : Option Q.ι, (k.elim K Q.P).j + #(Q.cyc false) = _
  rw [Fintype.sum_option, half]
  simp only [Option.elim]
  omega

variable [Fintype E]

theorem side_path (Q : Sys 𝓗) (k : Q.ι) (o : Bool) : #(Q.side (some k) o) = (Q.P k).j := by
  obtain ⟨b, hb, hb'⟩ : ∃ b, b < 2 ∧ ∀ n, (o = ((Q.P k).s ^^ decide (n % 2 = 1)) ↔ n % 2 = b) := by
    by_cases h : o = (Q.P k).s
    · refine ⟨0, by omega, fun n => ?_⟩
      rw [h]; by_cases hn : n % 2 = 1
      · simp [hn]
      · simp [hn]; omega
    · refine ⟨1, by omega, fun n => ?_⟩
      rw [bool_ne h]; by_cases hn : n % 2 = 1 <;> simp [hn]
  have : Q.side (some k) o = (range (Q.P k).j).image fun i => (Q.P k).e (2 * i + b) := by
    ext h
    simp only [side, mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · rintro ⟨n, hn, rfl, h⟩
      have := (hb' n).1 h
      exact ⟨n / 2, by omega, by congr 1; omega⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨2 * i + b, by omega, rfl, (hb' _).2 (by omega)⟩
  rw [this, card_image_of_injOn, card_range]
  intro i hi i' hi' h
  simp only [coe_range, Set.mem_Iio] at hi hi'
  have := (Q.P k).li _ _ (by omega) (by omega) (congrArg 𝓗.lab h)
  omega

theorem cyc_card (Q : Sys 𝓗) (o : Bool) : #(Q.cyc o) = #(Q.cyc false) := by
  have key : ∀ o, #(Q.cyc o) ≤ #(Q.cyc (!o)) := fun o =>
    card_le_card_of_forall_subsingleton (fun h h' => 𝓗.pt false h' = 𝓗.pt false h)
      (fun h hh => Q.c2 o false h hh)
      (fun h _ a ha b hb => Q.cp o false _ _ ha.1 hb.1 (ha.2.symm.trans hb.2))
  cases o
  · rfl
  · exact le_antisymm (key true) (key false)

noncomputable def sel (Q : Sys 𝓗) (σ : Option Q.ι → Bool) : Finset E :=
  univ.filter fun m => ∃ c, Q.On c (σ c) m

theorem mem_sel {Q : Sys 𝓗} {σ : Option Q.ι → Bool} {m : E} :
    m ∈ Q.sel σ ↔ ∃ c, Q.On c (σ c) m := by simp [sel]

theorem sel_isM (Q : Sys 𝓗) (σ : Option Q.ι → Bool) : IsM 𝓗 (Q.sel σ) := by
  intro a ha b hb h
  obtain ⟨c, h1⟩ := mem_sel.1 ha
  obtain ⟨c', h2⟩ := mem_sel.1 hb
  obtain ⟨rfl, h3⟩ := On_meet h1 h2 h
  exact h3 rfl

theorem sel_card (Q : Sys 𝓗) (σ : Option Q.ι → Bool) : #(Q.sel σ) = Q.half := by
  have h1 : Q.sel σ = univ.biUnion fun c => Q.side c (σ c) := by
    ext m; simp [mem_sel, side]
  rw [h1, card_biUnion]
  · rw [Fintype.sum_option, half]
    simp only [side_path]
    have : Q.side none (σ none) = Q.cyc (σ none) := by ext m; simp [side, On]
    rw [this, cyc_card]; omega
  · intro c _ c' _ hc
    refine disjoint_left.2 fun m h h' => hc ?_
    exact (On_uniq (mem_filter.1 h).2 (mem_filter.1 h').2).1

end Sys

structure Pr (𝓗 : Hyp E V) (M : Bool → Finset E) : Prop where
  ml : ∀ o o' h h', h ∈ M o → h' ∈ M o' → 𝓗.lab h = 𝓗.lab h' → h = h' ∧ o = o'
  mp : ∀ o s h h', h ∈ M o → h' ∈ M o → 𝓗.pt s h = 𝓗.pt s h' → h = h'
  ma : ∀ o o' h h', h ∈ M o → h' ∈ M o' → (∀ s, 𝓗.pt s h = 𝓗.pt s h') → h = h'

structure Wk (𝓗 : Hyp E V) (M : Bool → Finset E) (o s : Bool) (x : V) (n : ℕ) (v : ℕ → V)
    (e : ℕ → E) : Prop where
  m : ∀ i < n, e i ∈ M (o ^^ decide (i % 2 = 1))
  p0 : ∀ i < n, 𝓗.pt (s ^^ decide (i % 2 = 1)) (e i) = v i
  p1 : ∀ i < n, 𝓗.pt (s ^^ decide ((i + 1) % 2 = 1)) (e i) = v (i + 1)
  z : v 0 = x
  vi : ∀ i i', i ≤ n → i' ≤ n → v i = v i' → i = i'

theorem Wk.ei {M : Bool → Finset E} (hM : Pr 𝓗 M) {o s x n v e} (h : Wk 𝓗 M o s x n v e)
    {i i' : ℕ} (hi : i < n) (hi' : i' < n) (hh : 𝓗.lab (e i) = 𝓗.lab (e i')) : i = i' := by
  obtain ⟨h1, h2⟩ := hM.ml _ _ _ _ (h.m i hi) (h.m i' hi') hh
  have h3 := h.p0 i hi
  have h4 := h.p0 i' hi'
  rw [show decide (i % 2 = 1) = decide (i' % 2 = 1) by
    cases o <;> simpa using h2, h1] at h3
  exact h.vi _ _ (by omega) (by omega) (h3.symm.trans h4)

theorem Wk.off {M : Bool → Finset E} (hM : Pr 𝓗 M) {o s x n v e} (h : Wk 𝓗 M o s x n v e)
    (hn : 1 ≤ n) (hx : ∀ h' ∈ M (!o), ∀ s', 𝓗.pt s' h' ≠ x) {o' s' : Bool} {h' : E}
    (hh : h' ∈ M o') (hne : ∀ i < n, h' ≠ e i) {i : ℕ} (hi : i ≤ n) (hv : 𝓗.pt s' h' = v i) :
    i = n ∧ o' = (o ^^ decide (n % 2 = 1)) ∧ s' = (s ^^ decide (n % 2 = 1)) := by
  have hs : s' = (s ^^ decide (i % 2 = 1)) := by
    apply Classical.byContradiction
    intro hs
    rw [bool_ne hs] at hv
    rcases Nat.lt_or_ge i n with h1 | h1
    · exact 𝓗.ptne _ _ _ ((h.p0 i h1).trans hv.symm)
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      exact 𝓗.ptne _ _ _ ((h.p1 m (by omega)).trans hv.symm)
  have h1 : ∀ m < n, m = i ∨ m + 1 = i → o' ≠ (o ^^ decide (m % 2 = 1)) := by
    intro m hm hmi ho
    refine hne m hm (hM.mp o' s' _ _ hh (ho ▸ h.m m hm) ?_)
    rw [hv, hs]
    rcases hmi with rfl | rfl
    · exact (h.p0 m hm).symm
    · exact (h.p1 m hm).symm
  have h2 : i ≠ 0 := by
    rintro rfl
    have h3 := bool_ne (h1 0 (by omega) (.inl rfl))
    simp only [Nat.zero_mod, zero_ne_one, decide_false, Bool.xor_false] at h3
    exact hx h' (h3 ▸ hh) s' (hv.trans h.z)
  have h3 : i = n := by
    by_contra h3
    have h4 := bool_ne (h1 i (by omega) (.inl rfl))
    have h5 := bool_ne (h1 (i - 1) (by omega) (.inr (by omega)))
    rw [h4] at h5
    have h6 : (i - 1) % 2 = 1 ↔ ¬ i % 2 = 1 := by omega
    by_cases h7 : i % 2 = 1 <;> simp [h7, h6] at h5
  subst h3
  refine ⟨rfl, ?_, hs⟩
  have h5 := bool_ne (h1 (i - 1) (by omega) (.inr (by omega)))
  have h6 : (i - 1) % 2 = 1 ↔ ¬ i % 2 = 1 := by omega
  rw [h5]
  by_cases h7 : i % 2 = 1 <;> simp [h7, h6]

theorem Wk.off' {M : Bool → Finset E} (hM : Pr 𝓗 M) {o s x n v e} (h : Wk 𝓗 M o s x n v e)
    (hn : 1 ≤ n) (hx : ∀ h' ∈ M (!o), ∀ s', 𝓗.pt s' h' ≠ x)
    (hmax : ∀ v e, ¬Wk 𝓗 M o s x (n + 1) v e) {o' s' : Bool} {h' : E}
    (hh : h' ∈ M o') (hne : ∀ i < n, h' ≠ e i) {i : ℕ} (hi : i ≤ n) : 𝓗.pt s' h' ≠ v i := by
  intro hv
  obtain ⟨rfl, rfl, rfl⟩ := h.off hM hn hx hh hne hi hv
  have hpar : (s ^^ decide ((i + 1) % 2 = 1)) = !(s ^^ decide (i % 2 = 1)) := by
    have : (i + 1) % 2 = 1 ↔ ¬ i % 2 = 1 := by omega
    by_cases h7 : i % 2 = 1 <;> simp [h7, this]
  have hnew : ∀ m ≤ i, 𝓗.pt (s ^^ decide ((i + 1) % 2 = 1)) h' ≠ v m := by
    intro m hm hv'
    have := (h.off hM hn hx hh hne hm hv').2.2
    rw [hpar] at this
    simp at this
  refine hmax (fun m => if m = i + 1 then 𝓗.pt (s ^^ decide ((i + 1) % 2 = 1)) h' else v m)
    (fun m => if m = i then h' else e m) ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    by_cases h1 : m = i
    · simpa [h1] using hh
    · simpa [h1] using h.m m (by omega)
  · intro m hm
    by_cases h1 : m = i
    · simpa [h1] using hv
    · simpa [h1, show m ≠ i + 1 by omega] using h.p0 m (by omega)
  · intro m hm
    by_cases h1 : m = i
    · simp [h1]
    · simpa [h1] using h.p1 m (by omega)
  · simpa using h.z
  · intro m m' h1 h2 h3
    by_cases h4 : m = i + 1 <;> by_cases h5 : m' = i + 1
    · omega
    · simp only [h4, h5, ite_true, ite_false] at h3
      exact (hnew m' (by omega) h3).elim
    · simp only [h4, h5, ite_true, ite_false] at h3
      exact (hnew m (by omega) h3.symm).elim
    · simp only [h4, h5, ite_false] at h3
      exact h.vi _ _ (by omega) (by omega) h3

theorem decomp [Fintype E] : ∀ (n : ℕ) (M : Bool → Finset E), Pr 𝓗 M →
    #(M false ∪ M true) = n → ∃ Q : Sys 𝓗, (∀ c o h, Q.On c o h → ∃ o, h ∈ M o) ∧
      ∃ N : Finset E, (∀ h ∈ N, ∃ o, h ∈ M o) ∧ IsM 𝓗 N ∧ n ≤ Q.half + #N ∧
      ∃ R : Finset E, (∀ o, ∀ h ∈ M o, h ∈ R ∨ ∃ c o, Q.On c o h) ∧ Q.half + #R ≤ #N := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M hM hcard
  by_cases hcl : ∀ o s h, h ∈ M o → ∃ h' ∈ M (!o), 𝓗.pt s h' = 𝓗.pt s h
  · refine ⟨⟨Empty, inferInstance, fun k => k.elim, M, fun k => k.elim, fun k => k.elim, hM.ml,
      hM.mp, hcl, fun _ _ _ k => k.elim, fun _ _ k => k.elim⟩, ?_, M true, fun h hh => ⟨_, hh⟩, ?_,
      ?_, ∅, fun o h hh => .inr ⟨none, o, hh⟩, ?_⟩
    · rintro (_ | k) o h hh
      · exact ⟨o, hh⟩
      · exact k.elim
    · rintro a ha b hb (h | ⟨s, h⟩)
      · exact (hM.ml _ _ _ _ ha hb h).1
      · exact hM.mp _ _ _ _ ha hb h
    · rw [← hcard]
      refine (card_union_le _ _).trans ?_
      simp [Sys.half]
    · have hc : ∀ o, #(M o) ≤ #(M (!o)) := fun o =>
        card_le_card_of_forall_subsingleton (fun h h' => 𝓗.pt false h' = 𝓗.pt false h)
          (fun h hh => hcl o false h hh)
          (fun h _ a ha b hb => hM.mp _ false _ _ ha.1 hb.1 (ha.2.symm.trans hb.2))
      simpa [Sys.half] using hc false
  · push Not at hcl
    obtain ⟨o, s, h, hh, hx⟩ := hcl
    have hx : ∀ h' ∈ M (!o), ∀ s', 𝓗.pt s' h' ≠ 𝓗.pt s h := by
      intro h' hh' s' he
      by_cases hs : s' = s
      · subst hs; exact hx h' hh' he
      · rw [bool_ne hs] at he; exact 𝓗.ptne _ _ _ he.symm
    let R : ℕ → Prop := fun m => ∃ v e, Wk 𝓗 M o s (𝓗.pt s h) m v e
    have hR1 : R 1 := by
      refine ⟨fun i => if i = 0 then 𝓗.pt s h else 𝓗.pt (!s) h, fun _ => h, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi; obtain rfl : i = 0 := by omega
        simpa using hh
      · intro i hi; obtain rfl : i = 0 := by omega
        simp
      · intro i hi; obtain rfl : i = 0 := by omega
        simp
      · simp
      · intro i i' hi hi' he
        by_cases h1 : i = 0 <;> by_cases h2 : i' = 0
        · omega
        · simp only [h1, h2, ite_true, ite_false] at he; exact (𝓗.ptne _ _ _ he).elim
        · simp only [h1, h2, ite_true, ite_false] at he; exact (𝓗.ptne _ _ _ he.symm).elim
        · omega
    have hRb : ∀ m, R m → m ≤ n := by
      rintro m ⟨v, e, hW⟩
      have := card_le_card_of_injOn (s := range m) (t := M false ∪ M true) e
        (by
          intro i hi
          have := hW.m i (by simpa using hi)
          simp only [coe_union, Set.mem_union, mem_coe]
          generalize (o ^^ decide (i % 2 = 1)) = b at this
          cases b <;> simp [this])
        (by
          intro i hi i' hi' he
          exact hW.ei hM (by simpa using hi) (by simpa using hi') (congrArg 𝓗.lab he))
      rw [card_range] at this; omega
    obtain ⟨m, ⟨v, e, hW⟩, hmax⟩ : ∃ m, R m ∧ ∀ m', R m' → m' ≤ m :=
      ⟨_, Nat.findGreatest_spec (hRb 1 hR1) hR1, fun m' h => Nat.le_findGreatest (hRb m' h) h⟩
    have hm1 := hmax 1 hR1
    have hmax' : ∀ v e, ¬Wk 𝓗 M o s (𝓗.pt s h) (m + 1) v e := fun v e h => by
      have := hmax _ ⟨v, e, h⟩; omega
    set M' : Bool → Finset E := fun o => (M o).filter fun h => ∀ i < m, h ≠ e i with hM'
    have hsub : ∀ {o h}, h ∈ M' o → h ∈ M o ∧ ∀ i < m, h ≠ e i := fun h => mem_filter.1 h
    have hoff : ∀ {o' h'}, h' ∈ M' o' → ∀ s', ∀ i ≤ m, 𝓗.pt s' h' ≠ v i := fun h s' i hi =>
      hW.off' hM hm1 hx hmax' (hsub h).1 (hsub h).2 hi
    have hoffl : ∀ {o' h'}, h' ∈ M' o' → ∀ i < m, 𝓗.lab h' ≠ 𝓗.lab (e i) := fun h i hi he =>
      (hsub h).2 i hi (hM.ml _ _ _ _ (hsub h).1 (hW.m i hi) he).1
    have hP' : Pr 𝓗 M' := ⟨fun _ _ _ _ a b => hM.ml _ _ _ _ (hsub a).1 (hsub b).1,
      fun _ _ _ _ a b => hM.mp _ _ _ _ (hsub a).1 (hsub b).1,
      fun _ _ _ _ a b => hM.ma _ _ _ _ (hsub a).1 (hsub b).1⟩
    have hcov : M false ∪ M true ⊆ (M' false ∪ M' true) ∪ (range m).image e := by
      intro h' hh'
      by_cases h1 : ∀ i < m, h' ≠ e i
      · rcases mem_union.1 hh' with h2 | h2
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨h2, h1⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨h2, h1⟩))
      · push Not at h1
        obtain ⟨i, hi, h1⟩ := h1
        exact mem_union_right _ (mem_image.2 ⟨i, mem_range.2 hi, h1.symm⟩)
    have hc1 := (card_le_card hcov).trans (card_union_le _ _)
    have hc2 : #((range m).image e) ≤ m := card_image_le.trans (by simp)
    have hlt : #(M' false ∪ M' true) < n := by
      rw [← hcard]
      refine card_lt_card ⟨?_, ?_⟩
      · intro h' hh'
        rcases mem_union.1 hh' with h2 | h2
        · exact mem_union_left _ (hsub h2).1
        · exact mem_union_right _ (hsub h2).1
      · intro hss
        have h0 := hW.m 0 (by omega)
        have : e 0 ∈ M false ∪ M true := by
          generalize (o ^^ decide (0 % 2 = 1)) = b at h0
          cases b <;> simp [h0]
        rcases mem_union.1 (hss this) with h2 | h2 <;> exact (hsub h2).2 0 (by omega) rfl
    obtain ⟨Q', hQ', N', hN', hNM, hle, R', hR', hRle⟩ := ih _ hlt M' hP' rfl
    have hQ : ∃ Q : Sys 𝓗, (∀ c o h, Q.On c o h → ∃ o, h ∈ M o) ∧ Q'.half + m / 2 = Q.half ∧
        (∀ c o h, Q'.On c o h → ∃ c o, Q.On c o h) ∧
        ∀ i < 2 * (m / 2), ∃ c o, Q.On c o (e i) := by
      by_cases hm2 : m / 2 = 0
      · refine ⟨Q', fun c o h hh => ?_, by omega, fun c o h hh => ⟨c, o, hh⟩, by omega⟩
        obtain ⟨o, h1⟩ := hQ' c o h hh
        exact ⟨o, (hsub h1).1⟩
      · let K : Path 𝓗 := ⟨m / 2, by omega, s, v, e, fun i hi => hW.p0 i (by omega),
          fun i hi => hW.p1 i (by omega), fun i i' hi hi' => hW.vi i i' (by omega) (by omega),
          fun i i' hi hi' => hW.ei hM (by omega) (by omega)⟩
        have a1 : ∀ i ≤ 2 * K.j, Q'.Fr (K.v i) := by
          rintro i hi c o ⟨h', h1, h2⟩
          obtain ⟨o', h3⟩ := hQ' _ _ _ h1
          have hi : i ≤ m := by simp only [K] at hi; omega
          rcases h2 with h2 | ⟨s', h2⟩
          · obtain ⟨n', hn', h4⟩ := K.v_pt (m := i) (by assumption)
            exact 𝓗.hlp _ _ _ (h2.trans h4.symm)
          · exact hoff h3 s' i hi h2
        have a2 : ∀ i < 2 * K.j, Q'.Fr (𝓗.lab (K.e i)) := by
          rintro i hi c o ⟨h', h1, h2⟩
          obtain ⟨o', h3⟩ := hQ' _ _ _ h1
          have hi : i < m := by simp only [K] at hi; omega
          rcases h2 with h2 | ⟨s', h2⟩
          · exact hoffl h3 i hi h2
          · exact 𝓗.hlp _ _ _ h2.symm
        refine ⟨Q'.add K a1 a2, ?_, by rw [Sys.add_half], ?_,
          fun i hi => ⟨some none, _, i, hi, rfl, rfl⟩⟩
        rintro (_ | _ | k) o h hh
        · obtain ⟨o, h1⟩ := hQ' none o h hh
          exact ⟨o, (hsub h1).1⟩
        · obtain ⟨i, hi, rfl, -⟩ := hh
          exact ⟨_, hW.m i (by simp only [Sys.add, Option.elim, K] at hi; omega)⟩
        · obtain ⟨o, h1⟩ := hQ' (some k) o h hh
          exact ⟨o, (hsub h1).1⟩
        · rintro (_ | k) o h hh
          exacts [⟨none, o, hh⟩, ⟨some (some k), o, hh⟩]
    obtain ⟨Q, hQ1, hQ2, hQ3, hQ4⟩ := hQ
    have hz : ∀ i ∈ range ((m + 1) / 2), e (2 * i) ∈ M o := by
      intro i hi
      have := hW.m (2 * i) (by have := mem_range.1 hi; omega)
      simpa using this
    have c1 : #((range ((m + 1) / 2)).image fun i => e (2 * i)) = (m + 1) / 2 := by
      rw [card_image_of_injOn, card_range]
      intro i hi i' hi' h
      simp only [coe_range, Set.mem_Iio] at hi hi'
      have := hW.ei hM (i := 2 * i) (i' := 2 * i') (by omega) (by omega) (congrArg 𝓗.lab h)
      omega
    have c2 : Disjoint N' ((range ((m + 1) / 2)).image fun i => e (2 * i)) := by
      refine disjoint_left.2 fun a ha hb => ?_
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
      obtain ⟨o', h2⟩ := hN' _ ha
      exact (hsub h2).2 (2 * i) (by have := mem_range.1 hi; omega) rfl
    refine ⟨Q, hQ1, N' ∪ (range ((m + 1) / 2)).image fun i => e (2 * i), ?_, ?_, ?_,
      R' ∪ (Finset.Ico (2 * (m / 2)) m).image e, ?_, ?_⟩
    · intro h' hh'
      rcases mem_union.1 hh' with h1 | h1
      · obtain ⟨o, h2⟩ := hN' h' h1
        exact ⟨o, (hsub h2).1⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 h1
        exact ⟨o, hz i hi⟩
    · have key : ∀ a ∈ N', ∀ i ∈ range ((m + 1) / 2), ¬𝓗.Meet a (e (2 * i)) := by
        rintro a ha i hi (h1 | ⟨s', h1⟩)
        · obtain ⟨o', h2⟩ := hN' a ha
          exact hoffl h2 _ (by have := mem_range.1 hi; omega) h1
        · obtain ⟨o', h2⟩ := hN' a ha
          have hi := mem_range.1 hi
          by_cases hs : s' = (s ^^ decide ((2 * i) % 2 = 1))
          · exact hoff h2 s' (2 * i) (by omega) (by rw [h1, hs]; exact hW.p0 _ (by omega))
          · refine hoff h2 s' (2 * i + 1) (by omega) ?_
            rw [h1, bool_ne hs, ← hW.p1 _ (by omega)]
            congr 1
            have : (2 * i + 1) % 2 = 1 := by omega
            simp [this]
      intro a ha b hb hab
      rcases mem_union.1 ha with h1 | h1 <;> rcases mem_union.1 hb with h2 | h2
      · exact hNM a h1 b h2 hab
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 h2
        exact (key a h1 i hi hab).elim
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 h1
        exact (key b h2 i hi hab.symm).elim
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 h1
        obtain ⟨i', hi', rfl⟩ := mem_image.1 h2
        rcases hab with h | ⟨s', h⟩
        · exact (hM.ml _ _ _ _ (hz i hi) (hz i' hi') h).1
        · exact hM.mp _ _ _ _ (hz i hi) (hz i' hi') h
    · rw [card_union_of_disjoint c2, c1]
      omega
    · intro o' h' hh'
      by_cases h1 : ∀ i < m, h' ≠ e i
      · rcases hR' o' h' (mem_filter.2 ⟨hh', h1⟩) with h2 | ⟨c, o, h2⟩
        · exact .inl (mem_union_left _ h2)
        · exact .inr (hQ3 _ _ _ h2)
      · push Not at h1
        obtain ⟨i, hi, rfl⟩ := h1
        by_cases h2 : i < 2 * (m / 2)
        · exact .inr (hQ4 i h2)
        · exact .inl (mem_union_right _ (mem_image_of_mem _ (Finset.mem_Ico.2 ⟨by omega, hi⟩)))
    · rw [card_union_of_disjoint c2, c1]
      have h1 := card_union_le R' ((Finset.Ico (2 * (m / 2)) m).image e)
      have h2 : #((Finset.Ico (2 * (m / 2)) m).image e) ≤ m - 2 * (m / 2) :=
        card_image_le.trans (by simp)
      omega

noncomputable def cov (𝓗 : Hyp E V) (M : Bool → Finset E) : Finset V :=
  univ.biUnion fun o => univ.biUnion fun s => (M o).image (𝓗.pt s)

theorem mem_cov {M : Bool → Finset E} {x : V} : x ∈ cov 𝓗 M ↔ ∃ o s, ∃ m ∈ M o, 𝓗.pt s m = x := by
  simp only [cov, mem_biUnion, mem_univ, true_and, mem_image]

structure Mx (𝓗 : Hyp E V) (M : Bool → Finset E) : Prop where
  p : Pr 𝓗 M
  m : ∀ M', Pr 𝓗 M' → #(M false) + #(M true) ≤ #(M' false) + #(M' true) → #(cov 𝓗 M') ≤ #(cov 𝓗 M)

noncomputable def rp (M : Bool → Finset E) (o : Bool) (e h : E) (o' : Bool) : Finset E :=
  if o' = o then insert h ((M o).erase e) else M o'

theorem mem_rp {M : Bool → Finset E} {o o' : Bool} {e h m : E} (hm : m ∈ rp M o e h o') :
    (m = h ∧ o' = o) ∨ m ∈ M o' ∧ (o' = o → m ≠ e) := by
  unfold rp at hm
  by_cases ho : o' = o
  · subst ho
    rw [ite_eq_left rfl] at hm
    rcases mem_insert.1 hm with h1 | h1
    · exact .inl ⟨h1, rfl⟩
    · exact .inr ⟨mem_of_mem_erase h1, fun _ => ne_of_mem_erase h1⟩
  · rw [ite_eq_right ho] at hm
    exact .inr ⟨hm, fun h => (ho h).elim⟩

theorem rp_new {M : Bool → Finset E} {o : Bool} {e h : E} : h ∈ rp M o e h o := by
  unfold rp; rw [ite_eq_left rfl]; exact mem_insert_self _ _

theorem rp_old {M : Bool → Finset E} {o o' : Bool} {e h m : E} (hm : m ∈ M o') (hne : m ≠ e) :
    m ∈ rp M o e h o' := by
  unfold rp
  by_cases ho : o' = o
  · subst ho; rw [ite_eq_left rfl]; exact mem_insert_of_mem (mem_erase.2 ⟨hne, hm⟩)
  · rwa [ite_eq_right ho]

theorem rp_card {M : Bool → Finset E} {o : Bool} {e h : E} (he : e ∈ M o)
    (hh : h ∉ (M o).erase e) :
    #(rp M o e h false) + #(rp M o e h true) = #(M false) + #(M true) := by
  have h1 : #(rp M o e h o) = #(M o) := by
    unfold rp; rw [ite_eq_left rfl, card_insert_of_notMem hh, card_erase_of_mem he]
    have := card_pos.2 ⟨e, he⟩
    omega
  have h2 : ∀ o', o' ≠ o → rp M o e h o' = M o' := fun o' h' => ite_eq_right h'
  cases o
  · rw [h1, h2 true (by simp)]
  · rw [h1, h2 false (by simp)]

theorem rp_Pr {M : Bool → Finset E} (hM : Pr 𝓗 M) {o : Bool} {e h : E} (he : e ∈ M o)
    (hl : 𝓗.lab h = 𝓗.lab e) (hp : ∀ m ∈ M o, m ≠ e → ∀ s, 𝓗.pt s m ≠ 𝓗.pt s h)
    (ha : ∀ o', ∀ m ∈ M o', m ≠ e → ¬∀ s, 𝓗.pt s m = 𝓗.pt s h) :
    Pr 𝓗 (rp M o e h) ∧ h ∉ (M o).erase e := by
  have key : ∀ o' m, m ∈ rp M o e h o' → (m = h ∧ o' = o) ∨ m ∈ M o' ∧ m ≠ e := by
    intro o' m hm
    rcases mem_rp hm with h1 | ⟨h1, h2⟩
    · exact .inl h1
    · refine .inr ⟨h1, fun h3 => ?_⟩
      subst h3
      exact h2 (hM.ml _ _ _ _ h1 he rfl).2 rfl
  refine ⟨⟨?_, ?_, ?_⟩, fun hh => ?_⟩
  · intro o₁ o₂ a b ha' hb' h1
    rcases key _ _ ha' with ⟨rfl, rfl⟩ | ⟨h2, h3⟩ <;> rcases key _ _ hb' with ⟨rfl, rfl⟩ | ⟨h4, h5⟩
    · exact ⟨rfl, rfl⟩
    · exact (h5 (hM.ml _ _ _ _ h4 he (h1.symm.trans hl)).1).elim
    · exact (h3 (hM.ml _ _ _ _ h2 he (h1.trans hl)).1).elim
    · exact hM.ml _ _ _ _ h2 h4 h1
  · intro o₁ s a b ha' hb' h1
    rcases key _ _ ha' with ⟨rfl, rfl⟩ | ⟨h2, h3⟩ <;> rcases key _ _ hb' with ⟨rfl, h6⟩ | ⟨h4, h5⟩
    · rfl
    · exact (hp b h4 h5 s h1.symm).elim
    · subst h6; exact (hp a h2 h3 s h1).elim
    · exact hM.mp _ _ _ _ h2 h4 h1
  · intro o₁ o₂ a b ha' hb' h1
    rcases key _ _ ha' with ⟨rfl, rfl⟩ | ⟨h2, h3⟩ <;> rcases key _ _ hb' with ⟨rfl, h6⟩ | ⟨h4, h5⟩
    · rfl
    · exact (ha _ b h4 h5 fun s => (h1 s).symm).elim
    · exact (ha _ a h2 h3 h1).elim
    · exact hM.ma _ _ _ _ h2 h4 h1
  · exact hp h (mem_of_mem_erase hh) (ne_of_mem_erase hh) true rfl

theorem Mx.no {M M' : Bool → Finset E} (hM : Mx 𝓗 M) (h1 : Pr 𝓗 M')
    (h2 : #(M' false) + #(M' true) = #(M false) + #(M true))
    (h3 : ∀ o, ∀ m ∈ M o, ∀ s, 𝓗.pt s m ∈ cov 𝓗 M') {x : V} (hx : x ∈ cov 𝓗 M') : x ∈ cov 𝓗 M := by
  have h4 : cov 𝓗 M ⊆ cov 𝓗 M' := by
    intro y hy
    obtain ⟨o, s, m, hm, rfl⟩ := mem_cov.1 hy
    exact h3 o m hm s
  rw [eq_of_subset_of_card_le h4 (hM.m M' h1 (by omega))]
  exact hx

theorem exists_Mx [Fintype E] (M₀ : Bool → Finset E) (h₀ : Pr 𝓗 M₀) :
    ∃ M, Mx 𝓗 M ∧ #(M₀ false) + #(M₀ true) ≤ #(M false) + #(M true) := by
  set N := #((univ : Finset E).image (𝓗.pt false) ∪ univ.image (𝓗.pt true)) with hN
  have hb : ∀ M, #(cov 𝓗 M) ≤ N := by
    intro M
    refine card_le_card fun x hx => ?_
    obtain ⟨o, s, m, -, rfl⟩ := mem_cov.1 hx
    cases s
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  obtain ⟨M, hM, hmax⟩ := exists_max_image (univ.filter (Pr 𝓗))
    (fun M => (#(M false) + #(M true)) * (N + 1) + #(cov 𝓗 M)) ⟨M₀, by simpa using h₀⟩
  have hM := (mem_filter.1 hM).2
  have key : ∀ M', Pr 𝓗 M' → #(M' false) + #(M' true) ≤ #(M false) + #(M true) := by
    intro M' h'
    by_contra hlt
    have h1 := hmax M' (by simpa using h')
    have h2 := Nat.mul_le_mul_right (N + 1) (not_le.1 hlt)
    have h3 := hb M
    rw [Nat.succ_mul] at h2
    omega
  refine ⟨M, ⟨hM, fun M' h' hle => ?_⟩, key _ h₀⟩
  have h1 := hmax M' (by simpa using h')
  have h2 := key M' h'
  rw [le_antisymm h2 hle] at h1
  omega

theorem half_le [Fintype E] {ν : ℕ} (hν : ∀ A, IsM 𝓗 A → #A ≤ ν) (Q : Sys 𝓗) : Q.half ≤ ν := by
  rw [← Q.sel_card fun _ => true]; exact hν _ (Q.sel_isM _)

theorem exists_sys [Fintype E] {ν τ : ℕ} (hν : ∀ A, IsM 𝓗 A → #A ≤ ν) (M₀ : Bool → Finset E)
    (hM₀ : Pr 𝓗 M₀) (hτ : τ ≤ #(M₀ false) + #(M₀ true)) :
    ∃ (Q : Sys 𝓗) (M : Bool → Finset E) (R : Finset E), τ ≤ Q.half + ν ∧ Mx 𝓗 M ∧
      (∀ c o h, Q.On c o h → ∃ o, h ∈ M o) ∧ (∀ o, ∀ h ∈ M o, h ∈ R ∨ ∃ c o, Q.On c o h) ∧
      #R ≤ ν - Q.half := by
  obtain ⟨M, hM, h1⟩ := exists_Mx M₀ hM₀
  obtain ⟨Q, h2, N, -, h4, h5, R, h6, h7⟩ := decomp _ M hM.p rfl
  have h3 : #(M false ∪ M true) = #(M false) + #(M true) := by
    refine card_union_of_disjoint (disjoint_left.2 fun a ha hb => ?_)
    exact absurd (hM.p.ml _ _ _ _ ha hb rfl).2 (by simp)
  have h8 := hν N h4
  have h9 := half_le hν Q
  exact ⟨Q, M, R, by omega, hM, h2, h6, by omega⟩

end Erdos167.WeightedFourColorableStability

end

section

open scoped Classical

set_option linter.unusedSectionVars false

namespace Erdos167.WeightedFourColorableStability

variable {E V : Type*} [Fintype E] {𝓗 : Hyp E V}

namespace Sys

noncomputable def blk (Q : Sys 𝓗) (σ : Option Q.ι → Bool) (A : Finset E) : Finset E :=
  univ.filter fun m => (∃ c, Q.On c (σ c) m) ∧ ∃ a ∈ A, 𝓗.Meet a m

theorem mem_blk {Q : Sys 𝓗} {σ : Option Q.ι → Bool} {A : Finset E} {m : E} :
    m ∈ Q.blk σ A ↔ (∃ c, Q.On c (σ c) m) ∧ ∃ a ∈ A, 𝓗.Meet a m := by simp [blk]

noncomputable def dom (Q : Sys 𝓗) (A : Finset E) : Finset (Option Q.ι) :=
  univ.filter fun c => ∃ a ∈ A, ∃ o m, Q.On c o m ∧ 𝓗.Meet a m

theorem dom_card (Q : Sys 𝓗) (A : Finset E) : #(Q.dom A) ≤ #A * 3 := by
  have : #(A ×ˢ (univ : Finset (Option Bool))) = #A * 3 := by
    rw [card_product]; rfl
  rw [← this]
  refine card_le_card_of_forall_subsingleton
    (fun c x => ∃ o, Q.Tch (x.2.elim (𝓗.lab x.1) fun s => 𝓗.pt s x.1) c o) ?_ ?_
  · intro c hc
    obtain ⟨-, a, ha, o, m, h1, h2⟩ := mem_filter.1 hc
    rcases Tch_of_meet h1 h2 false with h | h | h
    · exact ⟨(a, none), mem_product.2 ⟨ha, mem_univ _⟩, o, h⟩
    · exact ⟨(a, some false), mem_product.2 ⟨ha, mem_univ _⟩, o, h⟩
    · exact ⟨(a, some true), mem_product.2 ⟨ha, mem_univ _⟩, o, h⟩
  · rintro x - c ⟨-, o, h⟩ c' ⟨-, o', h'⟩
    exact Tch_comp h h'

theorem agree_card (Q : Sys 𝓗) (D : Finset (Option Q.ι)) (σ₀ : Option Q.ι → Bool) {t : ℕ}
    (hD : #D ≤ 3 * t) : #(univ : Finset (Option Q.ι → Bool)) ≤
      #(univ.filter fun σ : Option Q.ι → Bool => ∀ c ∈ D, σ c = σ₀ c) * 8 ^ t := by
  have h1 : #(univ : Finset (D → Bool)) ≤ 8 ^ t := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) hD
  refine le_trans ?_ (Nat.mul_le_mul_left _ h1)
  rw [← card_product]
  refine card_le_card_of_injOn (fun σ => (fun c => if c ∈ D then σ₀ c else σ c, fun d => σ d)) ?_ ?_
  · intro σ _
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, and_true]
    intro c hc
    simp [hc]
  · intro σ _ σ' _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    funext c
    by_cases hc : c ∈ D
    · exact congrFun h2 ⟨c, hc⟩
    · simpa [hc] using congrFun h1 c

structure Gn (Q : Sys 𝓗) (t : ℕ) (A : Finset E) : Prop where
  m : IsM 𝓗 A
  t : #A ≤ t
  g : ∃ σ, #(Q.blk σ A) < #A

theorem fam_le (Q : Sys 𝓗) {ν : ℕ} (hν : ∀ A, IsM 𝓗 A → #A ≤ ν) (F : Finset (Finset E))
    (σ : Option Q.ι → Bool) (hF : ∀ A ∈ F, IsM 𝓗 A ∧ #(Q.blk σ A) < #A)
    (hd : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∀ a ∈ A, ∀ b ∈ B, ¬𝓗.Meet a b) : Q.half + #F ≤ ν := by
  set U := F.biUnion id with hU
  have hUm : ∀ a, a ∈ U ↔ ∃ A ∈ F, a ∈ A := by intro a; simp [hU]
  have hUM : IsM 𝓗 U := by
    intro a ha b hb hab
    obtain ⟨A, hA, ha⟩ := (hUm a).1 ha
    obtain ⟨B, hB, hb⟩ := (hUm b).1 hb
    by_cases h : A = B
    · subst h; exact (hF A hA).1 a ha b hb hab
    · exact (hd A hA B hB h a ha b hb hab).elim
  have hUc : #U = ∑ A ∈ F, #A := by
    rw [hU, card_biUnion]
    · rfl
    · intro A hA B hB h
      exact disjoint_left.2 fun a ha hb => hd A hA B hB h a ha a hb (Hyp.Meet.self _)
  have h1 : ∑ A ∈ F, #(Q.blk σ A) + #F ≤ #U := by
    rw [hUc, card_eq_sum_ones, ← sum_add_distrib]
    exact sum_le_sum fun A hA => (hF A hA).2
  set R := (Q.sel σ).filter fun m => ∀ a ∈ U, ¬𝓗.Meet a m with hR
  have h2 : Q.half ≤ #R + ∑ A ∈ F, #(Q.blk σ A) := by
    rw [← Q.sel_card σ]
    refine (card_le_card (t := R ∪ F.biUnion fun A => Q.blk σ A) ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    intro m hm
    by_cases h : ∀ a ∈ U, ¬𝓗.Meet a m
    · exact mem_union_left _ (mem_filter.2 ⟨hm, h⟩)
    · push Not at h
      obtain ⟨a, ha, h⟩ := h
      obtain ⟨A, hA, ha⟩ := (hUm a).1 ha
      exact mem_union_right _ (mem_biUnion.2 ⟨A, hA, mem_blk.2 ⟨mem_sel.1 hm, a, ha, h⟩⟩)
  have h3 : #(R ∪ U) = #R + #U := card_union_of_disjoint
    (disjoint_left.2 fun a ha hb => (mem_filter.1 ha).2 a hb (Hyp.Meet.self _))
  have h4 := hν (R ∪ U) (by
    intro a ha b hb hab
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact Q.sel_isM σ a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 hab
    · exact ((mem_filter.1 ha).2 b hb hab.symm).elim
    · exact ((mem_filter.1 hb).2 a ha hab).elim
    · exact hUM a ha b hb hab)
  omega

structure Fits (Q : Sys 𝓗) (M : Bool → Finset E) (Z : Finset V) : Prop where
  m : Mx 𝓗 M
  on : ∀ c o h, Q.On c o h → ∃ o, h ∈ M o
  out : ∀ o, ∀ h ∈ M o, (∃ c o, Q.On c o h) ∨ ∀ x, 𝓗.In x h → x ∈ Z

theorem Fits.on_of {Q : Sys 𝓗} {M : Bool → Finset E} {Z : Finset V} (F : Q.Fits M Z) {h m : E}
    {o s : Bool} (hh : 𝓗.Av Z h) (hm : m ∈ M o) (he : 𝓗.pt s m = 𝓗.pt s h) :
    ∃ c o', Q.On c o' m := by
  rcases F.out o m hm with h1 | h1
  · exact h1
  · exact (hh _ (𝓗.in_pt s h) (he ▸ h1 _ (𝓗.in_pt s m))).elim

theorem Fits.fr {Q : Sys 𝓗} {M : Bool → Finset E} {Z : Finset V} (F : Q.Fits M Z) {h m : E}
    {o s s' : Bool} (hh : 𝓗.Av Z h) (hf : Q.Fr (𝓗.pt s h)) (hm : m ∈ M o) :
    𝓗.pt s' m ≠ 𝓗.pt s h := by
  intro he
  obtain rfl := pt_cls he
  obtain ⟨c, o', h1⟩ := F.on_of hh hm he
  exact hf c o' ⟨m, h1, .inr ⟨_, he⟩⟩

theorem Fits.not_cov {Q : Sys 𝓗} {M : Bool → Finset E} {Z : Finset V} (F : Q.Fits M Z) {h : E}
    {s : Bool} (hh : 𝓗.Av Z h) (hf : Q.Fr (𝓗.pt s h)) : 𝓗.pt s h ∉ cov 𝓗 M := by
  intro hc
  obtain ⟨o, s', m, hm, he⟩ := mem_cov.1 hc
  exact F.fr hh hf hm he

theorem Fits.other {Q : Sys 𝓗} {M : Bool → Finset E} {Z : Finset V} (F : Q.Fits M Z) {x : V}
    (hJ : Q.J x) (e : E) : ∃ o, ∃ m ∈ M o, m ≠ e ∧ 𝓗.In x m := by
  obtain ⟨c, ⟨a, h1, h2⟩, b, h3, h4⟩ := hJ
  by_cases h : a = e
  · obtain ⟨o, h5⟩ := F.on _ _ _ h3
    refine ⟨o, b, h5, fun h6 => ?_, h4⟩
    subst h
    exact absurd (On_uniq h1 (h6 ▸ h3)).2 (by simp)
  · obtain ⟨o, h5⟩ := F.on _ _ _ h1
    exact ⟨o, a, h5, h, h2⟩

theorem cov_rp {M : Bool → Finset E} {e h : E} {o : Bool} {x : V}
    (hx : (∃ o, ∃ m ∈ M o, m ≠ e ∧ ∃ s, 𝓗.pt s m = x) ∨ ∃ s, 𝓗.pt s h = x) :
    x ∈ cov 𝓗 (rp M o e h) := by
  rcases hx with ⟨o', m, h1, h2, s, h3⟩ | ⟨s, h3⟩
  · exact mem_cov.2 ⟨o', s, m, rp_old h1 h2, h3⟩
  · exact mem_cov.2 ⟨o, s, h, rp_new, h3⟩

theorem In_pt {x : V} {f m : E} {s : Bool} (h : 𝓗.pt s f = x) (h' : 𝓗.In x m) :
    𝓗.pt s m = x := by
  subst h
  rcases h' with h' | ⟨s', h'⟩
  · exact (𝓗.hlp _ _ _ h').elim
  · obtain rfl := pt_cls h'; exact h'

theorem Fits.one {Q : Sys 𝓗} {M : Bool → Finset E} {Z : Finset V} (F : Q.Fits M Z) {e h : E}
    {o s : Bool} (he : e ∈ M o) (hh : 𝓗.Av Z h) (hl : 𝓗.lab h = 𝓗.lab e)
    (hf : Q.Fr (𝓗.pt (!s) h)) (hp : ∀ m ∈ M o, m ≠ e → 𝓗.pt s m ≠ 𝓗.pt s h)
    (hc : ∀ s', Q.J (𝓗.pt s' e) ∨ 𝓗.pt s' h = 𝓗.pt s' e) : False := by
  have hw : ∀ o' m, m ∈ M o' → ∀ s', 𝓗.pt s' m ≠ 𝓗.pt (!s) h := fun o' m hm s' => F.fr hh hf hm
  obtain ⟨h1, h2⟩ := rp_Pr F.m.p he hl (fun m hm hne s' => by
    by_cases hs : s' = s
    · subst hs; exact hp m hm hne
    · rw [bool_ne hs]; exact hw o m hm _) (fun o' m hm _ h' => hw o' m hm _ (h' (!s)))
  refine F.not_cov hh hf (F.m.no h1 (rp_card he h2) ?_ (mem_cov.2 ⟨o, !s, h, rp_new, rfl⟩))
  intro o' m hm s'
  by_cases hme : m = e
  · subst hme
    rcases hc s' with h3 | h3
    · obtain ⟨o₂, m', h4, h5, h6⟩ := F.other h3 m
      exact cov_rp (.inl ⟨o₂, m', h4, h5, s', In_pt rfl h6⟩)
    · exact cov_rp (.inr ⟨s', h3⟩)
  · exact cov_rp (.inl ⟨o', m, hm, hme, s', rfl⟩)

theorem Fits.alt {Q : Sys 𝓗} {M : Bool → Finset E} {Z : Finset V} (F : Q.Fits M Z) {k : Q.ι}
    {K : Path 𝓗} {β : Bool} (hK : Q.Vw k K β) :
    ∃ o, ∀ n < 2 * K.j, K.e n ∈ M (o ^^ decide (n % 2 = 1)) := by
  obtain ⟨o, ho⟩ := F.on _ _ _ (hK.on (n := 0) (by have := K.hj; omega))
  refine ⟨o, fun n => ?_⟩
  induction n with
  | zero => intro _; simpa using ho
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    obtain ⟨o', h2⟩ := F.on _ _ _ (hK.on hn)
    have h3 : o' ≠ (o ^^ decide (n % 2 = 1)) := by
      intro h
      have h4 := F.m.p.mp _ (!K.c n) _ _ (h ▸ h2) h1 (by
        rw [K.pt1 (by omega), ← K.c_succ, K.pt0 hn])
      have := K.li _ _ hn (by omega) (congrArg 𝓗.lab h4)
      omega
    have h5 : (o ^^ decide ((n + 1) % 2 = 1)) = o' := by
      rw [bool_ne h3]
      have : (n + 1) % 2 = 1 ↔ ¬ n % 2 = 1 := by omega
      by_cases h7 : n % 2 = 1 <;> simp [h7, this]
    rw [h5]; exact h2

theorem Fits.end0 {Q : Sys 𝓗} {M : Bool → Finset E} {Z : Finset V} (F : Q.Fits M Z) {k : Q.ι}
    {K : Path 𝓗} {β : Bool} (hK : Q.Vw k K β) {h m : E} {o : Bool} (hh : 𝓗.Av Z h)
    (h0 : 𝓗.pt K.s h = K.v 0) (hm : m ∈ M o) (he : 𝓗.pt K.s m = 𝓗.pt K.s h) : m = K.e 0 := by
  have hj := K.hj
  obtain ⟨c, o', h1⟩ := F.on_of hh hm he
  have h2 : Q.Tch (K.v 0) c o' := ⟨m, h1, .inr ⟨_, he.trans h0⟩⟩
  obtain rfl := hK.comp_v (by omega) h2
  obtain ⟨n, hn, rfl, -⟩ := (hK.2 _ _).1 h1
  have h3 : K.v 0 = K.v n ∨ K.v 0 = K.v (n + 1) := by
    rcases (K.in_e hn (K.v 0)).1 (.inr ⟨_, he.trans h0⟩) with h | h
    · exact (K.v_ne_lab (by omega) _ h.symm).elim
    · exact h
  rcases h3 with h3 | h3
  · have := K.vi _ _ (by omega) (by omega) h3
    rw [← this]
  · have := K.vi _ _ (by omega) (by omega) h3
    omega

theorem Fits.split {Q : Sys 𝓗} {M : Bool → Finset E} {Z : Finset V} (F : Q.Fits M Z) (k : Q.ι)
    (K : Path 𝓗) (β : Bool) (hK : Q.Vw k K β) (h : E) (i : ℕ) (hh : 𝓗.Av Z h)
    (h0 : 𝓗.pt K.s h = K.v 0) (hf : Q.Fr (𝓗.pt (!K.s) h)) (hl : 𝓗.lab h = 𝓗.lab (K.e i))
    (h1 : i % 2 = 1) (h2 : i < 2 * K.j) : i = 2 * K.j - 1 := by
  by_contra hne
  obtain ⟨o, ho⟩ := F.alt hK
  refine F.one (s := K.s) (ho i h2) hh hl hf ?_ ?_
  · intro m hm _ he
    have h3 := F.end0 hK hh h0 hm he
    subst h3
    have h4 := (F.m.p.ml _ _ _ _ hm (ho 0 (by omega)) rfl).2
    simp [h1] at h4
  · intro s'
    obtain ⟨m, a, b, c⟩ := K.pt_mem h2 s'
    exact .inl (c ▸ (hK.J_iff a).2 (by omega))

theorem Fits.swap2 {Q : Sys 𝓗} {M : Bool → Finset E} {Z : Finset V} (F : Q.Fits M Z) (k : Q.ι)
    (K : Path 𝓗) (β : Bool) (hK : Q.Vw k K β) (hj : 2 ≤ K.j) (g g' : E) (hg : 𝓗.Av Z g)
    (hg' : 𝓗.Av Z g') (h0 : 𝓗.pt K.s g = K.v 0) (hl : 𝓗.lab g = 𝓗.lab (K.e (2 * K.j - 1)))
    (h0' : 𝓗.pt K.s g' = K.v (2 * K.j)) (hl' : 𝓗.lab g' = 𝓗.lab (K.e 0))
    (hw : 𝓗.pt (!K.s) g' = 𝓗.pt (!K.s) g) : ¬Q.Fr (𝓗.pt (!K.s) g) := by
  intro hf
  obtain ⟨o, ho⟩ := F.alt hK
  have e1 := ho (2 * K.j - 1) (by omega)
  have e0 := ho 0 (by omega)
  rw [show (o ^^ decide ((2 * K.j - 1) % 2 = 1)) = !o by
    have : (2 * K.j - 1) % 2 = 1 := by omega
    simp [this]] at e1
  rw [show (o ^^ decide (0 % 2 = 1)) = o by simp] at e0
  have hv : K.v 0 ≠ K.v (2 * K.j) := fun h => by
    have := K.vi _ _ (by omega) (by omega) h; omega
  have hee : K.e 0 ≠ K.e (2 * K.j - 1) := fun h => by
    have := K.li _ _ (by omega) (by omega) (congrArg 𝓗.lab h); omega
  have hfr : ∀ o' m, m ∈ M o' → ∀ s', 𝓗.pt s' m ≠ 𝓗.pt (!K.s) g := fun o' m hm s' => F.fr hg hf hm
  obtain ⟨p1, p2⟩ := rp_Pr F.m.p e1 hl (fun m hm hne s' => by
    by_cases hs : s' = K.s
    · subst hs
      intro h
      have h3 := F.end0 hK hg h0 hm h
      subst h3
      have h4 := (F.m.p.ml _ _ _ _ hm e0 rfl).2
      simp at h4
    · rw [bool_ne hs]; exact hfr _ m hm _) (fun o' m hm _ h' => hfr o' m hm _ (h' (!K.s)))
  have hgg : g ≠ K.e 0 := by
    intro h
    exact hfr _ _ e0 _ (congrArg (𝓗.pt (!K.s)) h).symm
  have hKr : K.rev.s = K.s := rfl
  have e2 : K.e 0 ∈ rp M (!o) (K.e (2 * K.j - 1)) g o := rp_old e0 hee
  have hend : ∀ o' m, m ∈ M o' → 𝓗.pt K.s m = 𝓗.pt K.s g' → m = K.e (2 * K.j - 1) := by
    intro o' m hm h
    have := F.end0 hK.rev hg' (by simpa [Path.rev] using h0') hm h
    simpa [Path.rev] using this
  obtain ⟨q1, q2⟩ := rp_Pr p1 e2 hl' (fun m hm hne s' => by
    rcases mem_rp hm with ⟨-, h⟩ | ⟨hm, -⟩
    · simp at h
    by_cases hs : s' = K.s
    · subst hs
      intro h
      have h3 := hend _ m hm h
      subst h3
      have h4 := (F.m.p.ml _ _ _ _ hm e1 rfl).2
      simp at h4
    · rw [bool_ne hs, hw]; exact hfr _ m hm _) (fun o' m hm hne h' => by
      rcases mem_rp hm with ⟨rfl, -⟩ | ⟨hm, -⟩
      · exact hv (h0.symm.trans ((h' K.s).trans h0'))
      · exact hfr _ m hm _ ((h' (!K.s)).trans hw))
  refine F.not_cov hg hf (F.m.no q1 ((rp_card e2 q2).trans (rp_card e1 p2)) ?_
    (mem_cov.2 ⟨o, !K.s, g', rp_new, hw⟩))
  have big : ∀ o' m, m ∈ M o' → m ≠ K.e 0 → m ≠ K.e (2 * K.j - 1) → ∀ s', 𝓗.pt s' m ∈
      cov 𝓗 (rp (rp M (!o) (K.e (2 * K.j - 1)) g) o (K.e 0) g') := fun o' m hm h1 h2 s' =>
    cov_rp (.inl ⟨o', m, rp_old hm h2, h1, s', rfl⟩)
  have hvc : ∀ n ≤ 2 * K.j, K.v n ∈ cov 𝓗 (rp (rp M (!o) (K.e (2 * K.j - 1)) g) o (K.e 0) g') := by
    intro n hn
    by_cases h1 : n = 0
    · subst h1
      exact cov_rp (.inl ⟨!o, g, rp_new, hgg, _, h0⟩)
    by_cases h2 : n = 2 * K.j
    · subst h2
      exact cov_rp (.inr ⟨_, h0'⟩)
    by_cases h3 : n = 1
    · subst h3
      rw [← K.pt0 (n := 1) (by omega)]
      refine big _ _ (ho 1 (by omega)) ?_ ?_ _
      · intro h; have := K.li _ _ (by omega) (by omega) (congrArg 𝓗.lab h); omega
      · intro h; have := K.li _ _ (by omega) (by omega) (congrArg 𝓗.lab h); omega
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [← K.pt1 (n := n) (by omega)]
      refine big _ _ (ho n (by omega)) ?_ ?_ _
      · intro h; have := K.li _ _ (by omega) (by omega) (congrArg 𝓗.lab h); omega
      · intro h; have := K.li _ _ (by omega) (by omega) (congrArg 𝓗.lab h); omega
  intro o' m hm s'
  by_cases h1 : m = K.e 0
  · subst h1
    obtain ⟨n, a, -, b⟩ := K.pt_mem (n := 0) (by omega) s'
    rw [b]; exact hvc n a
  by_cases h2 : m = K.e (2 * K.j - 1)
  · subst h2
    obtain ⟨n, a, -, b⟩ := K.pt_mem (n := 2 * K.j - 1) (by omega) s'
    rw [b]; exact hvc n a
  exact big o' m hm h1 h2 s'

theorem exists_ctx (Q : Sys 𝓗) (M : Bool → Finset E) (R : Finset E) (hM : Mx 𝓗 M)
    (hon : ∀ c o h, Q.On c o h → ∃ o, h ∈ M o) (hR : ∀ o, ∀ h ∈ M o, h ∈ R ∨ ∃ c o, Q.On c o h)
    {ν : ℕ} (hRc : #R ≤ ν - Q.half) (hν : ∀ A, IsM 𝓗 A → #A ≤ ν) (t : ℕ) :
    ∃ Z : Finset V, #Z ≤ 8 ^ t * (ν - Q.half) * (t * 3) + (ν - Q.half) * 3 ∧ Q.Ctx Z t := by
  set P : Finset (Finset E) → Prop := fun F => (∀ A ∈ F, Q.Gn t A) ∧
    ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∀ a ∈ A, ∀ b ∈ B, ¬𝓗.Meet a b with hP
  obtain ⟨F, hF, hmax⟩ := exists_max_image (univ.filter P) card ⟨∅, by simp [hP]⟩
  obtain ⟨hF1, hF2⟩ := (mem_filter.1 hF).2
  set Z₁ := F.biUnion fun A => A.biUnion fun a => ({𝓗.lab a, 𝓗.pt false a, 𝓗.pt true a} : Finset V)
    with hZ
  set Z := Z₁ ∪ R.biUnion fun a => ({𝓗.lab a, 𝓗.pt false a, 𝓗.pt true a} : Finset V) with hZ'
  have hZm : ∀ A ∈ F, ∀ a ∈ A, ∀ x, 𝓗.In x a → x ∈ Z := by
    intro A hA a ha x hx
    refine mem_union_left _ (mem_biUnion.2 ⟨A, hA, mem_biUnion.2 ⟨a, ha, ?_⟩⟩)
    simpa using (𝓗.in_iff false x a).1 hx
  have hFt : Q.Fits M Z := ⟨hM, hon, fun o h hh => (hR o h hh).symm.imp_right fun h1 x hx =>
    mem_union_right _ (mem_biUnion.2 ⟨h, h1, by simpa using (𝓗.in_iff false x h).1 hx⟩)⟩
  refine ⟨Z, ?_, ?_, hFt.split, ?_, hFt.swap2, ?_⟩
  · refine (card_union_le _ _).trans (Nat.add_le_add ?_
      ((card_biUnion_le_card_mul _ _ 3 fun a _ => card_le_three).trans
        (Nat.mul_le_mul_right _ hRc)))
    have hZc : #Z₁ ≤ #F * (t * 3) := by
      refine card_biUnion_le_card_mul _ _ _ fun A hA => ?_
      exact (card_biUnion_le_card_mul _ _ 3 fun a _ => card_le_three).trans
        (Nat.mul_le_mul_right _ (hF1 A hA).t)
    refine hZc.trans (Nat.mul_le_mul_right _ ?_)
    have hg : ∀ A : Finset E, ∃ σ, A ∈ F → #(Q.blk σ A) < #A := by
      intro A
      by_cases hA : A ∈ F
      · obtain ⟨σ, h⟩ := (hF1 A hA).g; exact ⟨σ, fun _ => h⟩
      · exact ⟨fun _ => true, fun h => (hA h).elim⟩
    choose g hg using hg
    let r : Finset E → (Option Q.ι → Bool) → Prop := fun A σ => ∀ c ∈ Q.dom A, σ c = g A c
    have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := F)
      (t := (univ : Finset (Option Q.ι → Bool))) r
    have h2 : ∀ σ ∈ (univ : Finset (Option Q.ι → Bool)), #(F.bipartiteBelow r σ) ≤ ν - Q.half := by
      intro σ _
      have := Q.fam_le hν (F.bipartiteBelow r σ) σ (by
        intro A hA
        obtain ⟨hA, hr⟩ := mem_filter.1 hA
        refine ⟨(hF1 A hA).m, lt_of_le_of_lt (card_le_card ?_) (hg A hA)⟩
        intro m hm
        obtain ⟨⟨c, h1⟩, a, ha, h2⟩ := mem_blk.1 hm
        refine mem_blk.2 ⟨⟨c, ?_⟩, a, ha, h2⟩
        rwa [← hr c (mem_filter.2 ⟨mem_univ _, a, ha, _, m, h1, h2⟩)])
        (fun A hA B hB => hF2 A (mem_filter.1 hA).1 B (mem_filter.1 hB).1)
      omega
    have h3 := sum_le_card_nsmul _ _ _ h2
    have h4 : ∀ A ∈ F, #(univ : Finset (Option Q.ι → Bool)) ≤
        #((univ : Finset (Option Q.ι → Bool)).bipartiteAbove r A) * 8 ^ t := by
      intro A hA
      refine Q.agree_card (Q.dom A) (g A) ?_
      have := Q.dom_card A
      have := (hF1 A hA).t
      omega
    have h5 := card_nsmul_le_sum _ _ _ h4
    rw [← sum_mul, h1] at h5
    have h6 : 0 < #(univ : Finset (Option Q.ι → Bool)) := card_pos.2 ⟨fun _ => true, mem_univ _⟩
    simp only [nsmul_eq_mul, Nat.cast_id] at h3 h5
    refine Nat.le_of_mul_le_mul_right (h5.trans ((Nat.mul_le_mul_right _ h3).trans (le_of_eq ?_))) h6
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  · intro σ A hA hAv hAt
    by_contra hlt
    have hlt : #(Q.blk σ A) < #A := not_le.1 hlt
    have hAne : A.Nonempty := card_pos.1 (by omega)
    have hAF : A ∉ F := by
      intro hAF
      obtain ⟨a, ha⟩ := hAne
      exact hAv a ha _ (𝓗.in_lab a) (hZm A hAF a ha _ (𝓗.in_lab a))
    have hnm : ∀ a ∈ A, ∀ B ∈ F, ∀ b ∈ B, ¬𝓗.Meet a b := by
      intro a ha B hB b hb hab
      obtain ⟨x, h1, h2⟩ := hab.exists_in
      exact hAv a ha x h1 (hZm B hB b hb x h2)
    have := hmax (insert A F) (mem_filter.2 ⟨mem_univ _, ?_, ?_⟩)
    · rw [card_insert_of_notMem hAF] at this; omega
    · intro B hB
      rcases mem_insert.1 hB with rfl | hB
      exacts [⟨hA, hAt, σ, hlt⟩, hF1 B hB]
    · intro B hB B' hB' hne b hb b' hb'
      rcases mem_insert.1 hB with rfl | h1 <;> rcases mem_insert.1 hB' with rfl | h2
      · exact (hne rfl).elim
      · exact hnm b hb B' h2 b' hb'
      · exact fun h => hnm b' hb' B h1 b hb h.symm
      · exact hF2 B h1 B' h2 hne b hb b' hb'
  · intro c o e h s he hh hl hs hJ hf
    obtain ⟨o', h1⟩ := hon _ _ _ he
    refine hFt.one (s := s) h1 hh hl hf ?_ ?_
    · intro m hm hne h2
      exact hne (hM.p.mp _ _ _ _ hm h1 (h2.trans hs))
    · intro s'
      by_cases h2 : s' = s
      · subst h2; exact .inr hs
      · rw [bool_ne h2]; exact .inl hJ
  · intro c o e c' o' e' he he' hs
    obtain ⟨o₁, h1⟩ := hon _ _ _ he
    obtain ⟨o₂, h2⟩ := hon _ _ _ he'
    exact hM.p.ma _ _ _ _ h1 h2 hs

end Sys

end Erdos167.WeightedFourColorableStability

end

section

open scoped Classical

set_option linter.unusedSectionVars false

namespace Erdos167.WeightedFourColorableStability

variable {E V : Type*} [Fintype E] {𝓗 : Hyp E V}

theorem hall_side (𝓗 : Hyp E V) (H' : Finset E) (s : Bool) (X Y : Finset V)
    (hc : ∀ e ∈ H', 𝓗.pt s e ∈ X ∨ 𝓗.pt (!s) e ∈ Y)
    (hmin : ∀ X' Y' : Finset V, (∀ e ∈ H', 𝓗.pt s e ∈ X' ∨ 𝓗.pt (!s) e ∈ Y') →
      #X + #Y ≤ #X' + #Y') :
    ∃ f : X → E, ∀ x, f x ∈ H' ∧ 𝓗.pt s (f x) = x ∧ 𝓗.pt (!s) (f x) ∉ Y ∧
      ∀ x', 𝓗.pt (!s) (f x) = 𝓗.pt (!s) (f x') → x = x' := by
  let T : X → Finset V := fun x =>
    (H'.filter fun e => 𝓗.pt s e = x ∧ 𝓗.pt (!s) e ∉ Y).image (𝓗.pt (!s))
  have h1 : ∀ A : Finset X, #A ≤ #(A.biUnion T) := by
    intro A
    have h := hmin (X \ A.map (Function.Embedding.subtype _)) (Y ∪ A.biUnion T) (by
      intro e he
      by_cases hY : 𝓗.pt (!s) e ∈ Y
      · exact .inr (mem_union_left _ hY)
      · have hX := (hc e he).resolve_right hY
        by_cases hA : (⟨_, hX⟩ : X) ∈ A
        · exact .inr (mem_union_right _ (mem_biUnion.2 ⟨_, hA, mem_image.2
            ⟨e, mem_filter.2 ⟨he, rfl, hY⟩, rfl⟩⟩))
        · refine .inl (mem_sdiff.2 ⟨hX, fun h => ?_⟩)
          obtain ⟨x, hx, hx'⟩ := mem_map.1 h
          have : x = ⟨_, hX⟩ := Subtype.ext hx'
          exact hA (this ▸ hx))
    have h2 := card_sdiff_add_card_eq_card (s := A.map (Function.Embedding.subtype _)) (t := X) (by
      intro x hx
      obtain ⟨y, -, rfl⟩ := mem_map.1 hx
      exact y.2)
    rw [card_map] at h2
    have h3 := card_union_le Y (A.biUnion T)
    omega
  obtain ⟨φ, hφ, hφ'⟩ := (all_card_le_biUnion_card_iff_exists_injective T).1 h1
  have h2 : ∀ x : X, ∃ e, e ∈ H' ∧ 𝓗.pt s e = x ∧ 𝓗.pt (!s) e ∉ Y ∧ 𝓗.pt (!s) e = φ x := by
    intro x
    obtain ⟨e, he, h⟩ := mem_image.1 (hφ' x)
    obtain ⟨a, b, c⟩ := mem_filter.1 he
    exact ⟨e, a, b, c, h⟩
  choose f hf using h2
  exact ⟨f, fun x => ⟨(hf x).1, (hf x).2.1, (hf x).2.2.1, fun x' h =>
    hφ (((hf x).2.2.2).symm.trans (h.trans (hf x').2.2.2))⟩⟩

theorem konig (𝓗 : Hyp E V) (H' : Finset E) :
    ∃ M ⊆ H', (∀ a ∈ M, ∀ b ∈ M, ∀ s, 𝓗.pt s a = 𝓗.pt s b → a = b) ∧
      ∃ C : Finset V, #C ≤ #M ∧ ∀ e ∈ H', ∃ s, 𝓗.pt s e ∈ C := by
  let R : ℕ → Prop := fun n => ∃ X Y : Finset V, (∀ e ∈ H', 𝓗.pt false e ∈ X ∨ 𝓗.pt true e ∈ Y) ∧
    #X + #Y = n
  have hR : ∃ n, R n := ⟨_, H'.image (𝓗.pt false), ∅, fun e he => .inl (mem_image_of_mem _ he), rfl⟩
  obtain ⟨X, Y, hc, hn⟩ := Nat.find_spec hR
  have hmin : ∀ X' Y' : Finset V, (∀ e ∈ H', 𝓗.pt false e ∈ X' ∨ 𝓗.pt true e ∈ Y') →
      #X + #Y ≤ #X' + #Y' := fun X' Y' h => hn ▸ Nat.find_min' hR ⟨X', Y', h, rfl⟩
  obtain ⟨f, hf⟩ := hall_side 𝓗 H' false X Y hc hmin
  obtain ⟨g, hg⟩ := hall_side 𝓗 H' true Y X (fun e he => (hc e he).symm) (fun X' Y' h => by
    have := hmin Y' X' fun e he => (h e he).symm
    omega)
  simp only [Bool.not_false, Bool.not_true] at hf hg
  have hfi : Function.Injective f := fun x x' h => Subtype.ext
    ((hf x).2.1.symm.trans ((congrArg _ h).trans (hf x').2.1))
  have hgi : Function.Injective g := fun x x' h => Subtype.ext
    ((hg x).2.1.symm.trans ((congrArg _ h).trans (hg x').2.1))
  refine ⟨univ.image f ∪ univ.image g, ?_, ?_, X ∪ Y, ?_, ?_⟩
  · intro e he
    rcases mem_union.1 he with h | h
    · obtain ⟨x, -, rfl⟩ := mem_image.1 h; exact (hf x).1
    · obtain ⟨x, -, rfl⟩ := mem_image.1 h; exact (hg x).1
  · have key : ∀ x y s, 𝓗.pt s (f x) ≠ 𝓗.pt s (g y) := by
      intro x y s h
      cases s
      · rw [(hf x).2.1] at h; exact (hg y).2.2.1 (h ▸ x.2)
      · rw [(hg y).2.1] at h; exact (hf x).2.2.1 (h ▸ y.2)
    intro a ha b hb s h
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb <;>
      obtain ⟨x, -, rfl⟩ := mem_image.1 ha <;> obtain ⟨y, -, rfl⟩ := mem_image.1 hb
    · cases s
      · rw [(hf x).2.1, (hf y).2.1] at h; rw [Subtype.ext h]
      · rw [(hf x).2.2.2 y h]
    · exact (key _ _ _ h).elim
    · exact (key _ _ _ h.symm).elim
    · cases s
      · rw [(hg x).2.2.2 y h]
      · rw [(hg x).2.1, (hg y).2.1] at h; rw [Subtype.ext h]
  · refine (card_union_le _ _).trans ?_
    rw [card_union_of_disjoint, card_image_of_injective _ hfi, card_image_of_injective _ hgi]
    · simp
    · refine disjoint_left.2 fun a ha hb => ?_
      obtain ⟨x, -, rfl⟩ := mem_image.1 ha
      obtain ⟨y, -, h⟩ := mem_image.1 hb
      have := (hf x).2.1
      rw [← h] at this
      exact (hg y).2.2.1 (this ▸ x.2)
  · intro e he
    rcases hc e he with h | h
    exacts [⟨false, mem_union_left _ h⟩, ⟨true, mem_union_right _ h⟩]

end Erdos167.WeightedFourColorableStability

end

section

open scoped Classical

set_option linter.unusedSectionVars false

namespace Erdos167.WeightedFourColorableStability

variable {E V : Type*} [Fintype E] {𝓗 : Hyp E V}

structure MM (𝓗 : Hyp E V) (Z Λ : Finset V) (M : Finset E) : Prop where
  av : ∀ a ∈ M, 𝓗.Av Z a
  l : ∀ a ∈ M, 𝓗.lab a ∉ Λ
  i : ∀ a ∈ M, ∀ b ∈ M, ∀ s, 𝓗.pt s a = 𝓗.pt s b → a = b

theorem MM.inj {Z Λ : Finset V} {M : Finset E} (hM : MM 𝓗 Z Λ M) {a a' : E} (ha : a ∈ M)
    (ha' : a' ∈ M) {s s' : Bool} (h : 𝓗.pt s a = 𝓗.pt s' a') : a = a' ∧ s = s' := by
  obtain rfl := pt_cls h
  exact ⟨hM.i a ha a' ha' s h, rfl⟩

theorem MM.ne {Z Λ : Finset V} {M : Finset E} (hM : MM 𝓗 Z Λ M) :
    ∀ a ∈ (M : Set E), ∀ b ∈ (M : Set E), a ≠ b → ∀ s, 𝓗.pt s a ≠ 𝓗.pt s b :=
  fun a ha b hb hab s h => hab (hM.i a ha b hb s h)

namespace Sys

variable {Q : Sys 𝓗} {Z Λ : Finset V} {t L Δ : ℕ} {M : Finset E}

structure Env (Q : Sys 𝓗) (Z : Finset V) (t L Δ : ℕ) : Prop where
  C : Q.Ctx Z t
  hL : 3 + 4 * L ≤ t
  h1 : 1 ≤ L
  cov : ∀ S : Finset V, (∀ e, ∃ x ∈ S, 𝓗.In x e) → 2 * Q.half ≤ #S + Δ

theorem Env.exM (N : Q.Env Z t L Δ) (Λ : Finset V) :
    ∃ M, MM 𝓗 Z Λ M ∧ 2 * Q.half ≤ #M + (Δ + #Z + #Λ) := by
  obtain ⟨M, h1, h2, C, h3, h4⟩ := konig 𝓗 (univ.filter fun e => 𝓗.Av Z e ∧ 𝓗.lab e ∉ Λ)
  refine ⟨M, ⟨fun a ha => (mem_filter.1 (h1 ha)).2.1, fun a ha => (mem_filter.1 (h1 ha)).2.2, h2⟩,
    ?_⟩
  have := N.cov (C ∪ Z ∪ Λ) (by
    intro e
    by_cases h5 : 𝓗.Av Z e
    · by_cases h6 : 𝓗.lab e ∈ Λ
      · exact ⟨_, mem_union_right _ h6, 𝓗.in_lab e⟩
      · obtain ⟨s, h⟩ := h4 e (mem_filter.2 ⟨mem_univ _, h5, h6⟩)
        exact ⟨_, mem_union_left _ (mem_union_left _ h), 𝓗.in_pt s e⟩
    · unfold Hyp.Av at h5
      push Not at h5
      obtain ⟨x, h5, h6⟩ := h5
      exact ⟨x, mem_union_left _ (mem_union_right _ h6), h5⟩)
  have h5 := card_union_le (C ∪ Z) Λ
  have h6 := card_union_le C Z
  omega

noncomputable def Jt (Q : Sys 𝓗) : Finset V :=
  ((univ : Finset (Bool × E)).image fun x => 𝓗.pt x.1 x.2).filter Q.J

theorem J_pt {u : V} (h : Q.J u) : ∃ s f, 𝓗.pt s f = u := by
  have hJ := h
  obtain ⟨c, ⟨f, -, h1 | ⟨s, h1⟩⟩, -⟩ := h
  · exact (not_J_lab f (h1 ▸ hJ)).elim
  · exact ⟨s, f, h1⟩

theorem mem_Jt {u : V} : u ∈ Q.Jt ↔ Q.J u := by
  refine ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨?_, h⟩⟩
  obtain ⟨s, f, h⟩ := J_pt h
  exact mem_image.2 ⟨(s, f), mem_univ _, h⟩

theorem J_path {u : V} {k : Q.ι} {o : Bool} (hJ : Q.J u) (h : Q.Tch u (some k) o) {K β}
    (hK : Q.Vw k K β) : ∃ m, 0 < m ∧ m < 2 * K.j ∧ u = K.v m := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨n, hn, rfl, -⟩ := (hK.2 _ _).1 h1
  rcases (K.in_e hn u).1 h2 with rfl | rfl | rfl
  · exact (not_J_lab _ hJ).elim
  · have := (hK.J_iff (by omega)).1 hJ; exact ⟨n, this.1, this.2, rfl⟩
  · have := (hK.J_iff (by omega)).1 hJ; exact ⟨n + 1, this.1, this.2, rfl⟩

theorem Jt_card (Q : Sys 𝓗) : #Q.Jt + Fintype.card Q.ι ≤ 2 * Q.half := by
  have h1 : Q.Jt ⊆ (univ.biUnion fun k : Q.ι =>
      (range (2 * (Q.P k).j - 1)).image fun n => (Q.P k).v (n + 1)) ∪
      ((univ : Finset Bool).biUnion fun s => (Q.cyc false).image (𝓗.pt s)) := by
    intro u hu
    have hJ := mem_Jt.1 hu
    obtain ⟨c, h1, h2⟩ := mem_Jt.1 hu
    rcases c with _ | k
    · obtain ⟨h, h3, h4 | ⟨s, h4⟩⟩ := h2
      · exact (not_J_lab h (h4 ▸ hJ)).elim
      · exact mem_union_right _ (mem_biUnion.2 ⟨s, mem_univ _, mem_image.2 ⟨h, h3, h4⟩⟩)
    · obtain ⟨m, h3, h4, h5⟩ := J_path hJ h1 (Vw.self k)
      exact mem_union_left _ (mem_biUnion.2 ⟨k, mem_univ _, mem_image.2
        ⟨m - 1, mem_range.2 (by omega), by rw [h5]; congr 1; omega⟩⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 : #(univ.biUnion fun k : Q.ι =>
      (range (2 * (Q.P k).j - 1)).image fun n => (Q.P k).v (n + 1)) ≤ ∑ k, (2 * (Q.P k).j - 1) :=
    card_biUnion_le.trans (sum_le_sum fun k _ => card_image_le.trans (by simp))
  have h4 : #((univ : Finset Bool).biUnion fun s => (Q.cyc false).image (𝓗.pt s)) ≤
      #(univ : Finset Bool) * #(Q.cyc false) := card_biUnion_le_card_mul _ _ _ fun s _ => card_image_le
  have h5 : ∑ k, (2 * (Q.P k).j - 1) + Fintype.card Q.ι = 2 * ∑ k, (Q.P k).j := by
    rw [← card_univ, card_eq_sum_ones, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun k _ => by have := (Q.P k).hj; omega
  rw [card_univ, Fintype.card_bool] at h4
  unfold half
  omega

def En (Q : Sys 𝓗) (x : V) : Prop := ¬Q.J x ∧ ¬Q.Fr x
def AnyF (Q : Sys 𝓗) (a : E) : Prop := ∃ k, Q.SpF k a
def Bd (Q : Sys 𝓗) (a : E) (s : Bool) : Prop := Q.J (𝓗.pt s a) ∧ ¬Q.Fr (𝓗.pt (!s) a)

noncomputable def ends (Q : Sys 𝓗) (k : Q.ι) : Finset V :=
  {(Q.P k).v 0, (Q.P k).v (2 * (Q.P k).j)}

theorem end_mem {s : Bool} {f : E} {k : Q.ι} {o : Bool} (hJ : ¬Q.J (𝓗.pt s f))
    (h : Q.Tch (𝓗.pt s f) (some k) o) : 𝓗.pt s f ∈ Q.ends k := by
  simpa [ends] using ((Vw.self k).end_v hJ h).2

theorem En.mem {s : Bool} {f : E} (h : Q.En (𝓗.pt s f)) : ∃ k, 𝓗.pt s f ∈ Q.ends k := by
  obtain ⟨h1, h2⟩ := h
  unfold Fr at h2
  push Not at h2
  obtain ⟨c, o, h2⟩ := h2
  obtain ⟨k, K, rfl, -⟩ := end_view h1 h2
  exact ⟨k, end_mem h1 h2⟩

theorem ends_biUnion (D : Finset Q.ι) : #(D.biUnion Q.ends) ≤ #D * 2 :=
  card_biUnion_le_card_mul _ _ _ fun _ _ => card_le_two

def Good (Q : Sys 𝓗) (M : Finset E) (u : V) : Prop :=
  ∃ a ∈ M, ∃ s, 𝓗.pt s a = u ∧ Q.Fr (𝓗.pt (!s) a)

noncomputable def NG (Q : Sys 𝓗) (M : Finset E) : Finset V := Q.Jt.filter fun u => ¬Q.Good M u
noncomputable def Un (Q : Sys 𝓗) (M : Finset E) : Finset V :=
  Q.Jt.filter fun u => ∀ a ∈ M, ∀ s, 𝓗.pt s a ≠ u
noncomputable def SF (Q : Sys 𝓗) (M : Finset E) : Finset E := M.filter Q.AnyF
noncomputable def S0 (Q : Sys 𝓗) (M : Finset E) : Finset E := M.filter fun a => ∀ s, ¬Q.J (𝓗.pt s a)
noncomputable def X2 (Q : Sys 𝓗) (M : Finset E) : Finset E := M.filter fun a => ∀ s, Q.J (𝓗.pt s a)

theorem inc_card (M : Finset E) (p : E → Bool → Prop) :
    #((M ×ˢ (univ : Finset Bool)).filter fun x => p x.1 x.2) =
      ∑ a ∈ M, ((if p a true then 1 else 0) + if p a false then 1 else 0) := by
  rw [card_filter, sum_product]
  exact sum_congr rfl fun a _ => Fintype.sum_bool _

theorem wt (J₁ J₂ B₁ B₂ E₁ E₂ S F₁ F₂ : Prop) (hB₁ : B₁ ↔ J₁ ∧ ¬F₂) (hB₂ : B₂ ↔ J₂ ∧ ¬F₁)
    (hE₁ : E₁ ↔ ¬J₁ ∧ ¬F₁) (hE₂ : E₂ ↔ ¬J₂ ∧ ¬F₂) (hS : S → ¬F₁ ∨ ¬F₂)
    (h : ¬J₂ ∧ ¬J₁ → S ∨ E₁ ∧ E₂) :
    ((if B₁ then 1 else 0) + if B₂ then 1 else 0) + 2 ≤ (if S then 1 else 0) +
      2 * ((if J₁ then 1 else 0) + if J₂ then 1 else 0) +
      ((if E₁ then 1 else 0) + if E₂ then 1 else 0) := by
  by_cases j₁ : J₁ <;> by_cases j₂ : J₂ <;> by_cases f₁ : F₁ <;> by_cases f₂ : F₂ <;>
    by_cases s : S <;> simp_all

theorem Env.count (N : Q.Env Z t L Δ) (hM : MM 𝓗 Z Λ M) {ρ : ℕ} (hc : 2 * Q.half ≤ #M + ρ) :
    #(Q.NG M) + #(Q.Un M) ≤ #(Q.SF M) + 2 * ρ ∧
      #(Q.X2 M) + #(Q.Un M) + Fintype.card Q.ι ≤ #(Q.S0 M) + ρ := by
  have hJ := Q.Jt_card
  set I := M ×ˢ (univ : Finset Bool) with hI
  have hinj : ∀ x ∈ I, ∀ y ∈ I, 𝓗.pt x.2 x.1 = 𝓗.pt y.2 y.1 → x = y := by
    intro x hx y hy h
    obtain ⟨a, b⟩ := hM.inj (mem_product.1 hx).1 (mem_product.1 hy).1 h
    exact Prod.ext a b
  have f1 : #(I.filter fun x => Q.J (𝓗.pt x.2 x.1)) + #(Q.Un M) ≤ #Q.Jt := by
    rw [← card_image_of_injOn (f := fun x : E × Bool => 𝓗.pt x.2 x.1)
      (fun x hx y hy h => hinj x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 h),
      ← card_union_of_disjoint]
    · refine card_le_card fun u hu => ?_
      rcases mem_union.1 hu with hu | hu
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
        exact mem_Jt.2 (mem_filter.1 hx).2
      · exact (mem_filter.1 hu).1
    · refine disjoint_left.2 fun u hu hu' => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
      exact (mem_filter.1 hu').2 x.1 (mem_product.1 (mem_filter.1 hx).1).1 x.2 rfl
  have f2 : #(I.filter fun x => Q.En (𝓗.pt x.2 x.1)) ≤ Fintype.card Q.ι * 2 := by
    rw [← card_image_of_injOn (f := fun x : E × Bool => 𝓗.pt x.2 x.1)
      (fun x hx y hy h => hinj x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 h), ← card_univ]
    refine le_trans (card_le_card fun u hu => ?_) (ends_biUnion (Q := Q) univ)
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
    obtain ⟨k, hk⟩ := (mem_filter.1 hx).2.mem
    exact mem_biUnion.2 ⟨k, mem_univ _, hk⟩
  have f3 : #(Q.NG M) ≤
      #(I.filter fun x => Q.Bd x.1 x.2) + #(Q.Un M) := by
    refine le_trans (card_le_card fun u hu => ?_) ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_image_le (f := fun x : E × Bool => 𝓗.pt x.2 x.1)) _))
    obtain ⟨h1, h2⟩ := mem_filter.1 hu
    by_cases h : ∀ a ∈ M, ∀ s, 𝓗.pt s a ≠ u
    · exact mem_union_right _ (mem_filter.2 ⟨h1, h⟩)
    · push Not at h
      obtain ⟨a, ha, s, h⟩ := h
      refine mem_union_left _ (mem_image.2 ⟨(a, s), mem_filter.2 ⟨mem_product.2 ⟨ha, mem_univ _⟩,
        ?_, fun h3 => h2 ⟨a, ha, s, h, h3⟩⟩, h⟩)
      simpa [h] using mem_Jt.1 h1
  have key : ∀ a ∈ M, (∀ s, ¬Q.J (𝓗.pt s a)) →
      (∃ k, Q.SpF k a) ∨ Q.En (𝓗.pt true a) ∧ Q.En (𝓗.pt false a) := by
    intro a ha hJ
    obtain ⟨k, s, o, h1, h2⟩ := N.C.special' (by have := N.hL; omega) (hM.av a ha) hJ
    by_cases h3 : Q.Fr (𝓗.pt (!s) a)
    · exact .inl ⟨k, s, o, hJ _, h3, h1, h2⟩
    · have h4 : Q.En (𝓗.pt s a) := ⟨hJ _, fun h => h _ _ h1⟩
      have h5 : Q.En (𝓗.pt (!s) a) := ⟨hJ _, h3⟩
      cases s
      · exact .inr ⟨h5, h4⟩
      · exact .inr ⟨h4, h5⟩
  rw [inc_card M fun a s => Q.J (𝓗.pt s a)] at f1
  rw [inc_card M fun a s => Q.En (𝓗.pt s a)] at f2
  rw [inc_card M Q.Bd] at f3
  have g1 : ∑ a ∈ M, ((if Q.Bd a true then 1 else 0) +
      if Q.Bd a false then 1 else 0) + ∑ a ∈ M, 2 ≤ #(Q.SF M) +
      2 * ∑ a ∈ M, ((if Q.J (𝓗.pt true a) then 1 else 0) + if Q.J (𝓗.pt false a) then 1 else 0) +
      ∑ a ∈ M, ((if Q.En (𝓗.pt true a) then 1 else 0) + if Q.En (𝓗.pt false a) then 1 else 0) := by
    rw [SF, card_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun a ha => ?_
    refine wt _ _ (Q.Bd a true) (Q.Bd a false) (Q.En _) (Q.En _) (Q.AnyF a) _ _ Iff.rfl Iff.rfl
      Iff.rfl Iff.rfl ?_ fun h => key a ha (Bool.forall_bool.2 h)
    rintro ⟨k, s, o, -, -, h, -⟩
    cases s
    · exact .inr fun h' => h' _ _ h
    · exact .inl fun h' => h' _ _ h
  have g2 : ∑ a ∈ M, ((if Q.J (𝓗.pt true a) then 1 else 0) +
      if Q.J (𝓗.pt false a) then 1 else 0) + #(Q.S0 M) = #M + #(Q.X2 M) := by
    rw [S0, X2, card_filter, card_filter, card_eq_sum_ones, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    simp only [Bool.forall_bool]
    by_cases a1 : Q.J (𝓗.pt true a) <;> by_cases a2 : Q.J (𝓗.pt false a) <;> simp [a1, a2]
  rw [sum_const_nat fun _ _ => rfl] at g1
  constructor <;> omega

def K4 (Q : Sys 𝓗) (Z : Finset V) (k : Q.ι) : Prop :=
  (Q.P k).j = 1 ∧ (∀ n < 2 * (Q.P k).j, 𝓗.Av Z ((Q.P k).e n)) ∧ ∃ h, 𝓗.Av Z h ∧ Q.SpF k h

theorem K4.clean (N : Q.Env Z t L Δ) {k : Q.ι} (h : Q.K4 Z k) : Clean 𝓗 Z L (Q.P k) :=
  ⟨h.1 ▸ N.h1, h.2.1⟩

def Sp (Q : Sys 𝓗) (k : Q.ι) (g : E) : Prop :=
  (∀ s, ¬Q.J (𝓗.pt s g)) ∧ ∃ s o, Q.Tch (𝓗.pt s g) (some k) o ∧ Q.Tch (𝓗.lab g) (some k) (!o)

theorem SpF.sp {k : Q.ι} {g : E} (h : Q.SpF k g) : Q.Sp k g := by
  obtain ⟨s, o, h1, h2, h3, h4⟩ := h
  refine ⟨fun s' => ?_, s, o, h3, h4⟩
  by_cases hs : s' = s
  · subst hs; exact h1
  · rw [bool_ne hs]; exact h2.not_J

theorem Sp.uniq {k k' : Q.ι} {g : E} (h : Q.Sp k g) (h' : Q.Sp k' g) : k = k' := by
  obtain ⟨-, _, _, -, h⟩ := h
  obtain ⟨-, _, _, -, h'⟩ := h'
  simpa using Tch_comp h h'

theorem sp_le (hM : MM 𝓗 Z Λ M) (k : Q.ι) : #(M.filter (Q.Sp k)) ≤ 2 := by
  refine le_trans (card_le_card_of_forall_subsingleton (t := Q.ends k)
    (fun a x => ∃ s, 𝓗.pt s a = x) ?_ ?_) card_le_two
  · intro a ha
    obtain ⟨h1, s, o, h2, -⟩ := (mem_filter.1 ha).2
    exact ⟨_, end_mem (h1 s) h2, s, rfl⟩
  · rintro x - a ⟨ha, s, h1⟩ a' ⟨ha', s', h2⟩
    exact (hM.inj (mem_filter.1 ha).1 (mem_filter.1 ha').1 (h1.trans h2.symm)).1

theorem Env.two (N : Q.Env Z t L Δ) (hM : MM 𝓗 Z Λ M) {k : Q.ι} (hc : Clean 𝓗 Z L (Q.P k))
    {a b : E} (ha : a ∈ M) (hb : b ∈ M) (hab : a ≠ b) (h1 : Q.Sp k a) (h2 : Q.Sp k b) :
    ¬Q.SpF k a := by
  have key : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Q.Sp k a → Q.Sp k b →
      𝓗.pt (Q.P k).s a = (Q.P k).v 0 → ¬Q.Fr (𝓗.pt (!(Q.P k).s) a) ∧
        ¬Q.Fr (𝓗.pt (!(Q.P k).s) b) := by
    intro a ha b hb hab h1 h2 h3
    have hj := (Q.P k).hj
    obtain ⟨j1, s, o, h4, h5⟩ := h1
    obtain ⟨j2, s', o', h4', h5'⟩ := h2
    obtain ⟨rfl, h6⟩ := special_view (Vw.self k) (j1 s) h4 h5
    obtain ⟨rfl, h6'⟩ := special_view (Vw.self k) (j2 s') h4' h5'
    rcases h6 with ⟨-, i, hi, hio, hl⟩ | ⟨h6, -⟩
    · rcases h6' with ⟨h6', -⟩ | ⟨h6', i', hi', hio', hl'⟩
      · exact (hab (hM.i a ha b hb _ (h3.trans h6'.symm))).elim
      · exact N.C.lemA' N.hL (Vw.self k) hc (hM.av a ha) (hM.av b hb) h3 (j1 _) h6' (j2 _)
          (hM.ne a ha b hb hab _) hi hio hl hi' hio' hl'
    · have := (Q.P k).vi _ _ (by omega) le_rfl (h3.symm.trans h6); omega
  rintro ⟨s, o, h3, h4, h5, h6⟩
  obtain ⟨rfl, h7⟩ := special_view (Vw.self k) h3 h5 h6
  rcases h7 with ⟨h7, -⟩ | ⟨h7, -⟩
  · exact (key a ha b hb hab h1 h2 h7).1 h4
  · obtain ⟨s', o', h5', h6'⟩ := h2.2
    obtain ⟨rfl, h8⟩ := special_view (Vw.self k) (h2.1 s') h5' h6'
    rcases h8 with ⟨h8, -⟩ | ⟨h8, -⟩
    · exact (key b hb a ha hab.symm h2 h1 h8).2 h4
    · exact hab (hM.i a ha b hb _ (h7.trans h8.symm))

theorem Env.sf_le (N : Q.Env Z t L Δ) (hM : MM 𝓗 Z Λ M) {k : Q.ι} (hc : Clean 𝓗 Z L (Q.P k)) :
    #(M.filter (Q.SpF k)) ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => ?_
  by_contra hab
  obtain ⟨ha, h1⟩ := mem_filter.1 ha
  obtain ⟨hb, h2⟩ := mem_filter.1 hb
  exact N.two hM hc ha hb hab h1.sp h2.sp h1

theorem SpF.view {k : Q.ι} {g : E} (h : Q.SpF k g) : ∃ K β, Q.Vw k K β ∧ K.j = (Q.P k).j ∧
    𝓗.pt K.s g = K.v 0 ∧ Q.Fr (𝓗.pt (!K.s) g) ∧ ∃ i < 2 * K.j, i % 2 = 1 ∧
      𝓗.lab g = 𝓗.lab (K.e i) := by
  obtain ⟨s, o, h3, h4, h5, h6⟩ := h
  obtain ⟨k', K, h7, hK, h8, rfl⟩ := end_view h3 h5
  obtain rfl : k = k' := by simpa using h7
  obtain ⟨-, h9⟩ := special_view hK h3 h5 h6
  have hj := K.hj
  rcases h9 with ⟨-, h9⟩ | ⟨h9, -⟩
  · exact ⟨K, o, hK, hK.1, h8, h4, h9⟩
  · have := K.vi _ _ (by omega) le_rfl (h8.symm.trans h9); omega

theorem Clean.vw {k K β} (hK : Q.Vw k K β) (hc : Clean 𝓗 Z L (Q.P k)) : Clean 𝓗 Z L K := by
  refine ⟨hK.1 ▸ hc.1, fun n hn => ?_⟩
  obtain ⟨m, hm, h, -⟩ := hK.on hn
  rw [h]; exact hc.2 m hm

theorem _root_.Erdos167.WeightedFourColorableStability.Path.flip (K : Path 𝓗) {g : E}
    (hv : 𝓗.pt K.s g = K.v 0) (hl : 𝓗.lab g = 𝓗.lab (K.e 1)) (hw : 𝓗.pt (!K.s) g ≠ K.v 1) :
    ∃ g', 𝓗.lab g' = 𝓗.lab (K.e 0) ∧ 𝓗.pt K.s g' = K.v 2 ∧
      𝓗.pt (!K.s) g' = 𝓗.pt (!K.s) g := by
  have hj := K.hj
  have hc0 := K.c_zero
  have q0 := K.pt0 (n := 0) (by omega)
  have q0' := K.pt1 (n := 0) (by omega)
  have q1 := K.pt0 (n := 1) (by omega)
  have q1' := K.pt1 (n := 1) (by omega)
  have hc1 : K.c 1 = !K.c 0 := K.c_succ 0
  rw [hc1] at q1 q1'
  rw [Bool.not_not] at q1'
  rw [hc0] at q0 q0' q1 q1'
  obtain ⟨h, a1, a2, a3⟩ := 𝓗.X' K.s (q0.trans hv.symm) (q0'.trans q1.symm) hl
    (fun h => by have := K.li _ _ (by omega) (by omega) (hl.symm.trans h); omega)
    (by rw [q0']; exact hw)
    (by rw [q1', q0]; exact fun h => by have := K.vi _ _ (by omega) (by omega) h; omega)
  exact ⟨h, a1, a2.trans q1', a3⟩

theorem Env.s33a (N : Q.Env Z t L Δ) {k K β} (hK : Q.Vw k K β) (hc : Clean 𝓗 Z L K) (hj : K.j = 1)
    {h f : E} (hh : 𝓗.Av Z h) (hf : 𝓗.Av Z f) (h1 : 𝓗.pt K.s h = K.v 0)
    (h2 : Q.Fr (𝓗.pt (!K.s) h)) (hl : 𝓗.lab h = 𝓗.lab (K.e 1)) (h3 : 𝓗.pt (!K.s) f = K.v 1)
    (hw : Q.Fr (𝓗.pt K.s f)) (hlf : 𝓗.lab f ≠ 𝓗.lab (K.e 1)) : False := by
  obtain ⟨c, h5, h6, h7⟩ := N.C.path1 N.hL hK hc [h, f] (fun _ => False) 0
    (fun _ => 0) (by simp) (by simpa using ⟨hh, hf⟩) (by
      simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
        false_imp_iff, implies_true, List.Pairwise.nil, and_true]
      refine not_meet K.s (by rw [hl]; exact hlf.symm) ?_ ?_
      · rw [h1]; exact (hK.fr_ne hw 0 (by omega)).symm
      · rw [h3]; exact hK.fr_ne h2 1 (by omega))
    (by simp) (by simp) (by simp) (by simp) (by simp; omega)
  have key : ∀ o, Q.Hit {x | x ∈ [h, f]} c o → Q.Tch (𝓗.lab f) c o := by
    intro o hh
    rcases hh.cons K.s with hh | hh | hh | hh
    · exact (h5 (Tch_lab_K hK (by omega) hl hh)).elim
    · rw [h1] at hh; exact (h5 (hK.comp_v (by omega) hh)).elim
    · exact (h2 _ _ hh).elim
    · rcases hh.cons K.s with hh | hh | hh | hh
      · exact hh
      · exact (hw _ _ hh).elim
      · rw [h3] at hh; exact (h5 (hK.comp_v (by omega) hh)).elim
      · exact (Hit.nil hh).elim
  exact absurd (Tch_uniq (not_J_lab _) (key _ h6) (key _ h7)).2 (by simp)

theorem Env.s33 (N : Q.Env Z t L Δ) {k : Q.ι} (hk : Q.K4 Z k) {f : E} {s : Bool} {o : Bool}
    (hf : 𝓗.Av Z f) (hJ : Q.J (𝓗.pt s f)) (hT : Q.Tch (𝓗.pt s f) (some k) o)
    (hw : Q.Fr (𝓗.pt (!s) f)) : False := by
  obtain ⟨h, hh, hF⟩ := hk.2.2
  obtain ⟨K, β, hK, hKj, h1, h2, i, hi, hio, hl⟩ := hF.view
  rw [hk.1] at hKj
  obtain ⟨m, hm, hm', h3⟩ := J_path hJ hT hK
  obtain rfl : i = 1 := by omega
  obtain rfl : m = 1 := by omega
  have hc0 := K.c_zero
  have hc1 : K.c 1 = !K.s := by rw [← hc0]; exact K.c_succ 0
  obtain rfl : s = !K.s := by
    by_contra hs
    refine K.v_cls (m := 1) (by omega) f ?_
    rw [hc1, ← bool_ne hs]; exact h3
  rw [Bool.not_not] at hw
  have hcK := Clean.vw hK (hk.clean N)
  by_cases hlf : 𝓗.lab f = 𝓗.lab (K.e 1)
  · obtain ⟨h', a1, a2, a3⟩ := K.flip h1 hl (hK.fr_ne h2 1 (by omega))
    have hAv : 𝓗.Av Z h' := by
      intro x hx
      rcases (𝓗.in_iff K.s _ _).1 hx with rfl | rfl | rfl
      · rw [a1]; exact hcK.2 0 (by omega) _ (𝓗.in_lab _)
      · rw [a2]; exact hcK.2 1 (by omega) _ ((K.in_e (by omega) _).2 (.inr (.inr rfl)))
      · rw [a3]; exact hh _ (𝓗.in_pt _ _)
    refine N.s33a hK.rev hcK.rev hKj (h := h') (f := f) hAv hf ?_ ?_ ?_ ?_ hw ?_
    · simpa [Path.rev, hKj] using a2
    · simpa [Path.rev, a3] using h2
    · simpa [Path.rev, hKj] using a1
    · simpa [Path.rev, hKj] using h3
    · rw [hlf]
      simp only [Path.rev, hKj]
      exact fun h => by have := K.li _ _ (by omega) (by omega) h; omega
  · exact N.s33a hK hcK hKj hh hf h1 h2 hl h3 hw hlf

def Out (Q : Sys 𝓗) (Z : Finset V) (c : Option Q.ι) : Prop := ∀ k, c = some k → ¬Q.K4 Z k

noncomputable def OJ (Q : Sys 𝓗) (Z : Finset V) : Finset V :=
  Q.Jt.filter fun u => ∃ c o, Q.Out Z c ∧ Q.Tch u c o

noncomputable def pp (Q : Sys 𝓗) (Z : Finset V) : ℕ := #(univ.filter fun k => ¬Q.K4 Z k)

theorem Env.c43 (N : Q.Env Z t L Δ) (hM : MM 𝓗 Z Λ M) {ρ : ℕ} (hc : 2 * Q.half ≤ #M + ρ)
    (D : Finset Q.ι) (hD : ∀ k ∈ D, Q.K4 Z k ∧ ∀ n < 2 * (Q.P k).j, 𝓗.lab ((Q.P k).e n) ∈ Λ) :
    #((Q.OJ Z).filter fun u => ¬Q.Good M u) + #D ≤ 2 * Q.pp Z + 2 * ρ := by
  have h1 := (N.count hM hc).1
  set F := univ.filter fun k => Q.K4 Z k with hF
  have hDF : D ⊆ F := fun k hk => mem_filter.2 ⟨mem_univ _, (hD k hk).1⟩
  have h2 : #((Q.OJ Z).filter fun u => ¬Q.Good M u) + #F ≤ #(Q.NG M) := by
    rw [← card_image_of_injOn (s := F) (f := fun k => (Q.P k).v 1), ← card_union_of_disjoint]
    · refine card_le_card fun u hu => ?_
      rcases mem_union.1 hu with hu | hu
      · obtain ⟨h3, h4⟩ := mem_filter.1 hu
        exact mem_filter.2 ⟨(mem_filter.1 h3).1, h4⟩
      · obtain ⟨k, hk, rfl⟩ := mem_image.1 hu
        have hk := (mem_filter.1 hk).2
        have hj := hk.1
        have hJ : Q.J ((Q.P k).v 1) := ((Vw.self k).J_iff (by omega)).2 (by omega)
        refine mem_filter.2 ⟨mem_Jt.2 hJ, ?_⟩
        rintro ⟨a, ha, s, h3, h4⟩
        obtain ⟨o, h5⟩ := (Vw.self (Q := Q) k).exT (n := 1) (by omega)
        exact N.s33 hk (hM.av a ha) (h3 ▸ hJ) (h3 ▸ h5) h4
    · refine disjoint_left.2 fun u hu hu' => ?_
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hu'
      have hk := (mem_filter.1 hk).2
      have hj := hk.1
      obtain ⟨-, c, o, h3, h4⟩ := mem_filter.1 (mem_filter.1 hu).1
      exact h3 k ((Vw.self k).comp_v (by omega) h4) hk
    · intro k hk k' hk' h
      have hk := (mem_filter.1 hk).2.1
      have hk' := (mem_filter.1 hk').2.1
      by_contra hne
      exact Q.pv k k' 1 1 hne (by omega) (by omega) h
  have h3 : #(Q.SF M) ≤ ∑ k, #(M.filter (Q.SpF k)) := by
    refine le_trans (card_le_card fun a ha => ?_) card_biUnion_le
    obtain ⟨ha, k, hk⟩ := mem_filter.1 ha
    exact mem_biUnion.2 ⟨k, mem_univ _, mem_filter.2 ⟨ha, hk⟩⟩
  have h4 : ∑ k, #(M.filter (Q.SpF k)) + #D ≤ 2 * Q.pp Z + #F := by
    rw [pp, hF, card_filter, card_filter, mul_sum, ← filter_mem_eq_inter.trans (inter_eq_right.2
      (subset_univ D)), card_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    by_cases hk : Q.K4 Z k
    · simp only [hk, not_true_eq_false, ite_false, ite_true]
      by_cases hkD : k ∈ D
      · have : M.filter (Q.SpF k) = ∅ := by
          refine filter_eq_empty_iff.2 fun a ha h => hM.l a ha ?_
          obtain ⟨n, hn, h5, -⟩ := (Vw.self k).of_tch_lab h.sp.2.choose_spec.choose_spec.2
          rw [h5]; exact (hD k hkD).2 n hn
        simp [this, hkD]
      · have := N.sf_le hM (hk.clean N)
        simp only [hkD, ite_false]; omega
    · have h5 : k ∉ D := fun h => hk (hD k h).1
      have h6 := sp_le hM k
      have h7 := card_le_card (monotone_filter_right M fun a _ (h : Q.SpF k a) => h.sp)
      simp only [hk, h5, not_false_eq_true, ite_true, ite_false]
      omega
  omega

end Sys

end Erdos167.WeightedFourColorableStability

end

section

open scoped Classical

set_option linter.unusedSectionVars false

namespace Erdos167.WeightedFourColorableStability

variable {E V : Type*} [Fintype E] {𝓗 : Hyp E V}

namespace Sys

variable {Q : Sys 𝓗} {Z Λ : Finset V} {t L Δ : ℕ} {M : Finset E}

noncomputable def Ds (Q : Sys 𝓗) (M : Finset E) (k : Q.ι) : Finset V :=
  (Q.NG M).filter fun u => ∃ o, Q.Tch u (some k) o

theorem Good.opt (hM : MM 𝓗 Z Λ M) {K : Path 𝓗} {m : ℕ} (hm : m ≤ 2 * K.j)
    (h : Q.Good M (K.v m)) : ∃ a, a ∈ M ∧ Q.Opt Z K m a := by
  obtain ⟨a, ha, s, h1, h2⟩ := h
  obtain rfl : s = K.c m := by
    by_contra hs
    rw [bool_ne hs] at h1
    exact K.v_cls hm a h1
  exact ⟨a, ha, h1, h2, hM.av a ha⟩

theorem good_or {k K β} (hK : Q.Vw k K β) {m : ℕ} (h0 : 0 < m) (hm : m < 2 * K.j) :
    Q.Good M (K.v m) ∨ K.v m ∈ Q.Ds M k := by
  by_cases h : Q.Good M (K.v m)
  · exact .inl h
  · obtain ⟨o, h1⟩ := hK.exT (n := m) (by omega)
    exact .inr (mem_filter.2 ⟨mem_filter.2 ⟨mem_Jt.2 ((hK.J_iff (by omega)).2 ⟨h0, hm⟩), h⟩, o, h1⟩)

theorem Ds.uniq {k k' : Q.ι} {u : V} (h : u ∈ Q.Ds M k) (h' : u ∈ Q.Ds M k') : k = k' := by
  obtain ⟨o, h⟩ := (mem_filter.1 h).2
  obtain ⟨o', h'⟩ := (mem_filter.1 h').2
  simpa using Tch_comp h h'

theorem all_opt (hM : MM 𝓗 Z Λ M) {k K β} (hK : Q.Vw k K β) (h : Q.Ds M k = ∅) :
    ∃ f : ℕ → E, ∀ m, 1 ≤ m → m < 2 * K.j → f m ∈ M ∧ Q.Opt Z K m (f m) := by
  have : ∀ m, ∃ a, 1 ≤ m → m < 2 * K.j → a ∈ M ∧ Q.Opt Z K m a := by
    intro m
    by_cases h1 : 1 ≤ m ∧ m < 2 * K.j
    · rcases good_or (M := M) hK h1.1 h1.2 with h2 | h2
      · obtain ⟨a, h3⟩ := h2.opt hM (by omega)
        exact ⟨a, fun _ _ => h3⟩
      · rw [h] at h2; simp at h2
    · exact ⟨K.e 0, fun a b => (h1 ⟨a, b⟩).elim⟩
  choose f hf using this
  exact ⟨f, hf⟩

theorem Sp.view {k : Q.ι} {g : E} (h : Q.Sp k g) : ∃ K β, Q.Vw k K β ∧
    𝓗.pt K.s g = K.v 0 ∧ ∃ i < 2 * K.j, i % 2 = 1 ∧ 𝓗.lab g = 𝓗.lab (K.e i) := by
  obtain ⟨hJ, s, o, h5, h6⟩ := h
  obtain ⟨k', K, h7, hK, h8, rfl⟩ := end_view (hJ s) h5
  obtain rfl : k = k' := by simpa using h7
  obtain ⟨-, h9⟩ := special_view hK (hJ _) h5 h6
  have hj := K.hj
  rcases h9 with ⟨-, h9⟩ | ⟨h9, -⟩
  · exact ⟨K, o, hK, h8, h9⟩
  · have := K.vi _ _ (by omega) le_rfl (h8.symm.trans h9); omega

def Xc (Q : Sys 𝓗) (Z : Finset V) (M : Finset E) (k : Q.ι) (x : V) : Prop :=
  ∃ K β f, Q.Vw k K β ∧ K.v 0 = x ∧ K.j = 1 ∧ f ∈ M ∧ Q.Opt Z K 1 f ∧ 𝓗.lab f = 𝓗.lab (K.e 1)

theorem Xc.uniq (hM : MM 𝓗 Z Λ M) {k : Q.ι} {x y : V} (h : Q.Xc Z M k x) (h' : Q.Xc Z M k y) :
    x = y := by
  obtain ⟨K, β, f, hK, rfl, hj, hf, hfo, hfl⟩ := h
  obtain ⟨K', β', f', hK', rfl, hj', hf', hfo', hfl'⟩ := h'
  obtain ⟨o, h1⟩ := hK'.exT (n := 1) (by omega)
  obtain ⟨m, hm, hm', h2⟩ := J_path ((hK'.J_iff (n := 1) (by omega)).2 (by omega)) h1 hK
  obtain rfl : m = 1 := by omega
  obtain rfl := (hM.inj hf hf' (hfo.v.trans (h2.symm.trans hfo'.v.symm))).1
  obtain ⟨n, hn, h3, -⟩ := (hK.2 _ _).1 (hK'.on (n := 1) (by omega))
  have h4 := K.li _ _ (by omega) (by omega) (hfl.symm.trans (hfl'.trans (congrArg 𝓗.lab h3)))
  subst h4
  obtain ⟨o', h5⟩ := hK.exT (n := 0) (by omega)
  have h6 := K.pt0 (n := 0) (by omega)
  have h7 : ¬Q.J (K.v 0) := by rw [hK.J_iff (by omega)]; omega
  rw [← h6] at h5 h7
  have h8 := (hK'.end_v h7 h5).2
  rw [h6, hj'] at h8
  rcases h8 with h8 | h8
  · exact h8
  · exfalso
    have h9 := K'.pt1 (n := 1) (by omega)
    have h10 : 𝓗.In (K.v 0) (K.e 1) := by
      rw [← h3, h8, ← h9]; exact 𝓗.in_pt _ _
    rcases (K.in_e (by omega) _).1 h10 with h | h | h
    · exact K.v_ne_lab (by omega) _ h.symm
    · have := K.vi _ _ (by omega) (by omega) h; omega
    · have := K.vi _ _ (by omega) (by omega) h; omega

theorem Env.exc_sp (N : Q.Env Z t L Δ) (hM : MM 𝓗 Z Λ M) {k : Q.ι} (hc : Clean 𝓗 Z L (Q.P k))
    (h0 : Q.Ds M k = ∅) {x : V} (h : Q.Xc Z M k x) {g : E} (hg : g ∈ M) : ¬Q.Sp k g := by
  intro hs
  obtain ⟨K', β', f', hK', rfl, hj', hf', hfo', hfl'⟩ := h
  obtain ⟨K, β, hK, hgv, i, hi, hio, hgl⟩ := hs.view
  have hj := K.hj
  obtain ⟨f, hf⟩ := all_opt hM hK h0
  obtain ⟨rfl, k', o, hne, h1, h2⟩ := N.C.lemA N.hL hK (hc.vw hK) hM.ne hg (hM.av g hg) hgv (hs.1 _)
    hi hio hgl (fun m a b => hf m a (by omega))
  obtain ⟨h1M, h1o⟩ := hf 1 le_rfl (by omega)
  have hjj : K.j = 1 := hK.1.trans (hK'.1.symm.trans hj')
  obtain ⟨o', h3⟩ := hK'.exT (n := 1) (by omega)
  obtain ⟨m, hm, hm', h4⟩ := J_path ((hK'.J_iff (n := 1) (by omega)).2 (by omega)) h3 hK
  obtain rfl : m = 1 := by omega
  have h5 := (hM.inj hf' h1M (hfo'.v.trans (h4.trans h1o.v.symm))).1
  rw [← h5, hfl'] at h2
  exact hne (by simpa using (hK'.comp_l (by omega) h2).1)

theorem Env.link (N : Q.Env Z t L Δ) (hM : MM 𝓗 Z Λ M) {k : Q.ι} (hc : Clean 𝓗 Z L (Q.P k))
    (h0 : Q.Ds M k = ∅) {g : E} (hg : g ∈ M) (hs : Q.Sp k g) : ¬Q.SpF k g ∧
      ∃ k', k' ≠ k ∧ ∃ s, 𝓗.pt s g ∈ Q.ends k' ∧ (∀ g' ∈ M, ¬Q.SpF k' g') ∧
        (Clean 𝓗 Z L (Q.P k') → Q.Ds M k' = ∅ → Q.Xc Z M k' (𝓗.pt s g)) := by
  obtain ⟨K, β, hK, hgv, i, hi, hio, hgl⟩ := hs.view
  have hj := K.hj
  obtain ⟨f, hf⟩ := all_opt hM hK h0
  have hcK := hc.vw hK
  obtain ⟨rfl, k', o, hne, h1, h2⟩ := N.C.lemA N.hL hK hcK hM.ne hg (hM.av g hg) hgv (hs.1 _) hi hio
    hgl (fun m a b => hf m a (by omega))
  obtain ⟨h1M, h1o⟩ := hf 1 le_rfl (by omega)
  obtain ⟨k'', K', h3, hK', hgb, hs'⟩ := end_view (hs.1 _) h1
  obtain rfl : k' = k'' := by simpa using h3
  obtain ⟨i', hi', hl1, h4⟩ := hK'.of_tch_lab h2
  have hio' : i' % 2 = 1 := by by_contra h5; simp [h5] at h4
  have hj' := K'.hj
  refine ⟨?_, k', hne, !K.s, end_mem (hs.1 _) h1, ?_, ?_⟩
  · rintro ⟨s, o, q1, q2, q3, q4⟩
    by_cases h5 : s = K.s
    · subst h5; exact q2 _ _ h1
    · rw [bool_ne h5, Bool.not_not, hgv] at q2
      exact hK.fr_ne q2 0 (by omega) rfl
  · rintro g' hg' hF
    have hJ := hF.sp.1
    obtain ⟨s, o, q1, q2, q3, q4⟩ := hF
    obtain ⟨rfl, q5⟩ := special_view hK' q1 q3 q4
    rcases q5 with ⟨q5, -⟩ | ⟨q5, n, hn, hnp, hnl⟩
    · obtain rfl := (hM.inj hg' hg (q5.trans hgb.symm)).1
      rw [← hs', Bool.not_not, hgv] at q2
      exact hK.fr_ne q2 0 (by omega) rfl
    · obtain rfl := N.C.splitEnd hK' (hM.av g' hg') q5 q2 hn hnl hnp
      refine N.C.lemA2a N.hL hK hK' hne.symm hcK (hM.av g hg) hgv hgb hgl h1o hi' hio' hl1
        (hM.av g' hg') q5 q2 hnl (hM.ne _ h1M _ hg' ?_ _)
      rintro rfl
      refine hJ (K.c 1) ?_
      rw [h1o.v]
      exact (hK.J_iff (by omega)).2 ⟨by omega, by omega⟩
  · intro hc' h5
    obtain ⟨f', hf'⟩ := all_opt hM hK' h5
    obtain ⟨h6, h7⟩ := N.C.lemA2b N.hL hK hK' hne.symm hcK (hc'.vw hK') (hM.av g hg) hgv hgb hgl h1o
      hi' hio' hl1 fun m a b => (hf' m a b).2
    exact ⟨K', _, f' 1, hK', hgb.symm, h6, (hf' 1 le_rfl (by omega)).1, (hf' 1 le_rfl (by omega)).2,
      h7⟩

theorem Env.lb (N : Q.Env Z t L Δ) (hM : MM 𝓗 Z Λ M) {k : Q.ι} (hc : Clean 𝓗 Z L (Q.P k))
    (hk : ¬Q.K4 Z k) {g a : E} {s : Bool} (hg : g ∈ M) (hF : Q.SpF k g) (ha : a ∈ M)
    (hu : Q.Ds M k = {𝓗.pt s a}) (hJ : ¬Q.J (𝓗.pt (!s) a)) :
    ∃ k', 𝓗.pt (!s) a ∈ Q.ends k' ∧ ∀ g' ∈ M, ¬Q.SpF k' g' := by
  obtain ⟨K, β, hK, hKj, hgv, hgw, i, hi, hio, hgl⟩ := hF.view
  have hj := K.hj
  have hj2 : 2 ≤ K.j := by
    by_contra h
    exact hk ⟨by omega, hc.2, g, hM.av g hg, hF⟩
  have h1 : 𝓗.pt s a ∈ Q.Ds M k := by rw [hu]; simp
  obtain ⟨h2, o, h3⟩ := mem_filter.1 h1
  obtain ⟨μ, h4, h5, h6⟩ := J_path (mem_Jt.1 (mem_filter.1 h2).1) h3 hK
  obtain rfl : s = K.c μ := by
    by_contra hs
    rw [bool_ne hs] at h6
    exact K.v_cls (by omega) a h6
  have h7 : ∀ m, ∃ b, (m = μ → b = a) ∧ (m ≠ μ → 1 ≤ m → m < 2 * K.j → b ∈ M ∧ Q.Opt Z K m b) := by
    intro m
    by_cases hm : m = μ
    · exact ⟨a, fun _ => rfl, fun h => (h hm).elim⟩
    · by_cases h8 : 1 ≤ m ∧ m < 2 * K.j
      · rcases good_or (M := M) hK h8.1 h8.2 with h9 | h9
        · obtain ⟨b, h10⟩ := h9.opt hM (by omega)
          exact ⟨b, fun h => (hm h).elim, fun _ _ _ => h10⟩
        · rw [hu, mem_singleton, h6] at h9
          exact (hm (K.vi _ _ (by omega) (by omega) h9)).elim
      · exact ⟨a, fun _ => rfl, fun _ b c => (h8 ⟨b, c⟩).elim⟩
  choose f hf using h7
  have hfμ := (hf μ).1 rfl
  obtain ⟨-, -, k', o', -, h8, h9⟩ := N.C.lemB N.hL hK (hc.vw hK) hM.ne (fun a ha => hM.av a ha) hj2 hg
    hgv hgw hi hio hgl (f := f) (μ := μ)
    (fun m a b => by
      by_cases hm : m = μ
      · subst hm; rw [hfμ]; exact ha
      · exact ((hf m).2 hm a b).1)
    (fun m a b => by
      by_cases hm : m = μ
      · subst hm; rw [hfμ]; exact h6
      · exact ((hf m).2 hm a b).2.v)
    (fun m a b hm => ((hf m).2 hm a b).2.w)
    (fun m a b => by
      by_cases hm : m = μ
      · subst hm; rw [hfμ]; exact hJ
      · exact ((hf m).2 hm a b).2.w.not_J)
  rw [hfμ] at h8
  exact ⟨k', end_mem hJ h8, h9⟩

noncomputable def nc (Q : Sys 𝓗) (Z : Finset V) (L : ℕ) : ℕ :=
  #(univ.filter fun k => ¬Clean 𝓗 Z L (Q.P k))

theorem Env.c5 (N : Q.Env Z t L Δ) : ∃ M, MM 𝓗 Z ∅ M ∧
    #(univ.filter fun k => ¬(Q.K4 Z k ∧ ∃ g ∈ M, Q.SpF k g)) ≤ 113 * (Δ + #Z + Q.nc Z L) := by
  obtain ⟨M, hM, hc⟩ := N.exM ∅
  refine ⟨M, hM, ?_⟩
  rw [card_empty, Nat.add_zero] at hc
  obtain ⟨c1, c2⟩ := N.count hM hc
  have hN : Q.nc Z L = #(univ.filter fun k => ¬Clean 𝓗 Z L (Q.P k)) := rfl
  set Nc := univ.filter fun k => ¬Clean 𝓗 Z L (Q.P k) with hNc
  set A₁ := univ.filter fun k => Clean 𝓗 Z L (Q.P k) ∧ #(M.filter (Q.SpF k)) = 0 ∧
    1 ≤ #(Q.Ds M k) with hA₁
  set A₂ := univ.filter fun k => Clean 𝓗 Z L (Q.P k) ∧ #(M.filter (Q.SpF k)) = 0 ∧
    #(Q.Ds M k) = 0 ∧ 1 ≤ #(M.filter (Q.Sp k)) with hA₂
  set P₀ := univ.filter fun k => #(M.filter (Q.Sp k)) = 0 with hP₀
  set A₃ := univ.filter fun k => Clean 𝓗 Z L (Q.P k) ∧ 1 ≤ #(M.filter (Q.SpF k)) ∧
    2 ≤ #(Q.Ds M k) with hA₃
  set A₄ := univ.filter fun k => Clean 𝓗 Z L (Q.P k) ∧ 1 ≤ #(M.filter (Q.SpF k)) ∧
    #(Q.Ds M k) = 1 ∧ ¬Q.K4 Z k with hA₄
  have p1 : ∀ k, #(M.filter (Q.Sp k)) ≤ 2 := fun k => sp_le hM k
  have p2 : ∀ k, #(M.filter (Q.SpF k)) ≤ #(M.filter (Q.Sp k)) := fun k =>
    card_le_card (monotone_filter_right M fun a _ (h : Q.SpF k a) => h.sp)
  have p3 : ∀ k, Clean 𝓗 Z L (Q.P k) → 2 ≤ #(M.filter (Q.Sp k)) → #(M.filter (Q.SpF k)) = 0 := by
    intro k hk h2
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun a ha hF => ?_)
    obtain ⟨b, hb, hab⟩ := exists_mem_ne (by omega : 1 < #(M.filter (Q.Sp k))) a
    obtain ⟨hb, hb'⟩ := mem_filter.1 hb
    exact N.two hM hk ha hb hab.symm hF.sp hb' hF
  have p4 : ∀ k, Clean 𝓗 Z L (Q.P k) → #(Q.Ds M k) = 0 → #(M.filter (Q.SpF k)) = 0 := by
    intro k hk h2
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun a ha hF => ?_)
    exact (N.link hM hk (card_eq_zero.1 h2) ha hF.sp).1 hF
  have q1 : ∑ k, #(Q.Ds M k) ≤ #(Q.NG M) := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.2 fun k _ => filter_subset _ _)
    · intro k _ k' _ h
      exact disjoint_left.2 fun u hu hu' => h (Ds.uniq hu hu')
  have q2 : #(Q.SF M) ≤ ∑ k, #(M.filter (Q.SpF k)) := by
    refine le_trans (card_le_card fun a ha => ?_) card_biUnion_le
    obtain ⟨ha, k, hk⟩ := mem_filter.1 ha
    exact mem_biUnion.2 ⟨k, mem_univ _, mem_filter.2 ⟨ha, hk⟩⟩
  have q3 : #(Q.S0 M) ≤ ∑ k, #(M.filter (Q.Sp k)) := by
    refine le_trans (card_le_card fun a ha => ?_) card_biUnion_le
    obtain ⟨ha, hJ⟩ := mem_filter.1 ha
    obtain ⟨k, h⟩ := N.C.special' (by have := N.hL; omega) (hM.av a ha) hJ
    exact mem_biUnion.2 ⟨k, mem_univ _, mem_filter.2 ⟨ha, hJ, h⟩⟩
  have r1 : ∑ k, #(M.filter (Q.SpF k)) + #A₁ + #A₃ ≤ ∑ k, #(Q.Ds M k) + 2 * #Nc := by
    rw [hA₁, hA₃, hNc, card_filter, card_filter, card_filter, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    have a1 := p1 k
    have a2 := p2 k
    have a3 := p3 k
    have a4 := p4 k
    by_cases hk : Clean 𝓗 Z L (Q.P k)
    · simp only [hk, true_and, not_true_eq_false, ite_false, forall_const] at a3 a4 ⊢
      split_ifs <;> omega
    · simp only [hk, false_and, not_false_eq_true, ite_false, ite_true]
      omega
  have r3 : 2 * ∑ k, #(M.filter (Q.Sp k)) + 2 * #P₀ ≤ 2 * Fintype.card Q.ι + 2 * #Nc + 2 * #A₁ +
      ∑ k ∈ A₂, #(M.filter (Q.Sp k)) := by
    rw [hA₁, hA₂, hNc, hP₀, ← card_univ, card_eq_sum_ones (univ : Finset Q.ι), sum_filter,
      card_filter, card_filter, card_filter, mul_sum, mul_sum, mul_sum, mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    have a1 := p1 k
    have a2 := p2 k
    have a3 := p3 k
    by_cases hk : Clean 𝓗 Z L (Q.P k)
    · simp only [hk, true_and, not_true_eq_false, ite_false, forall_const] at a3 ⊢
      split_ifs <;> omega
    · simp only [hk, false_and, not_false_eq_true, ite_false, ite_true]
      split_ifs <;> omega
  have r6 : #A₂ ≤ ∑ k ∈ A₂, #(M.filter (Q.Sp k)) := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun k hk => (mem_filter.1 hk).2.2.2.2
  have r2 : ∑ k ∈ A₂, #(M.filter (Q.Sp k)) ≤ (#Nc + #A₁) * 2 + #P₀ := by
    rw [← card_biUnion fun k _ k' _ h => disjoint_left.2 fun g hg hg' =>
      h ((mem_filter.1 hg).2.uniq (mem_filter.1 hg').2)]
    set X := P₀.biUnion fun k => (Q.ends k).filter fun x => Q.Xc Z M k x with hX
    have hXc : #X ≤ #P₀ := by
      refine (card_biUnion_le_card_mul _ _ 1 fun k _ => card_le_one.2 fun x hx y hy => ?_).trans
        (mul_one _).le
      exact (mem_filter.1 hx).2.uniq hM (mem_filter.1 hy).2
    refine le_trans (card_le_card_of_forall_subsingleton (t := (Nc ∪ A₁).biUnion Q.ends ∪ X)
      (fun g x => g ∈ M ∧ ∃ s, 𝓗.pt s g = x) ?_ ?_) ((card_union_le _ _).trans (Nat.add_le_add
        ((ends_biUnion _).trans (Nat.mul_le_mul_right _ (card_union_le _ _))) hXc))
    · intro g hg
      obtain ⟨k, hk, hg⟩ := mem_biUnion.1 hg
      obtain ⟨-, h1, h2, h3, h4⟩ := mem_filter.1 hk
      obtain ⟨hg, hs⟩ := mem_filter.1 hg
      obtain ⟨-, k', -, s, h5, h6, h7⟩ := N.link hM h1 (card_eq_zero.1 h3) hg hs
      refine ⟨𝓗.pt s g, ?_, hg, s, rfl⟩
      by_cases h8 : Clean 𝓗 Z L (Q.P k')
      · by_cases h9 : Q.Ds M k' = ∅
        · refine mem_union_right _ (mem_biUnion.2 ⟨k', mem_filter.2 ⟨mem_univ _, ?_⟩,
            mem_filter.2 ⟨h5, h7 h8 h9⟩⟩)
          exact card_eq_zero.2 (filter_eq_empty_iff.2 fun a ha => N.exc_sp hM h8 h9 (h7 h8 h9) ha)
        · exact mem_union_left _ (mem_biUnion.2 ⟨k', mem_union_right _ (mem_filter.2 ⟨mem_univ _, h8,
            card_eq_zero.2 (filter_eq_empty_iff.2 fun a ha => h6 a ha),
            card_pos.2 (nonempty_iff_ne_empty.2 h9)⟩), h5⟩)
      · exact mem_union_left _ (mem_biUnion.2 ⟨k', mem_union_left _ (mem_filter.2 ⟨mem_univ _, h8⟩),
          h5⟩)
    · rintro x - g ⟨-, hg, s, h2⟩ g' ⟨-, hg', s', h2'⟩
      exact (hM.inj hg hg' (h2.trans h2'.symm)).1
  have r4 : #A₄ ≤ #(Q.Un M) + #(Q.X2 M) * 2 + (#Nc + #A₁ + #A₂ + #P₀) * 2 := by
    set B₀ := univ.filter fun k => #(M.filter (Q.SpF k)) = 0 with hB₀
    have s0 : #B₀ ≤ #Nc + #A₁ + #A₂ + #P₀ := by
      refine le_trans (card_le_card (t := Nc ∪ A₁ ∪ A₂ ∪ P₀) fun k hk => ?_)
        ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
          (Nat.add_le_add_right (card_union_le _ _) _)) _))
      have hk := (mem_filter.1 hk).2
      simp only [hNc, hA₁, hA₂, hP₀, mem_union, mem_filter, mem_univ, true_and, hk]
      by_cases h1 : Clean 𝓗 Z L (Q.P k)
      · simp only [h1, true_and, not_true_eq_false, false_or]; omega
      · simp [h1]
    have s1 : #(A₄.filter fun k => ∃ u ∈ Q.Ds M k, u ∈ Q.Un M) ≤ #(Q.Un M) := by
      refine card_le_card_of_forall_subsingleton (fun k u => u ∈ Q.Ds M k) ?_ ?_
      · intro k hk
        obtain ⟨-, u, h1, h2⟩ := mem_filter.1 hk
        exact ⟨u, h2, h1⟩
      · rintro u - k ⟨-, h⟩ k' ⟨-, h'⟩
        exact Ds.uniq h h'
    have s2 : #(A₄.filter fun k => ∃ a ∈ Q.X2 M, ∃ s, 𝓗.pt s a ∈ Q.Ds M k) ≤ #(Q.X2 M) * 2 := by
      have : #(Q.X2 M ×ˢ (univ : Finset Bool)) = #(Q.X2 M) * 2 := by rw [card_product]; rfl
      rw [← this]
      refine card_le_card_of_forall_subsingleton (fun k x => 𝓗.pt x.2 x.1 ∈ Q.Ds M k) ?_ ?_
      · intro k hk
        obtain ⟨-, a, ha, s, h⟩ := mem_filter.1 hk
        exact ⟨(a, s), mem_product.2 ⟨ha, mem_univ _⟩, h⟩
      · rintro u - k ⟨-, h⟩ k' ⟨-, h'⟩
        exact Ds.uniq h h'
    have s3 : #(A₄.filter fun k => ∃ a ∈ M, ∃ s, 𝓗.pt s a ∈ Q.Ds M k ∧ ¬Q.J (𝓗.pt (!s) a)) ≤
        #B₀ * 2 := by
      refine le_trans (card_le_card_of_forall_subsingleton (t := B₀.biUnion Q.ends)
        (fun k x => ∃ a ∈ M, ∃ s, 𝓗.pt s a ∈ Q.Ds M k ∧ 𝓗.pt (!s) a = x) ?_ ?_) (ends_biUnion _)
      · intro k hk
        obtain ⟨hk, a, ha, s, h, hJ⟩ := mem_filter.1 hk
        obtain ⟨-, h1, h2, h3, h4⟩ := mem_filter.1 hk
        obtain ⟨g, hg⟩ := card_pos.1 h2
        obtain ⟨hg, hF⟩ := mem_filter.1 hg
        obtain ⟨u, hu⟩ := card_eq_one.1 h3
        have : 𝓗.pt s a = u := by rw [hu] at h; simpa using h
        obtain ⟨k', h5, h6⟩ := N.lb hM h1 h4 hg hF ha (this ▸ hu) hJ
        exact ⟨_, mem_biUnion.2 ⟨k', mem_filter.2 ⟨mem_univ _,
          card_eq_zero.2 (filter_eq_empty_iff.2 fun a ha => h6 a ha)⟩, h5⟩, a, ha, s, h, rfl⟩
      · rintro x - k ⟨-, a, ha, s, h1, h2⟩ k' ⟨-, a', ha', s', h1', h2'⟩
        obtain ⟨rfl, h3⟩ := hM.inj ha ha' (h2.trans h2'.symm)
        obtain rfl : s = s' := by simpa using h3
        exact Ds.uniq h1 h1'
    have s4 : A₄ ⊆ (A₄.filter fun k => ∃ u ∈ Q.Ds M k, u ∈ Q.Un M) ∪
        (A₄.filter fun k => ∃ a ∈ Q.X2 M, ∃ s, 𝓗.pt s a ∈ Q.Ds M k) ∪
        (A₄.filter fun k => ∃ a ∈ M, ∃ s, 𝓗.pt s a ∈ Q.Ds M k ∧ ¬Q.J (𝓗.pt (!s) a)) := by
      intro k hk
      obtain ⟨-, h1, h2, h3, h4⟩ := mem_filter.1 hk
      obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < #(Q.Ds M k))
      have huJ := (mem_filter.1 (mem_filter.1 hu).1).1
      by_cases h : ∀ a ∈ M, ∀ s, 𝓗.pt s a ≠ u
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hk, u, hu, mem_filter.2 ⟨huJ, h⟩⟩))
      · push Not at h
        obtain ⟨a, ha, s, rfl⟩ := h
        by_cases h5 : Q.J (𝓗.pt (!s) a)
        · refine mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hk, a, mem_filter.2 ⟨ha, ?_⟩, s,
            hu⟩))
          intro s'
          by_cases hs : s' = s
          · subst hs; exact mem_Jt.1 huJ
          · rw [bool_ne hs]; exact h5
        · exact mem_union_right _ (mem_filter.2 ⟨hk, a, ha, s, hu, h5⟩)
    have := (card_le_card s4).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    omega
  have r5 : #(univ.filter fun k => ¬(Q.K4 Z k ∧ ∃ g ∈ M, Q.SpF k g)) ≤
      #Nc + #A₁ + #A₂ + #P₀ + #A₃ + #A₄ := by
    refine le_trans (card_le_card (t := Nc ∪ A₁ ∪ A₂ ∪ P₀ ∪ A₃ ∪ A₄) fun k hk => ?_) ?_
    · have hk := (mem_filter.1 hk).2
      have a4 := p4 k
      have hk' : 1 ≤ #(M.filter (Q.SpF k)) → ¬Q.K4 Z k := by
        intro h1 h2
        obtain ⟨g, hg⟩ := card_pos.1 h1
        exact hk ⟨h2, g, (mem_filter.1 hg).1, (mem_filter.1 hg).2⟩
      simp only [hNc, hA₁, hA₂, hP₀, hA₃, hA₄, mem_union, mem_filter, mem_univ, true_and]
      by_cases h1 : Clean 𝓗 Z L (Q.P k)
      · simp only [h1, true_and, not_true_eq_false, false_or, forall_const] at a4 ⊢
        by_cases h2 : #(M.filter (Q.SpF k)) = 0
        · omega
        · have h3 := hk' (by omega)
          simp only [h3, not_false_eq_true, and_true]
          omega
      · simp [h1]
    · have := card_union_le (Nc ∪ A₁ ∪ A₂ ∪ P₀ ∪ A₃) A₄
      have := card_union_le (Nc ∪ A₁ ∪ A₂ ∪ P₀) A₃
      have := card_union_le (Nc ∪ A₁ ∪ A₂) P₀
      have := card_union_le (Nc ∪ A₁) A₂
      have := card_union_le Nc A₁
      omega
  omega

end Sys

end Erdos167.WeightedFourColorableStability

end

section

open scoped Classical

set_option linter.unusedSectionVars false

namespace Erdos167.WeightedFourColorableStability

variable {E V : Type*} [Fintype E] {𝓗 : Hyp E V}

namespace Sys

variable {Q : Sys 𝓗} {Z Λ : Finset V} {t L Δ : ℕ} {M : Finset E}

def Op (Q : Sys 𝓗) (Z : Finset V) (u : V) (f : E) : Prop :=
  𝓗.Av Z f ∧ ∃ s, 𝓗.pt s f = u ∧ Q.Fr (𝓗.pt (!s) f)

def Opp (Q : Sys 𝓗) (f g : E) : Prop := ∃ c o, Q.Tch (𝓗.lab f) c o ∧ Q.Tch (𝓗.lab g) c (!o)

theorem Opp.symm {f g : E} (h : Q.Opp f g) : Q.Opp g f := by
  obtain ⟨c, o, h1, h2⟩ := h
  exact ⟨c, !o, h2, by simpa using h1⟩

theorem Op.at {s : Bool} {e f : E} (h : Q.Op Z (𝓗.pt s e) f) :
    𝓗.pt s f = 𝓗.pt s e ∧ Q.Fr (𝓗.pt (!s) f) := by
  obtain ⟨-, s', h1, h2⟩ := h
  obtain rfl := pt_cls h1
  exact ⟨h1, h2⟩

theorem Good.op (hM : MM 𝓗 Z Λ M) {u : V} (h : Q.Good M u) : ∃ a ∈ M, Q.Op Z u a := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, hM.av a ha, h⟩

theorem Env.opt_nm (N : Q.Env Z t L Δ) {c : Option Q.ι} {o : Bool} {e f g : E} {s : Bool}
    (he : Q.On c o e) (hl : 𝓗.lab e ∉ Z)
    (hJ : Q.J (𝓗.pt s e)) (hJ' : Q.J (𝓗.pt (!s) e)) (hf : Q.Op Z (𝓗.pt s e) f)
    (hg : Q.Op Z (𝓗.pt (!s) e) g) : ¬𝓗.Meet f g := by
  obtain ⟨f1, f2⟩ := hf.at
  obtain ⟨g1, g2⟩ := hg.at
  rw [Bool.not_not] at g2
  refine not_meet s ?_ ?_ ?_
  · intro h
    obtain ⟨h, a1, a2, a3⟩ := 𝓗.X' s f1.symm g1.symm h
      (fun h4 => N.C.swap c o e f s he hf.1 h4 f1 hJ' f2)
      (fun h5 => (h5 ▸ f2).not_J hJ') (fun h6 => (h6 ▸ g2).not_J hJ)
    have hAv : 𝓗.Av Z h := by
      intro x hx
      rcases (𝓗.in_iff s _ _).1 hx with rfl | rfl | rfl
      · rw [a1]; exact hl
      · rw [a2]; exact hg.1 _ (𝓗.in_pt _ _)
      · rw [a3]; exact hf.1 _ (𝓗.in_pt _ _)
    have hFr : ∀ s, Q.Fr (𝓗.pt s h) := by
      intro s'
      by_cases hs : s' = s
      · subst hs; rw [a2]; exact g2
      · rw [bool_ne hs, a3]; exact f2
    obtain ⟨k, s', o, h1, -⟩ := N.C.special' (by have := N.hL; omega) hAv fun s => (hFr s).not_J
    exact hFr s' _ _ h1
  · intro h; rw [← h, f1] at g2; exact g2.not_J hJ
  · intro h; rw [h, g1] at f2; exact f2.not_J hJ'

theorem Env.s61 (N : Q.Env Z t L Δ) {c : Option Q.ι} {o : Bool} {e f g : E} {s : Bool}
    (he : Q.On c o e) (hl : 𝓗.lab e ∉ Z)
    (hJ : Q.J (𝓗.pt s e)) (hJ' : Q.J (𝓗.pt (!s) e)) (hf : Q.Op Z (𝓗.pt s e) f)
    (hg : Q.Op Z (𝓗.pt (!s) e) g) (σ : Option Q.ι → Bool) (hσ : σ c = o) :
    (∃ x, Q.Tch (𝓗.lab f) x (σ x)) ∨ ∃ x, Q.Tch (𝓗.lab g) x (σ x) := by
  by_contra! hcon
  obtain ⟨hcf, hcg⟩ := hcon
  have hfg := N.opt_nm he hl hJ hJ' hf hg
  have hne : f ≠ g := fun h => hfg (h ▸ Hyp.Meet.self _)
  have h1 := N.C.gain σ {f, g} (by
    intro a ha b hb hab
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [rfl, (hfg hab).elim, (hfg hab.symm).elim, rfl]) (by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    exacts [hf.1, hg.1]) (by rw [card_pair hne]; have := N.hL; omega)
  have key : ∀ s' a m, 𝓗.pt s' a = 𝓗.pt s' e → Q.Fr (𝓗.pt (!s') a) →
      (∀ x, ¬Q.Tch (𝓗.lab a) x (σ x)) → (∃ x, Q.On x (σ x) m) → 𝓗.Meet a m → m = e := by
    rintro s' a m h2 h3 h4 ⟨x, h5⟩ (h6 | ⟨s'', h6⟩)
    · exact (h4 x ⟨m, h5, .inl h6.symm⟩).elim
    · by_cases hs : s'' = s'
      · subst hs
        obtain ⟨rfl, h7⟩ := On_pt h5 he (h6.symm.trans h2)
        exact h7 hσ
      · rw [bool_ne hs] at h6
        exact (h3 _ _ ⟨m, h5, .inr ⟨_, h6.symm⟩⟩).elim
  have h2 : #(univ.filter fun m => (∃ c, Q.On c (σ c) m) ∧ ∃ a ∈ ({f, g} : Finset E), 𝓗.Meet a m) ≤
      #({e} : Finset E) := by
    refine card_le_card fun m hm => ?_
    obtain ⟨-, hx, a, ha, hma⟩ := mem_filter.1 hm
    simp only [mem_insert, mem_singleton] at ha ⊢
    rcases ha with rfl | rfl
    · exact key s _ m hf.at.1 hf.at.2 hcf hx hma
    · exact key (!s) _ m hg.at.1 hg.at.2 hcg hx hma
  rw [card_pair hne] at h1
  rw [card_singleton] at h2
  omega

theorem opp_of {c : Option Q.ι} {o : Bool} {f g : E}
    (h : ∀ σ : Option Q.ι → Bool, σ c = o → (∃ x, Q.Tch (𝓗.lab f) x (σ x)) ∨
      ∃ x, Q.Tch (𝓗.lab g) x (σ x)) (hf : ¬Q.Tch (𝓗.lab f) c o) (hg : ¬Q.Tch (𝓗.lab g) c o) :
    Q.Opp f g := by
  let σ : Option Q.ι → Bool := fun x => if x = c then o else
    if Q.Tch (𝓗.lab f) x true ∨ Q.Tch (𝓗.lab g) x true then false else true
  have key : ∀ x, Q.Tch (𝓗.lab f) x (σ x) ∨ Q.Tch (𝓗.lab g) x (σ x) → Q.Opp f g := by
    intro x hx
    by_cases h1 : x = c
    · subst h1
      have : σ x = o := by simp [σ]
      rw [this] at hx
      exact (hx.elim hf hg).elim
    · by_cases h2 : Q.Tch (𝓗.lab f) x true ∨ Q.Tch (𝓗.lab g) x true
      · have : σ x = false := by simp only [σ]; rw [ite_eq_right h1, ite_eq_left h2]
        rw [this] at hx
        rcases hx with hx | hx <;> rcases h2 with h2 | h2
        · exact absurd (Tch_uniq (not_J_lab _) hx h2).2 (by simp)
        · exact ⟨x, false, hx, h2⟩
        · exact ⟨x, true, h2, hx⟩
        · exact absurd (Tch_uniq (not_J_lab _) hx h2).2 (by simp)
      · have : σ x = true := by simp only [σ]; rw [ite_eq_right h1, ite_eq_right h2]
        rw [this] at hx
        exact (h2 hx).elim
  rcases h σ (by simp [σ]) with ⟨x, hx⟩ | ⟨x, hx⟩
  exacts [key x (.inl hx), key x (.inr hx)]

structure Ti (Q : Sys 𝓗) (Z : Finset V) (e : E) : Prop where
  l : 𝓗.lab e ∉ Z
  J : ∀ s, Q.J (𝓗.pt s e)
  op : ∀ s, ∃ f, Q.Op Z (𝓗.pt s e) f
  opp : ∀ s f g, Q.Op Z (𝓗.pt s e) f → Q.Op Z (𝓗.pt (!s) e) g → Q.Opp f g

noncomputable def OM (Q : Sys 𝓗) (Z : Finset V) : Finset E :=
  univ.filter fun e => ∃ c o, Q.Out Z c ∧ Q.On c o e

noncomputable def Nt (Q : Sys 𝓗) (Z : Finset V) : Finset E := (Q.OM Z).filter fun e => ¬Q.Ti Z e

def Bad (Q : Sys 𝓗) (Z : Finset V) (e : E) : Prop :=
  𝓗.lab e ∈ Z ∨ ∃ s, ¬(Q.J (𝓗.pt s e) ∧ ∃ f, Q.Op Z (𝓗.pt s e) f)

noncomputable def ph (Q : Sys 𝓗) (Z : Finset V) (c : Option Q.ι) (s : Bool) (u : V) : ℤ :=
  if Q.J u ∧ ∃ f, Q.Op Z u f then
    (if ∃ f, Q.Op Z u f ∧ Q.Tch (𝓗.lab f) c (!s) then 1 else 0) +
    (if ∀ f, Q.Op Z u f → Q.Tch (𝓗.lab f) c (!s) then 1 else 0) +
    (if ∀ f, Q.Op Z u f → ¬Q.Tch (𝓗.lab f) c s then 1 else 0) +
    (if ∃ f, Q.Op Z u f ∧ ¬Q.Tch (𝓗.lab f) c s then 1 else 0)
  else 0

theorem ph_bd (c : Option Q.ι) (s : Bool) (u : V) : 0 ≤ Q.ph Z c s u ∧ Q.ph Z c s u ≤ 4 := by
  unfold ph; split_ifs <;> simp

theorem Env.edge (N : Q.Env Z t L Δ) {c : Option Q.ι} {o : Bool} {e : E} (he : Q.On c o e) :
    (if ¬Q.Ti Z e then 1 else 0 : ℤ) ≤
      Q.ph Z c (!o) (𝓗.pt (!o) e) - Q.ph Z c o (𝓗.pt o e) + 5 * if Q.Bad Z e then 1 else 0 := by
  have b1 := ph_bd (Q := Q) (Z := Z) c (!o) (𝓗.pt (!o) e)
  have b2 := ph_bd (Q := Q) (Z := Z) c o (𝓗.pt o e)
  by_cases hB : Q.Bad Z e
  · simp only [hB, ite_true]
    split_ifs <;> omega
  · simp only [hB, ite_false, mul_zero, add_zero]
    unfold Bad at hB
    push Not at hB
    obtain ⟨hl, hB⟩ := hB
    have hJ := (hB o).1
    have hJ' := (hB (!o)).1
    obtain ⟨f₀, hf₀⟩ := (hB o).2
    obtain ⟨g₀, hg₀⟩ := (hB (!o)).2
    have h61 := fun f g hf hg => N.s61 (f := f) (g := g) he hl hJ hJ' hf hg
    have uq : ∀ {f : E} {o'}, Q.Tch (𝓗.lab f) c o' → ¬Q.Tch (𝓗.lab f) c (!o') := fun h h' => by
      have := (Tch_uniq (not_J_lab _) h h').2; simp at this
    have hP : ∀ f g, Q.Op Z (𝓗.pt o e) f → Q.Op Z (𝓗.pt (!o) e) g → Q.Tch (𝓗.lab f) c (!o) →
        Q.Tch (𝓗.lab g) c o := by
      intro f g hf hg h
      by_contra h'
      obtain ⟨x, o', a, b⟩ := opp_of (h61 f g hf hg) (by simpa using uq h) h'
      obtain ⟨rfl, rfl⟩ := Tch_uniq (not_J_lab _) h a
      rw [Bool.not_not] at b; exact h' b
    have hR : ∀ f g, Q.Op Z (𝓗.pt o e) f → Q.Op Z (𝓗.pt (!o) e) g → Q.Tch (𝓗.lab g) c (!o) →
        Q.Tch (𝓗.lab f) c o := by
      intro f g hf hg h
      by_contra h'
      obtain ⟨x, o', a, b⟩ := opp_of (h61 f g hf hg) h' (by simpa using uq h)
      obtain ⟨rfl, h2⟩ := Tch_uniq (not_J_lab _) h b
      obtain rfl : o = o' := by simpa using h2
      exact h' a
    have e1 : Q.ph Z c o (𝓗.pt o e) =
        (if ∃ f, Q.Op Z (𝓗.pt o e) f ∧ Q.Tch (𝓗.lab f) c (!o) then 1 else 0) +
        (if ∀ f, Q.Op Z (𝓗.pt o e) f → Q.Tch (𝓗.lab f) c (!o) then 1 else 0) +
        (if ∀ f, Q.Op Z (𝓗.pt o e) f → ¬Q.Tch (𝓗.lab f) c o then 1 else 0) +
        (if ∃ f, Q.Op Z (𝓗.pt o e) f ∧ ¬Q.Tch (𝓗.lab f) c o then 1 else 0) :=
      ite_eq_left ⟨hJ, f₀, hf₀⟩
    have e2 : Q.ph Z c (!o) (𝓗.pt (!o) e) =
        (if ∃ f, Q.Op Z (𝓗.pt (!o) e) f ∧ Q.Tch (𝓗.lab f) c o then 1 else 0) +
        (if ∀ f, Q.Op Z (𝓗.pt (!o) e) f → Q.Tch (𝓗.lab f) c o then 1 else 0) +
        (if ∀ f, Q.Op Z (𝓗.pt (!o) e) f → ¬Q.Tch (𝓗.lab f) c (!o) then 1 else 0) +
        (if ∃ f, Q.Op Z (𝓗.pt (!o) e) f ∧ ¬Q.Tch (𝓗.lab f) c (!o) then 1 else 0) := by
      unfold ph
      rw [ite_eq_left ⟨hJ', g₀, hg₀⟩]
      simp only [Bool.not_not]
    have hnt : ¬Q.Ti Z e → ∃ f g, Q.Op Z (𝓗.pt o e) f ∧ Q.Op Z (𝓗.pt (!o) e) g ∧
        (Q.Tch (𝓗.lab f) c o ∧ ¬Q.Tch (𝓗.lab g) c (!o) ∨
          Q.Tch (𝓗.lab g) c o ∧ ¬Q.Tch (𝓗.lab f) c (!o)) := by
      intro hT
      by_contra! hcon
      have hopp : ∀ f g, Q.Op Z (𝓗.pt o e) f → Q.Op Z (𝓗.pt (!o) e) g → Q.Opp f g := by
        intro f g hf hg
        obtain ⟨h1, h2⟩ := hcon f g hf hg
        by_cases h3 : Q.Tch (𝓗.lab f) c o
        · exact ⟨c, o, h3, h1 h3⟩
        · by_cases h4 : Q.Tch (𝓗.lab g) c o
          · exact ⟨c, !o, h2 h4, by simpa using h4⟩
          · exact opp_of (h61 f g hf hg) h3 h4
      refine hT ⟨hl, fun s => (hB s).1, fun s => (hB s).2, fun s f g hf hg => ?_⟩
      by_cases hs : s = o
      · subst hs; exact hopp f g hf hg
      · obtain rfl := bool_ne hs
        rw [Bool.not_not] at hg
        exact (hopp g f hg hf).symm
    rw [e1, e2]
    by_cases hA : ∃ f, Q.Op Z (𝓗.pt o e) f ∧ Q.Tch (𝓗.lab f) c (!o)
    · obtain ⟨f₁, hf₁, hA'⟩ := hA
      have a1 : ∀ g, Q.Op Z (𝓗.pt (!o) e) g → Q.Tch (𝓗.lab g) c o := fun g hg => hP f₁ g hf₁ hg hA'
      have a2 : ∀ g, Q.Op Z (𝓗.pt (!o) e) g → ¬Q.Tch (𝓗.lab g) c (!o) := fun g hg => uq (a1 g hg)
      rw [ite_eq_left (c := ∃ f, Q.Op Z (𝓗.pt (!o) e) f ∧ Q.Tch (𝓗.lab f) c o) ⟨g₀, hg₀, a1 _ hg₀⟩,
        ite_eq_left (c := ∀ f, Q.Op Z (𝓗.pt (!o) e) f → Q.Tch (𝓗.lab f) c o) a1,
        ite_eq_left (c := ∀ f, Q.Op Z (𝓗.pt (!o) e) f → ¬Q.Tch (𝓗.lab f) c (!o)) a2,
        ite_eq_left (c := ∃ f, Q.Op Z (𝓗.pt (!o) e) f ∧ ¬Q.Tch (𝓗.lab f) c (!o)) ⟨g₀, hg₀, a2 _ hg₀⟩]
      by_cases hT : Q.Ti Z e
      · simp only [hT, not_true_eq_false, ite_false]; split_ifs <;> omega
      · obtain ⟨f, g, hf, hg, h | h⟩ := hnt hT
        · rw [ite_eq_right (c := ∀ f, Q.Op Z (𝓗.pt o e) f → ¬Q.Tch (𝓗.lab f) c o)
            (fun h' => h' f hf h.1)]
          split_ifs <;> omega
        · rw [ite_eq_right (c := ∀ f, Q.Op Z (𝓗.pt o e) f → Q.Tch (𝓗.lab f) c (!o))
            (fun h' => h.2 (h' f hf))]
          split_ifs <;> omega
    · have a0 : ¬∀ f, Q.Op Z (𝓗.pt o e) f → Q.Tch (𝓗.lab f) c (!o) := fun h => hA ⟨f₀, hf₀, h _ hf₀⟩
      rw [ite_eq_right hA, ite_eq_right a0]
      by_cases hC : ∃ g, Q.Op Z (𝓗.pt (!o) e) g ∧ Q.Tch (𝓗.lab g) c (!o)
      · obtain ⟨g₁, hg₁, hC'⟩ := hC
        have a1 : ∀ f, Q.Op Z (𝓗.pt o e) f → Q.Tch (𝓗.lab f) c o := fun f hf => hR f g₁ hf hg₁ hC'
        rw [ite_eq_right (c := ∀ f, Q.Op Z (𝓗.pt o e) f → ¬Q.Tch (𝓗.lab f) c o)
            (fun h' => h' f₀ hf₀ (a1 f₀ hf₀)),
          ite_eq_right (c := ∃ f, Q.Op Z (𝓗.pt o e) f ∧ ¬Q.Tch (𝓗.lab f) c o)
            (fun ⟨f, hf, h'⟩ => h' (a1 f hf))]
        by_cases hT : Q.Ti Z e
        · simp only [hT, not_true_eq_false, ite_false]; split_ifs <;> omega
        · obtain ⟨f, g, hf, hg, h | h⟩ := hnt hT
          · rw [ite_eq_left (c := ∃ f, Q.Op Z (𝓗.pt (!o) e) f ∧ ¬Q.Tch (𝓗.lab f) c (!o))
              ⟨g, hg, h.2⟩]
            split_ifs <;> omega
          · rw [ite_eq_left (c := ∃ f, Q.Op Z (𝓗.pt (!o) e) f ∧ Q.Tch (𝓗.lab f) c o) ⟨g, hg, h.1⟩]
            split_ifs <;> omega
      · have a1 : ∀ g, Q.Op Z (𝓗.pt (!o) e) g → ¬Q.Tch (𝓗.lab g) c (!o) := fun g hg h => hC ⟨g, hg, h⟩
        rw [ite_eq_left (c := ∀ f, Q.Op Z (𝓗.pt (!o) e) f → ¬Q.Tch (𝓗.lab f) c (!o)) a1,
          ite_eq_left (c := ∃ f, Q.Op Z (𝓗.pt (!o) e) f ∧ ¬Q.Tch (𝓗.lab f) c (!o)) ⟨g₀, hg₀, a1 _ hg₀⟩]
        by_cases hT : Q.Ti Z e
        · simp only [hT, not_true_eq_false, ite_false]; split_ifs <;> omega
        · obtain ⟨f, g, hf, hg, h | h⟩ := hnt hT
          · rw [ite_eq_right (c := ∀ f, Q.Op Z (𝓗.pt o e) f → ¬Q.Tch (𝓗.lab f) c o)
              (fun h' => h' f hf h.1)]
            split_ifs <;> omega
          · rw [ite_eq_left (c := ∃ f, Q.Op Z (𝓗.pt (!o) e) f ∧ Q.Tch (𝓗.lab f) c o) ⟨g, hg, h.1⟩]
            split_ifs <;> omega

theorem cyc_sum (Q : Sys 𝓗) (s : Bool) (F : V → ℤ) :
    ∑ h ∈ Q.cyc true, F (𝓗.pt s h) = ∑ h ∈ Q.cyc false, F (𝓗.pt s h) := by
  have h1 : ∀ o, ∑ h ∈ Q.cyc o, F (𝓗.pt s h) = ∑ x ∈ (Q.cyc o).image (𝓗.pt s), F x := fun o =>
    (sum_image fun a ha b hb h => Q.cp o s a b ha hb h).symm
  have h2 : ∀ o, (Q.cyc o).image (𝓗.pt s) ⊆ (Q.cyc (!o)).image (𝓗.pt s) := by
    intro o x hx
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hx
    obtain ⟨h', hh', he⟩ := Q.c2 o s h hh
    exact mem_image.2 ⟨h', hh', he⟩
  rw [h1, h1]
  exact congrArg (fun W : Finset V => ∑ x ∈ W, F x) (subset_antisymm (h2 true) (h2 false))

theorem path_sum (Q : Sys 𝓗) (k : Q.ι) (F : Bool → E → ℤ) :
    ∑ o, ∑ e ∈ Q.side (some k) o, F o e =
      ∑ n ∈ range (2 * (Q.P k).j), F ((Q.P k).c n) ((Q.P k).e n) := by
  rw [← sum_fiberwise (range (2 * (Q.P k).j)) (Q.P k).c]
  refine sum_congr rfl fun o _ => ?_
  have : Q.side (some k) o =
      ((range (2 * (Q.P k).j)).filter fun n => (Q.P k).c n = o).image (Q.P k).e := by
    ext h
    simp only [side, mem_filter, mem_univ, true_and, mem_image, mem_range, On]
    constructor
    · rintro ⟨n, hn, rfl, rfl⟩; exact ⟨n, ⟨hn, rfl⟩, rfl⟩
    · rintro ⟨n, ⟨hn, rfl⟩, rfl⟩; exact ⟨n, hn, rfl, rfl⟩
  rw [this, sum_image]
  · exact sum_congr rfl fun n hn => by rw [(mem_filter.1 hn).2]
  · intro n hn n' hn' h
    exact (Q.P k).li _ _ (mem_range.1 (mem_filter.1 hn).1) (mem_range.1 (mem_filter.1 hn').1)
      (congrArg 𝓗.lab h)

theorem tel (c : Option Q.ι) : ∑ o, ∑ e ∈ Q.side c o,
    (Q.ph Z c (!o) (𝓗.pt (!o) e) - Q.ph Z c o (𝓗.pt o e)) = 0 := by
  rcases c with _ | k
  · have h1 : ∀ o, Q.side none o = Q.cyc o := fun o => by ext m; simp [side, On]
    rw [Fintype.sum_bool]
    simp only [h1, sum_sub_distrib, Bool.not_true, Bool.not_false]
    rw [Q.cyc_sum false, Q.cyc_sum true]
    omega
  · rw [Q.path_sum k fun o e => Q.ph Z (some k) (!o) (𝓗.pt (!o) e) - Q.ph Z (some k) o (𝓗.pt o e)]
    have h1 : ∀ n ∈ range (2 * (Q.P k).j),
        Q.ph Z (some k) (!(Q.P k).c n) (𝓗.pt (!(Q.P k).c n) ((Q.P k).e n)) -
          Q.ph Z (some k) ((Q.P k).c n) (𝓗.pt ((Q.P k).c n) ((Q.P k).e n)) =
        (fun n => Q.ph Z (some k) ((Q.P k).c n) ((Q.P k).v n)) (n + 1) -
          (fun n => Q.ph Z (some k) ((Q.P k).c n) ((Q.P k).v n)) n := by
      intro n hn
      have hn := mem_range.1 hn
      rw [(Q.P k).pt0 hn, (Q.P k).pt1 hn, ← (Q.P k).c_succ]
    rw [sum_congr rfl h1]
    refine (sum_range_sub (fun n => Q.ph Z (some k) ((Q.P k).c n) ((Q.P k).v n)) _).trans ?_
    have h2 : ∀ m ≤ 2 * (Q.P k).j, ¬(0 < m ∧ m < 2 * (Q.P k).j) →
        Q.ph Z (some k) ((Q.P k).c m) ((Q.P k).v m) = 0 := by
      intro m hm h
      refine ite_eq_right fun h' => h ?_
      exact ((Vw.self k).J_iff hm).1 h'.1
    rw [h2 _ le_rfl (by omega), h2 0 (by omega) (by omega)]
    rfl

theorem OM_sum (F : E → ℤ) : ∑ e ∈ Q.OM Z, F e =
    ∑ c ∈ univ.filter (Q.Out Z), ∑ o, ∑ e ∈ Q.side c o, F e := by
  have h1 : Q.OM Z = (univ.filter (Q.Out Z)).biUnion fun c => univ.biUnion fun o => Q.side c o := by
    ext e
    simp only [OM, side, mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨c, o, h1, h2⟩; exact ⟨c, h1, o, h2⟩
    · rintro ⟨c, h1, o, h2⟩; exact ⟨c, o, h1, h2⟩
  rw [h1, sum_biUnion]
  · refine sum_congr rfl fun c _ => sum_biUnion ?_
    intro o _ o' _ h
    exact disjoint_left.2 fun e he he' =>
      h (On_uniq (mem_filter.1 he).2 (mem_filter.1 he').2).2
  · intro c _ c' _ h
    refine disjoint_left.2 fun e he he' => ?_
    obtain ⟨o, -, he⟩ := mem_biUnion.1 he
    obtain ⟨o', -, he'⟩ := mem_biUnion.1 he'
    exact h (On_uniq (mem_filter.1 he).2 (mem_filter.1 he').2).1

theorem Env.nt_le (N : Q.Env Z t L Δ) : #(Q.Nt Z) ≤ 5 * #((Q.OM Z).filter (Q.Bad Z)) := by
  have h1 : (#(Q.Nt Z) : ℤ) = ∑ e ∈ Q.OM Z, if ¬Q.Ti Z e then 1 else 0 := by
    rw [Nt, card_filter]; push_cast; rfl
  have h2 : (#((Q.OM Z).filter (Q.Bad Z)) : ℤ) = ∑ e ∈ Q.OM Z, if Q.Bad Z e then 1 else 0 := by
    rw [card_filter]; push_cast; rfl
  have h3 : (#(Q.Nt Z) : ℤ) ≤ 5 * #((Q.OM Z).filter (Q.Bad Z)) := by
    rw [h1, h2, mul_sum, OM_sum, OM_sum]
    refine sum_le_sum fun c _ => ?_
    have h4 : ∑ o, ∑ e ∈ Q.side c o, (if ¬Q.Ti Z e then 1 else 0 : ℤ) ≤ ∑ o, ∑ e ∈ Q.side c o,
        (Q.ph Z c (!o) (𝓗.pt (!o) e) - Q.ph Z c o (𝓗.pt o e) + 5 * if Q.Bad Z e then 1 else 0) :=
      sum_le_sum fun o _ => sum_le_sum fun e he => N.edge (mem_filter.1 he).2
    simp only [sum_add_distrib] at h4
    rw [tel, zero_add] at h4
    exact h4
  omega

theorem mem_le (Q : Sys 𝓗) (Z W : Finset V) :
    #((Q.OM Z).filter fun e => ∃ s, 𝓗.pt s e ∈ W) ≤ #W * 2 := by
  have : #(W ×ˢ (univ : Finset Bool)) = #W * 2 := by rw [card_product]; rfl
  rw [← this]
  refine card_le_card_of_forall_subsingleton
    (fun e x => ∃ c, Q.On c x.2 e ∧ ∃ s, 𝓗.pt s e = x.1) ?_ ?_
  · intro e he
    obtain ⟨he, s, hs⟩ := mem_filter.1 he
    obtain ⟨-, c, o, -, ho⟩ := mem_filter.1 he
    exact ⟨(_, o), mem_product.2 ⟨hs, mem_univ _⟩, c, ho, s, rfl⟩
  · rintro ⟨w, o⟩ - e ⟨-, c, h1, s, h2⟩ e' ⟨-, c', h1', s', h2'⟩
    obtain rfl := pt_cls (h2.trans h2'.symm)
    exact (On_pt h1 h1' (h2.trans h2'.symm)).2 rfl

theorem Env.s63 (N : Q.Env Z t L Δ) : #(Q.Nt Z) ≤ 40 * Q.pp Z + 20 * Δ + 25 * #Z := by
  have h1 := N.nt_le
  obtain ⟨M, hM, hc⟩ := N.exM ∅
  have h2 := N.c43 hM hc ∅ (by simp)
  simp only [card_empty, Nat.add_zero] at h2
  set W := ((Q.OJ Z).filter fun u => ¬Q.Good M u) ∪
    (univ.filter fun k => ¬Q.K4 Z k).biUnion Q.ends with hW
  have h3 : #W ≤ 2 * Q.pp Z + 2 * (Δ + #Z) + Q.pp Z * 2 :=
    (card_union_le _ _).trans (Nat.add_le_add h2 (ends_biUnion _))
  have h4 : #((Q.OM Z).filter fun e => 𝓗.lab e ∈ Z) ≤ #Z := by
    refine card_le_card_of_injOn 𝓗.lab (fun e he => (mem_filter.1 he).2) ?_
    intro e he e' he' h
    obtain ⟨-, c, o, -, ho⟩ := mem_filter.1 (mem_filter.1 he).1
    obtain ⟨-, c', o', -, ho'⟩ := mem_filter.1 (mem_filter.1 he').1
    exact (On_lab ho ho' h).2.2
  have h5 := Q.mem_le Z W
  have h6 : (Q.OM Z).filter (Q.Bad Z) ⊆ ((Q.OM Z).filter fun e => 𝓗.lab e ∈ Z) ∪
      ((Q.OM Z).filter fun e => ∃ s, 𝓗.pt s e ∈ W) := by
    intro e he
    obtain ⟨he, h | ⟨s, h⟩⟩ := mem_filter.1 he
    · exact mem_union_left _ (mem_filter.2 ⟨he, h⟩)
    · refine mem_union_right _ (mem_filter.2 ⟨he, s, ?_⟩)
      obtain ⟨-, c, o, hO, ho⟩ := mem_filter.1 he
      have hT : Q.Tch (𝓗.pt s e) c o := ⟨e, ho, 𝓗.in_pt _ _⟩
      by_cases hJ : Q.J (𝓗.pt s e)
      · refine mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_Jt.2 hJ, c, o, hO, hT⟩, fun h' => ?_⟩)
        obtain ⟨a, -, ha⟩ := h'.op hM
        exact h ⟨hJ, a, ha⟩
      · obtain ⟨k, K, rfl, -⟩ := end_view hJ hT
        exact mem_union_right _ (mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, hO k rfl⟩,
          end_mem hJ hT⟩)
  have h7 := (card_le_card h6).trans (card_union_le _ _)
  omega

noncomputable def Att (Q : Sys 𝓗) (Z : Finset V) (k : Q.ι) : Finset V :=
  (Q.OJ Z).filter fun u => (∃ f, Q.Op Z u f) ∧ ∀ f, Q.Op Z u f → ∃ o, Q.Tch (𝓗.lab f) (some k) o

theorem Att.step {k : Q.ι} {e : E} {s : Bool} (h : 𝓗.pt s e ∈ Q.Att Z k) (he : e ∈ Q.OM Z)
    (hT : Q.Ti Z e) : 𝓗.pt (!s) e ∈ Q.Att Z k := by
  obtain ⟨-, ⟨f, hf⟩, h2⟩ := mem_filter.1 h
  obtain ⟨-, c, o, hO, ho⟩ := mem_filter.1 he
  refine mem_filter.2 ⟨mem_filter.2 ⟨mem_Jt.2 (hT.J _), c, o, hO, e, ho, 𝓗.in_pt _ _⟩, hT.op _,
    fun g hg => ?_⟩
  obtain ⟨c', o', h3, h4⟩ := hT.opp s f g hf hg
  obtain ⟨o'', h5⟩ := h2 f hf
  exact ⟨_, Tch_comp h3 h5 ▸ h4⟩

theorem Att.uniq {k k' : Q.ι} {u : V} (h : u ∈ Q.Att Z k) (h' : u ∈ Q.Att Z k') : k = k' := by
  obtain ⟨-, ⟨f, hf⟩, h2⟩ := mem_filter.1 h
  obtain ⟨o, h3⟩ := h2 f hf
  obtain ⟨o', h4⟩ := (mem_filter.1 h').2.2 f hf
  simpa using Tch_comp h3 h4

theorem J_side {u : V} (h : Q.J u) {c : Option Q.ι} {o : Bool} (hT : Q.Tch u c o) (o' : Bool) :
    ∃ e, Q.On c o' e ∧ ∃ s, 𝓗.pt s e = u := by
  obtain ⟨c', h1, h2⟩ := id h
  obtain rfl := Tch_comp h1 hT
  have h3 : Q.Tch u c' o' := by cases o' <;> assumption
  obtain ⟨e, h4, h5 | h5⟩ := h3
  · exact (not_J_lab e (h5 ▸ h)).elim
  · exact ⟨e, h4, h5⟩

theorem Att.four (C : Q.Ctx Z t) {k : Q.ι} (h : (Q.Att Z k).Nonempty)
    (hT : ∀ e ∈ Q.OM Z, ∀ s, 𝓗.pt s e ∈ Q.Att Z k → Q.Ti Z e) : 4 ≤ #(Q.Att Z k) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨hJ, c, o, hO, ho⟩ := mem_filter.1 (mem_filter.1 hu).1
  have hJ := mem_Jt.1 hJ
  obtain ⟨a, ha, s, rfl⟩ := J_side hJ ho true
  obtain ⟨b, hb, s', h1⟩ := J_side hJ ho false
  obtain rfl := pt_cls h1
  have haM : a ∈ Q.OM Z := mem_filter.2 ⟨mem_univ _, c, true, hO, ha⟩
  have hbM : b ∈ Q.OM Z := mem_filter.2 ⟨mem_univ _, c, false, hO, hb⟩
  have hab : a ≠ b := by
    rintro rfl; exact absurd (On_uniq ha hb).2 (by simp)
  have ha1 := Att.step hu haM (hT a haM _ hu)
  have hb1 := Att.step (h1 ▸ hu) hbM (hT b hbM _ (h1 ▸ hu))
  have hJa := (hT a haM _ hu).J (!s')
  obtain ⟨d, hd, s'', h2⟩ := J_side hJa ⟨a, ha, 𝓗.in_pt _ _⟩ false
  obtain rfl := pt_cls h2
  have hdM : d ∈ Q.OM Z := mem_filter.2 ⟨mem_univ _, c, false, hO, hd⟩
  have hd1 := Att.step (h2 ▸ ha1) hdM (hT d hdM _ (h2 ▸ ha1))
  rw [Bool.not_not] at hd1
  have hda : d ≠ a := by
    rintro rfl; exact absurd (On_uniq ha hd).2 (by simp)
  have two : ∀ x y : E, 𝓗.pt s' x = 𝓗.pt s' y → 𝓗.pt (!s') x = 𝓗.pt (!s') y →
      ∀ s, 𝓗.pt s x = 𝓗.pt s y := by
    intro x y h5 h6 s
    by_cases hs : s = s'
    · rw [hs]; exact h5
    · rw [bool_ne hs]; exact h6
  have n1 : 𝓗.pt s' a ≠ 𝓗.pt s' d := fun h => hda (C.pair _ _ _ _ _ _ hd ha (two _ _ h.symm h2))
  have n2 : 𝓗.pt (!s') a ≠ 𝓗.pt (!s') b := fun h =>
    hab (C.pair _ _ _ _ _ _ ha hb (two _ _ h1.symm h))
  have h4 : ({𝓗.pt s' a, 𝓗.pt s' d, 𝓗.pt (!s') a, 𝓗.pt (!s') b} : Finset V) ⊆ Q.Att Z k := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  refine le_trans (le_of_eq ?_) (card_le_card h4)
  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair n2]
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨𝓗.ptne _ _ _, 𝓗.ptne _ _ _⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨n1, 𝓗.ptne _ _ _, 𝓗.ptne _ _ _⟩

noncomputable def AU (Q : Sys 𝓗) (Z : Finset V) : Finset V :=
  (univ.filter fun k => Q.K4 Z k).biUnion (Q.Att Z)

theorem Env.s64 (N : Q.Env Z t L Δ) : #(Q.AU Z) ≤ 8 * (Q.pp Z + Δ + #Z) + 6 * #(Q.Nt Z) := by
  set F := univ.filter fun k => Q.K4 Z k with hF
  set K₁ := F.filter fun k => ∃ e ∈ Q.Nt Z, ∃ s, 𝓗.pt s e ∈ Q.Att Z k with hK₁
  set K₂ := F.filter fun k => 4 ≤ #(Q.Att Z k) with hK₂
  have h1 : #(Q.AU Z) ≤ ∑ k ∈ F, #(Q.Att Z k) := card_biUnion_le
  have h2 : ∑ k ∈ F, #(Q.Att Z k) ≤ 3 * #K₁ + ∑ k ∈ K₂, #(Q.Att Z k) := by
    rw [hK₁, hK₂, card_filter, mul_sum, sum_filter (fun k => 4 ≤ #(Q.Att Z k)), ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    by_cases h3 : 4 ≤ #(Q.Att Z k)
    · simp only [h3, ite_true]; omega
    · simp only [h3, ite_false]
      by_cases h4 : (Q.Att Z k).Nonempty
      · have h5 : ∃ e ∈ Q.Nt Z, ∃ s, 𝓗.pt s e ∈ Q.Att Z k := by
          by_contra! h5
          refine h3 (Att.four N.C h4 fun e he s hs => ?_)
          by_contra h6
          exact h5 e (mem_filter.2 ⟨he, h6⟩) s hs
        simp only [h5, ite_true]; omega
      · rw [not_nonempty_iff_eq_empty.1 h4]; simp
  have h3 : #K₁ ≤ #(Q.Nt Z) * 2 := by
    have : #(Q.Nt Z ×ˢ (univ : Finset Bool)) = #(Q.Nt Z) * 2 := by rw [card_product]; rfl
    rw [← this]
    refine card_le_card_of_forall_subsingleton (fun k x => 𝓗.pt x.2 x.1 ∈ Q.Att Z k) ?_ ?_
    · intro k hk
      obtain ⟨-, e, he, s, h⟩ := mem_filter.1 hk
      exact ⟨(e, s), mem_product.2 ⟨he, mem_univ _⟩, h⟩
    · rintro x - k ⟨-, h⟩ k' ⟨-, h'⟩
      exact Att.uniq h h'
  set Λ := K₂.biUnion fun k => (range (2 * (Q.P k).j)).image fun n => 𝓗.lab ((Q.P k).e n) with hΛ
  have h4 : #Λ ≤ #K₂ * 2 := by
    refine card_biUnion_le_card_mul _ _ _ fun k hk => card_image_le.trans ?_
    have := (mem_filter.1 (mem_filter.1 hk).1).2.1
    rw [card_range]; omega
  obtain ⟨M, hM, hc⟩ := N.exM Λ
  have h5 := N.c43 hM hc K₂ (fun k hk => ⟨(mem_filter.1 (mem_filter.1 hk).1).2, fun n hn =>
    mem_biUnion.2 ⟨k, hk, mem_image.2 ⟨n, mem_range.2 hn, rfl⟩⟩⟩)
  have h6 : ∑ k ∈ K₂, #(Q.Att Z k) ≤ #((Q.OJ Z).filter fun u => ¬Q.Good M u) := by
    rw [← card_biUnion]
    · refine card_le_card fun u hu => ?_
      obtain ⟨k, hk, hu⟩ := mem_biUnion.1 hu
      obtain ⟨h7, -, h8⟩ := mem_filter.1 hu
      refine mem_filter.2 ⟨h7, fun h9 => ?_⟩
      obtain ⟨a, ha, h10⟩ := h9.op hM
      obtain ⟨o, h11⟩ := h8 a h10
      obtain ⟨n, hn, h12, -⟩ := (Vw.self k).of_tch_lab h11
      refine hM.l a ha ?_
      rw [h12]
      exact mem_biUnion.2 ⟨k, hk, mem_image.2 ⟨n, mem_range.2 hn, rfl⟩⟩
    · intro k _ k' _ h
      exact disjoint_left.2 fun u hu hu' => h (Att.uniq hu hu')
  have h7 : #K₂ * 4 ≤ ∑ k ∈ K₂, #(Q.Att Z k) := by
    rw [← sum_const_nat (f := fun _ => 4) fun _ _ => rfl]
    exact sum_le_sum fun k hk => (mem_filter.1 hk).2
  omega

end Sys

end Erdos167.WeightedFourColorableStability

end

section

open scoped Classical

set_option linter.unusedSectionVars false

namespace Erdos167.WeightedFourColorableStability

variable {E V : Type*} [Fintype E] {𝓗 : Hyp E V}

namespace Sys

variable {Q : Sys 𝓗} {Z Λ : Finset V} {t L Δ : ℕ} {M : Finset E}

theorem Env.nogain (N : Q.Env Z t L Δ) (σ : Option Q.ι → Bool) (A B : Finset E)
    (hA : ∀ a ∈ A, ∀ b ∈ A, 𝓗.Meet a b → a = b) (hAv : ∀ a ∈ A, 𝓗.Av Z a) (ht : #A ≤ t)
    (hB : ∀ m ∈ B, ∃ x, Q.On x (σ x) m)
    (h : ∀ a ∈ A, ∃ s, Q.Fr (𝓗.pt (!s) a) ∧ (∃ m ∈ B, 𝓗.pt s m = 𝓗.pt s a) ∧
      ((∃ m ∈ B, 𝓗.lab m = 𝓗.lab a) ∨ ∀ x, ¬Q.Tch (𝓗.lab a) x (σ x))) : #A ≤ #B := by
  refine (N.C.gain σ A hA hAv ht).trans (card_le_card fun n hn => ?_)
  obtain ⟨-, ⟨x, hx⟩, a, ha, hm⟩ := mem_filter.1 hn
  obtain ⟨s, h1, ⟨m, hmB, h2⟩, h3⟩ := h a ha
  obtain ⟨y, hy⟩ := hB m hmB
  rcases hm with hm | ⟨s', hm⟩
  · rcases h3 with ⟨m', hm', h4⟩ | h3
    · obtain ⟨y', hy'⟩ := hB m' hm'
      rw [(On_lab hx hy' (hm.symm.trans h4.symm)).2.2]; exact hm'
    · exact (h3 x ⟨n, hx, .inl hm.symm⟩).elim
  · by_cases hs : s' = s
    · subst hs
      obtain ⟨rfl, h5⟩ := On_pt hx hy (hm.symm.trans h2.symm)
      rw [h5 rfl]; exact hmB
    · rw [bool_ne hs] at hm
      exact (h1 _ _ ⟨n, hx, .inr ⟨_, hm.symm⟩⟩).elim

theorem Env.nogainL (N : Q.Env Z t L Δ) (σ : Option Q.ι → Bool) (X : List E) (B : Finset E)
    (hP : X.Pairwise fun a b => ¬𝓗.Meet a b) (hAv : ∀ a ∈ X, 𝓗.Av Z a) (ht : X.length ≤ t)
    (hB : ∀ m ∈ B, ∃ x, Q.On x (σ x) m)
    (h : ∀ a ∈ X, ∃ s, Q.Fr (𝓗.pt (!s) a) ∧ (∃ m ∈ B, 𝓗.pt s m = 𝓗.pt s a) ∧
      ((∃ m ∈ B, 𝓗.lab m = 𝓗.lab a) ∨ ∀ x, ¬Q.Tch (𝓗.lab a) x (σ x))) : X.length ≤ #B := by
  have hXn : X.Nodup := hP.imp fun {a b} h h' => h (by rw [h']; exact Hyp.Meet.self _)
  rw [← List.toFinset_card_of_nodup hXn] at ht ⊢
  refine N.nogain σ _ B ?_ (fun a ha => hAv a (List.mem_toFinset.1 ha)) ht hB
    fun a ha => h a (List.mem_toFinset.1 ha)
  intro a ha b hb hab
  by_contra hne
  have : Std.Symm fun a b => ¬𝓗.Meet a b := ⟨fun _ _ h h' => h h'.symm⟩
  exact hP.forall (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) hne hab

theorem nm2 {a b : E} {s s' : Bool} (ha : Q.J (𝓗.pt s a)) (ha' : Q.Fr (𝓗.pt (!s) a))
    (hb : Q.J (𝓗.pt s' b)) (hb' : Q.Fr (𝓗.pt (!s') b)) (h1 : 𝓗.lab a ≠ 𝓗.lab b)
    (h2 : 𝓗.pt s a ≠ 𝓗.pt s' b) (h3 : 𝓗.pt (!s) a ≠ 𝓗.pt (!s') b) : ¬𝓗.Meet a b := by
  rintro (h | ⟨r, h⟩)
  · exact h1 h
  · by_cases hs : s' = s
    · subst hs
      by_cases hr : r = s'
      · subst hr; exact h2 h
      · rw [bool_ne hr] at h; exact h3 h
    · obtain rfl := bool_ne hs
      rw [Bool.not_not] at hb'
      by_cases hr : r = s
      · subst hr; rw [h] at ha; exact hb'.not_J ha
      · rw [bool_ne hr] at h; rw [h] at ha'; exact ha'.not_J hb

theorem no_side {g : E} {x y : Option Q.ι} {o : Bool} (h : Q.Tch (𝓗.lab g) x (!o)) :
    ¬Q.Tch (𝓗.lab g) y o := fun h' => by
  have := (Tch_uniq (not_J_lab _) h h').2; simp at this

theorem lab_side {g g' : E} {x y : Option Q.ι} {o : Bool} (h : Q.Tch (𝓗.lab g) x o)
    (h' : Q.Tch (𝓗.lab g') y (!o)) : 𝓗.lab g ≠ 𝓗.lab g' := fun hh => no_side h' (hh ▸ h)

theorem Ti.lab_ne (C : Q.Ctx Z t) {x : Option Q.ι} {o : Bool} {e c : E} {r : Bool}
    (he : Q.On x o e) (hT : Q.Ti Z e) (hc : Q.Op Z (𝓗.pt r e) c) : 𝓗.lab c ≠ 𝓗.lab e :=
  fun h => C.swap _ _ _ _ _ he hc.1 h hc.at.1 (hT.J _) hc.at.2

theorem Env.clash (N : Q.Env Z t L Δ) {e a m f c d : E} {x y z : Option Q.ι} {o s r : Bool}
    (he : Q.On x o e) (hT : Q.Ti Z e) (hc : Q.Op Z (𝓗.pt r e) c) (hd : Q.Op Z (𝓗.pt (!r) e) d)
    (hcT : Q.Tch (𝓗.lab c) z o) (hdT : Q.Tch (𝓗.lab d) z (!o))
    (hm : Q.On y o m) (hmT : Q.Ti Z m) (ha : Q.Op Z (𝓗.pt s m) a) (hf : Q.Op Z (𝓗.pt (!s) m) f)
    (hae : 𝓗.lab a = 𝓗.lab e) (hfd : 𝓗.lab f ≠ 𝓗.lab d) (h1 : 𝓗.pt (!s) a ≠ 𝓗.pt (!r) c)
    (h2 : 𝓗.pt (!s) a ≠ 𝓗.pt r d) (h3 : 𝓗.pt s f ≠ 𝓗.pt (!r) c) (h4 : 𝓗.pt s f ≠ 𝓗.pt r d) :
    False := by
  obtain ⟨a1, a2⟩ := ha.at
  obtain ⟨f1, f2⟩ := hf.at
  obtain ⟨c1, c2⟩ := hc.at
  obtain ⟨d1, d2⟩ := hd.at
  have hme : m ≠ e := by
    rintro rfl
    exact hmT.lab_ne N.C hm ha hae
  have haT : Q.Tch (𝓗.lab a) x o := hae ▸ ⟨e, he, 𝓗.in_lab _⟩
  have hfT : Q.Tch (𝓗.lab f) x (!o) := by
    obtain ⟨x', o', p1, p2⟩ := hmT.opp s a f ha hf
    obtain ⟨rfl, rfl⟩ := Tch_uniq (not_J_lab _) p1 haT
    exact p2
  obtain ⟨e', he', hec⟩ := Tch_lab hcT
  have hlc := hT.lab_ne N.C he hc
  have ppt : ∀ s r, 𝓗.pt s m ≠ 𝓗.pt r e := by
    intro s r h
    obtain rfl := pt_cls h
    exact hme ((On_pt hm he h).2 rfl)
  have Ja : Q.J (𝓗.pt s a) := a1 ▸ hmT.J s
  have Jf : Q.J (𝓗.pt (!s) f) := f1 ▸ hmT.J _
  have Jc : Q.J (𝓗.pt r c) := c1 ▸ hT.J r
  have Jd : Q.J (𝓗.pt (!r) d) := d1 ▸ hT.J _
  have n1 := N.opt_nm hm hmT.l (hmT.J s) (hmT.J _) ha hf
  have n2 := N.opt_nm he hT.l (hT.J r) (hT.J _) hc hd
  have n3 : ¬𝓗.Meet a c := nm2 Ja a2 Jc c2 (hae ▸ hlc.symm) (by rw [a1, c1]; exact ppt _ _) h1
  have n4 : ¬𝓗.Meet a d := nm2 Ja a2 Jd d2 (lab_side haT hdT) (by rw [a1, d1]; exact ppt _ _)
    (by rw [Bool.not_not]; exact h2)
  have n5 : ¬𝓗.Meet f c := nm2 Jf f2 Jc c2 (lab_side hcT hfT).symm (by rw [f1, c1]; exact ppt _ _)
    (by rw [Bool.not_not]; exact h3)
  have n6 : ¬𝓗.Meet f d := nm2 Jf f2 Jd d2 hfd (by rw [f1, d1]; exact ppt _ _)
    (by rw [Bool.not_not, Bool.not_not]; exact h4)
  have h := N.nogainL (fun _ => o) [a, f, c, d] {e, m, e'}
    (.cons (by simp [n1, n3, n4]) (.cons (by simp [n5, n6]) (.cons (by simp [n2])
      (.cons (by simp) .nil))))
    (by simpa using ⟨ha.1, hf.1, hc.1, hd.1⟩)
    (by have := N.hL; have := N.h1; simp only [List.length_cons, List.length_nil]; omega)
    (by
      intro n hn
      simp only [mem_insert, mem_singleton] at hn
      rcases hn with rfl | rfl | rfl
      exacts [⟨_, he⟩, ⟨_, hm⟩, ⟨_, he'⟩])
    (by
      intro n hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl
      · exact ⟨s, a2, ⟨m, by simp, a1.symm⟩, .inl ⟨e, by simp, hae.symm⟩⟩
      · exact ⟨!s, f2, ⟨m, by simp, f1.symm⟩, .inr fun _ => no_side hfT⟩
      · exact ⟨r, c2, ⟨e, by simp, c1.symm⟩, .inl ⟨e', by simp, hec⟩⟩
      · exact ⟨!r, d2, ⟨e, by simp, d1.symm⟩, .inr fun _ => no_side hdT⟩)
  have h' : #({e, m, e'} : Finset E) ≤ 3 := card_le_three
  simp only [List.length_cons, List.length_nil] at h
  omega

theorem Ti.split {e : E} (hT : Q.Ti Z e) (o : Bool) : ∃ r c d z, Q.Op Z (𝓗.pt r e) c ∧
    Q.Op Z (𝓗.pt (!r) e) d ∧ Q.Tch (𝓗.lab c) z o ∧ Q.Tch (𝓗.lab d) z (!o) := by
  obtain ⟨f, hf⟩ := hT.op true
  obtain ⟨g, hg⟩ := hT.op false
  obtain ⟨x, o', h1, h2⟩ := hT.opp true f g hf hg
  by_cases h : o' = o
  · subst h; exact ⟨true, f, g, x, hf, hg, h1, h2⟩
  · obtain rfl := bool_ne h
    exact ⟨false, g, f, x, hg, hf, by simpa using h2, h1⟩

noncomputable def pc (Q : Sys 𝓗) (Z : Finset V) (M : Finset E) (e : E) : Finset E :=
  M.filter fun a => 𝓗.lab a = 𝓗.lab e ∧ ∃ s, 𝓗.pt s a ∈ Q.OJ Z ∧ Q.Fr (𝓗.pt (!s) a)

noncomputable def Pop (Q : Sys 𝓗) (Z : Finset V) (M : Finset E) : Finset E :=
  (Q.OM Z).filter fun e => Q.Ti Z e ∧ 12 ≤ #(Q.pc Z M e)

theorem OM.lab {e e' : E} (he : e ∈ Q.OM Z) (he' : e' ∈ Q.OM Z) (h : 𝓗.lab e = 𝓗.lab e') :
    e = e' := by
  obtain ⟨-, c, o, -, ho⟩ := mem_filter.1 he
  obtain ⟨-, c', o', -, ho'⟩ := mem_filter.1 he'
  exact (On_lab ho ho' h).2.2

theorem Env.s71 (N : Q.Env Z t L Δ) (hM : MM 𝓗 Z Λ M) :
    ∑ e ∈ Q.Pop Z M, #(Q.pc Z M e) ≤ 6 * #(Q.Nt Z) + 12 * Q.pp Z + 12 * (Δ + #Z) := by
  have h0 : ∀ e, ∃ x o r c d z, e ∈ Q.Pop Z M → Q.On x o e ∧ Q.Op Z (𝓗.pt r e) c ∧
      Q.Op Z (𝓗.pt (!r) e) d ∧ Q.Tch (𝓗.lab c) z o ∧ Q.Tch (𝓗.lab d) z (!o) := by
    intro e
    by_cases he : e ∈ Q.Pop Z M
    · obtain ⟨h1, h2, -⟩ := mem_filter.1 he
      obtain ⟨-, x, o, -, h3⟩ := mem_filter.1 h1
      obtain ⟨r, c, d, z, h4⟩ := h2.split o
      exact ⟨x, o, r, c, d, z, fun _ => ⟨h3, h4⟩⟩
    · exact ⟨none, true, true, e, e, none, fun h => (he h).elim⟩
  choose x o r c d z hh using h0
  set Λ₂ := (Q.Pop Z M).image fun e => 𝓗.lab (d e) with hΛ
  obtain ⟨M₂, hM₂, hc₂⟩ := N.exM Λ₂
  have hW := N.c43 hM₂ hc₂ ∅ (by simp)
  set W := (Q.OJ Z).filter fun u => ¬Q.Good M₂ u with hWd
  have hΛc : #Λ₂ ≤ #(Q.Pop Z M) := card_image_le
  have hdis : ∀ p : E → Prop, ∑ e ∈ Q.Pop Z M, #((Q.pc Z M e).filter p) ≤ #(M.filter p) := by
    intro p
    rw [← card_biUnion]
    · refine card_le_card fun a ha => ?_
      obtain ⟨e, -, ha⟩ := mem_biUnion.1 ha
      obtain ⟨ha, hp⟩ := mem_filter.1 ha
      exact mem_filter.2 ⟨(mem_filter.1 ha).1, hp⟩
    · intro e he e' he' hne
      refine disjoint_left.2 fun a ha ha' => hne ?_
      exact OM.lab (mem_filter.1 he).1 (mem_filter.1 he').1
        ((mem_filter.1 (mem_filter.1 ha).1).2.1.symm.trans (mem_filter.1 (mem_filter.1 ha').1).2.1)
  obtain ⟨p₁, hp₁⟩ : ∃ p : E → Prop, ∀ a, p a ↔ ∃ m ∈ Q.Nt Z, ∃ s, 𝓗.pt s a = 𝓗.pt s m :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ p : E → Prop, ∀ a, p a ↔ ∃ w ∈ W, ∃ o' y m s, Q.On y o' m ∧
    𝓗.pt (!s) m = w ∧ 𝓗.pt s m = 𝓗.pt s a := ⟨_, fun _ => Iff.rfl⟩
  have b1 : #(M.filter p₁) ≤ #(Q.Nt Z) * 2 := by
    have : #(Q.Nt Z ×ˢ (univ : Finset Bool)) = #(Q.Nt Z) * 2 := by rw [card_product]; rfl
    rw [← this]
    refine card_le_card_of_forall_subsingleton (fun a x => 𝓗.pt x.2 a = 𝓗.pt x.2 x.1) ?_ ?_
    · intro a ha
      obtain ⟨m, hm, s, h⟩ := (hp₁ a).1 (mem_filter.1 ha).2
      exact ⟨(m, s), mem_product.2 ⟨hm, mem_univ _⟩, h⟩
    · rintro x - a ⟨ha, h⟩ a' ⟨ha', h'⟩
      exact hM.i a (mem_filter.1 ha).1 a' (mem_filter.1 ha').1 _ (h.trans h'.symm)
  have b2 : #(M.filter p₂) ≤ #W * 2 := by
    have : #(W ×ˢ (univ : Finset Bool)) = #W * 2 := by rw [card_product]; rfl
    rw [← this]
    refine card_le_card_of_forall_subsingleton (fun a x => ∃ y m s, Q.On y x.2 m ∧
      𝓗.pt (!s) m = x.1 ∧ 𝓗.pt s m = 𝓗.pt s a) ?_ ?_
    · intro a ha
      obtain ⟨w, hw, o', h⟩ := (hp₂ a).1 (mem_filter.1 ha).2
      exact ⟨(w, o'), mem_product.2 ⟨hw, mem_univ _⟩, h⟩
    · rintro x - a ⟨ha, y, m, s, h1, h2, h3⟩ a' ⟨ha', y', m', s', h1', h2', h3'⟩
      have hs := pt_cls (h2.trans h2'.symm)
      obtain rfl : s = s' := by simpa using hs
      obtain rfl := (On_pt h1 h1' (h2.trans h2'.symm)).2 rfl
      exact hM.i a (mem_filter.1 ha).1 a' (mem_filter.1 ha').1 _ (h3.symm.trans h3')
  have b3 : ∀ e ∈ Q.Pop Z M, #((Q.pc Z M e).filter fun a => ¬p₁ a ∧ ¬p₂ a) ≤ 4 := by
    intro e he
    obtain ⟨g1, g2, g3, g4, g5⟩ := hh e he
    obtain ⟨-, hT, -⟩ := mem_filter.1 he
    set T : Finset V := {𝓗.pt (!r e) (c e), 𝓗.pt (r e) (d e)} with hTd
    have hTc : #T ≤ 2 := card_le_two
    have k1 : #(M.filter fun a => ∃ w ∈ T, ∃ s, 𝓗.pt s a = w) ≤ #T := by
      refine card_le_card_of_forall_subsingleton (fun a w => ∃ s, 𝓗.pt s a = w) ?_ ?_
      · intro a ha; exact (mem_filter.1 ha).2
      · rintro w - a ⟨ha, s, h⟩ a' ⟨ha', s', h'⟩
        exact (hM.inj (mem_filter.1 ha).1 (mem_filter.1 ha').1 (h.trans h'.symm)).1
    have k2 : #(M.filter fun a => ∃ w ∈ T, ∃ f ∈ M₂, ∃ s m y, 𝓗.pt s f = w ∧ Q.On y (o e) m ∧
        𝓗.pt (!s) m = 𝓗.pt (!s) f ∧ 𝓗.pt s m = 𝓗.pt s a) ≤ #T := by
      refine card_le_card_of_forall_subsingleton (fun a w => ∃ f ∈ M₂, ∃ s m y, 𝓗.pt s f = w ∧
        Q.On y (o e) m ∧ 𝓗.pt (!s) m = 𝓗.pt (!s) f ∧ 𝓗.pt s m = 𝓗.pt s a) ?_ ?_
      · intro a ha; exact (mem_filter.1 ha).2
      · rintro w - a ⟨ha, f, hf, s, m, y, h1, h2, h3, h4⟩ a' ⟨ha', f', hf', s', m', y', h1', h2',
          h3', h4'⟩
        obtain ⟨rfl, rfl⟩ := hM₂.inj hf hf' (h1.trans h1'.symm)
        obtain rfl := (On_pt h2 h2' (h3.trans h3'.symm)).2 rfl
        exact hM.i a (mem_filter.1 ha).1 a' (mem_filter.1 ha').1 _ (h4.symm.trans h4')
    refine le_trans (card_le_card fun a ha => ?_) ((card_union_le _ _).trans
      (Nat.add_le_add (k1.trans hTc) (k2.trans hTc)))
    obtain ⟨ha, hp1, hp2⟩ := mem_filter.1 ha
    obtain ⟨haM, hae, s, hu, hfr⟩ := mem_filter.1 ha
    obtain ⟨hJ, y, o', hO, ho'⟩ := mem_filter.1 hu
    have hJ := mem_Jt.1 hJ
    obtain ⟨m, hm, s', hs'⟩ := J_side hJ ho' (o e)
    obtain rfl := pt_cls hs'
    have hmO : m ∈ Q.OM Z := mem_filter.2 ⟨mem_univ _, y, _, hO, hm⟩
    have hmT : Q.Ti Z m := by
      by_contra h
      exact hp1 ((hp₁ a).2 ⟨m, mem_filter.2 ⟨hmO, h⟩, _, hs'.symm⟩)
    have hz : Q.Good M₂ (𝓗.pt (!s') m) := by
      by_contra h
      exact hp2 ((hp₂ a).2 ⟨_, mem_filter.2 ⟨mem_filter.2 ⟨mem_Jt.2 (hmT.J _), y, _, hO, m, hm,
        𝓗.in_pt _ _⟩, h⟩, _, y, m, s', hm, rfl, hs'⟩)
    obtain ⟨f, hf, hfO⟩ := hz.op hM₂
    have hf1 := hfO.at
    rw [Bool.not_not] at hf1
    by_contra hcon
    simp only [mem_union, mem_filter, haM, true_and, not_or, hTd, mem_insert, mem_singleton,
      exists_eq_or_imp, exists_eq_left, not_exists, not_and] at hcon
    obtain ⟨⟨q1, q2⟩, q3⟩ := hcon
    refine N.clash g1 hT g2 g3 g4 g5 hm hmT ⟨hM.av a haM, s', hs'.symm, hfr⟩ hfO hae ?_ (q1 _) (q2 _)
      ?_ ?_
    · intro h
      exact hM₂.l f hf (h ▸ mem_image.2 ⟨e, he, rfl⟩)
    · intro h
      exact q3.1 f hf s' m y h hm hf1.1.symm hs'
    · intro h
      exact q3.2 f hf s' m y h hm hf1.1.symm hs'
  have b4 : ∑ e ∈ Q.Pop Z M, #(Q.pc Z M e) ≤ ∑ e ∈ Q.Pop Z M, (#((Q.pc Z M e).filter p₁) +
      #((Q.pc Z M e).filter p₂) + 4) := by
    refine sum_le_sum fun e he => ?_
    have h1 := b3 e he
    have h2 : Q.pc Z M e ⊆ (Q.pc Z M e).filter p₁ ∪ (Q.pc Z M e).filter p₂ ∪
        (Q.pc Z M e).filter fun a => ¬p₁ a ∧ ¬p₂ a := by
      intro a ha
      by_cases h3 : p₁ a
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨ha, h3⟩))
      · by_cases h4 : p₂ a
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨ha, h4⟩))
        · exact mem_union_right _ (mem_filter.2 ⟨ha, h3, h4⟩)
    have h3 := (card_le_card h2).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    omega
  rw [sum_add_distrib, sum_add_distrib, sum_const_nat fun _ _ => rfl] at b4
  have b5 := hdis p₁
  have b6 := hdis p₂
  have b7 : #(Q.Pop Z M) * 12 ≤ ∑ e ∈ Q.Pop Z M, #(Q.pc Z M e) := by
    rw [← sum_const_nat (f := fun _ => 12) fun _ _ => rfl]
    exact sum_le_sum fun e he => (mem_filter.1 he).2.2
  rw [card_empty] at hW
  omega

end Sys

end Erdos167.WeightedFourColorableStability

end

section

open scoped Classical

set_option linter.unusedSectionVars false

namespace Erdos167.WeightedFourColorableStability

variable {E V : Type*} [Fintype E] {𝓗 : Hyp E V}

namespace Sys

variable {Q : Sys 𝓗} {Z Λ : Finset V} {t L Δ : ℕ} {M : Finset E}

noncomputable def PW (Q : Sys 𝓗) (Z : Finset V) (M : Finset E) : Finset V :=
  (Q.OJ Z).filter fun u => ∃ a ∈ M, ∃ s, 𝓗.pt s a = u ∧ Q.Fr (𝓗.pt (!s) a) ∧
    ∃ e ∈ Q.Pop Z M, 𝓗.lab a = 𝓗.lab e

structure Exc (Q : Sys 𝓗) (Z : Finset V) (M : Finset E) (e : E) : Prop where
  o : e ∈ Q.OM Z
  T : Q.Ti Z e
  g : ∀ s, Q.Good M (𝓗.pt s e)
  a : ∀ s, 𝓗.pt s e ∉ Q.AU Z
  p : ∀ s, 𝓗.pt s e ∉ Q.PW Z M

theorem Ti.oj {e : E} (hT : Q.Ti Z e) (he : e ∈ Q.OM Z) (s : Bool) : 𝓗.pt s e ∈ Q.OJ Z := by
  obtain ⟨-, c, o, hO, ho⟩ := mem_filter.1 he
  exact mem_filter.2 ⟨mem_Jt.2 (hT.J s), c, o, hO, e, ho, 𝓗.in_pt _ _⟩

theorem PW_le (Q : Sys 𝓗) (Z : Finset V) (M : Finset E) :
    #(Q.PW Z M) ≤ ∑ e ∈ Q.Pop Z M, #(Q.pc Z M e) := by
  refine le_trans (card_le_card_of_forall_subsingleton (t := (Q.Pop Z M).biUnion (Q.pc Z M))
    (fun u a => Q.J u ∧ ∃ s, 𝓗.pt s a = u ∧ Q.Fr (𝓗.pt (!s) a)) ?_ ?_) card_biUnion_le
  · intro u hu
    obtain ⟨hu, a, ha, s, h1, h2, e, he, h3⟩ := mem_filter.1 hu
    exact ⟨a, mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨ha, h3, s, h1 ▸ hu, h2⟩⟩,
      mem_Jt.1 (mem_filter.1 hu).1, s, h1, h2⟩
  · rintro a - u ⟨-, h1, s, rfl, h2⟩ u' ⟨-, h1', s', rfl, h2'⟩
    by_cases hs : s = s'
    · rw [hs]
    · rw [bool_ne hs] at h1; exact (h2'.not_J h1).elim

noncomputable def Ne (Q : Sys 𝓗) (Z : Finset V) (M : Finset E) : Finset E :=
  (Q.OM Z).filter fun e => ¬Q.Exc Z M e

theorem Ne_le (Q : Sys 𝓗) (Z : Finset V) (M : Finset E) : #(Q.Ne Z M) ≤ #(Q.Nt Z) +
    (#((Q.OJ Z).filter fun u => ¬Q.Good M u) + #(Q.AU Z) + #(Q.PW Z M)) * 2 := by
  set W := ((Q.OJ Z).filter fun u => ¬Q.Good M u) ∪ Q.AU Z ∪ Q.PW Z M with hW
  have h1 : #W ≤ #((Q.OJ Z).filter fun u => ¬Q.Good M u) + #(Q.AU Z) + #(Q.PW Z M) :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have h2 : Q.Ne Z M ⊆ Q.Nt Z ∪ (Q.OM Z).filter fun e => ∃ s, 𝓗.pt s e ∈ W := by
    intro e he
    obtain ⟨he, hx⟩ := mem_filter.1 he
    by_cases hT : Q.Ti Z e
    · refine mem_union_right _ (mem_filter.2 ⟨he, ?_⟩)
      by_contra! hcon
      simp only [hW, mem_union, not_or, mem_filter, not_and, not_not] at hcon
      exact hx ⟨he, hT, fun s => (hcon s).1.1 (hT.oj he s), fun s => (hcon s).1.2,
        fun s => (hcon s).2⟩
    · exact mem_union_left _ (mem_filter.2 ⟨he, hT⟩)
  exact (card_le_card h2).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((Q.mem_le Z W).trans (Nat.mul_le_mul_right _ h1)) _))

theorem Exc.own (hM : MM 𝓗 Z Λ M) (hΛ : ∀ e ∈ Q.Nt Z, 𝓗.lab e ∈ Λ) {e a b : E} {s : Bool}
    (he : Q.Exc Z M e) (ha : a ∈ M) (hoa : Q.Op Z (𝓗.pt s e) a) (hob : Q.Op Z (𝓗.pt (!s) e) b)
    {x : Option Q.ι} {o : Bool} (hT : Q.Tch (𝓗.lab a) x o) :
    ∃ e', e' ∈ Q.OM Z ∧ Q.Ti Z e' ∧ e' ∉ Q.Pop Z M ∧ (∃ x, Q.On x o e') ∧ 𝓗.lab e' = 𝓗.lab a := by
  obtain ⟨e', h1, h2⟩ := Tch_lab hT
  have hO : Q.Out Z x := by
    rintro k rfl hk
    refine he.a s (mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, hk⟩, mem_filter.2 ⟨he.T.oj he.o s,
      ⟨a, hoa⟩, fun f hf => ?_⟩⟩)
    obtain ⟨c₁, o₁, a1, a2⟩ := he.T.opp s a b hoa hob
    obtain ⟨c₂, o₂, b1, b2⟩ := he.T.opp s f b hf hob
    obtain rfl := Tch_comp a1 hT
    obtain rfl := Tch_comp b2 a2
    exact ⟨_, b1⟩
  have hOM : e' ∈ Q.OM Z := mem_filter.2 ⟨mem_univ _, x, o, hO, h1⟩
  refine ⟨e', hOM, ?_, ?_, ⟨x, h1⟩, h2⟩
  · by_contra h
    exact hM.l a ha (h2 ▸ hΛ e' (mem_filter.2 ⟨hOM, h⟩))
  · intro h
    exact he.p s (mem_filter.2 ⟨he.T.oj he.o s, a, ha, s, hoa.at.1, hoa.at.2, e', h, h2.symm⟩)

theorem Exc.nx (hM : MM 𝓗 Z Λ M) (hΛ : ∀ e ∈ Q.Nt Z, 𝓗.lab e ∈ Λ) {e : E}
    (he : Q.Exc Z M e) (o : Bool) : ∃ a b s e', a ∈ M ∧ b ∈ M ∧ Q.Op Z (𝓗.pt s e) a ∧
      Q.Op Z (𝓗.pt (!s) e) b ∧ (e' ∈ Q.OM Z ∧ Q.Ti Z e' ∧ e' ∉ Q.Pop Z M ∧ (∃ x, Q.On x o e') ∧
        𝓗.lab e' = 𝓗.lab a) ∧ ∃ e₂, e₂ ∈ Q.OM Z ∧ Q.Ti Z e₂ ∧ e₂ ∉ Q.Pop Z M ∧
          (∃ x, Q.On x (!o) e₂) ∧ 𝓗.lab e₂ = 𝓗.lab b := by
  obtain ⟨f, hf, hfo⟩ := (he.g true).op hM
  obtain ⟨g, hg, hgo⟩ := (he.g false).op hM
  obtain ⟨x, o', h1, h2⟩ := he.T.opp true f g hfo hgo
  have h3 := he.own hM hΛ hf hfo hgo h1
  have h4 := he.own hM hΛ (s := false) hg hgo hfo h2
  by_cases h : o' = o
  · subst h
    obtain ⟨e', h3⟩ := h3
    exact ⟨f, g, true, e', hf, hg, hfo, hgo, h3, h4⟩
  · obtain rfl := bool_ne h
    rw [Bool.not_not] at h4
    obtain ⟨e', h4⟩ := h4
    exact ⟨g, f, false, e', hg, hf, hgo, hfo, h4, h3⟩

theorem op_inj {e e' a : E} {s s' o : Bool} {x x' : Option Q.ι} (hT : Q.Ti Z e) (hT' : Q.Ti Z e')
    (h : Q.On x o e) (h' : Q.On x' o e') (ha : Q.Op Z (𝓗.pt s e) a) (ha' : Q.Op Z (𝓗.pt s' e') a) :
    e = e' := by
  obtain ⟨a1, a2⟩ := ha.at
  obtain ⟨b1, b2⟩ := ha'.at
  by_cases hs : s = s'
  · subst hs
    exact (On_pt h h' (a1.symm.trans b1)).2 rfl
  · rw [bool_ne hs] at a1
    rw [a1] at b2
    exact (b2.not_J (hT.J _)).elim

theorem pc_le {e : E} (h1 : e ∈ Q.OM Z) (h2 : Q.Ti Z e) (h3 : e ∉ Q.Pop Z M) :
    #(Q.pc Z M e) ≤ 11 := by
  by_contra h
  exact h3 (mem_filter.2 ⟨h1, h2, by omega⟩)

theorem Env.side8 (N : Q.Env Z t L Δ) (ht : 12 ≤ t) (hM : MM 𝓗 Z Λ M)
    (hΛ : ∀ e ∈ Q.Nt Z, 𝓗.lab e ∈ Λ) (o : Bool) :
    #((Q.OM Z).filter fun e => Q.Exc Z M e ∧ ∃ x, Q.On x o e) ≤ 121 * #(Q.Ne Z M) := by
  set X := (Q.OM Z).filter fun e => Q.Exc Z M e ∧ ∃ x, Q.On x o e with hX
  have h0 : ∀ e, ∃ a b s e', e ∈ X → a ∈ M ∧ b ∈ M ∧ Q.Op Z (𝓗.pt s e) a ∧
      Q.Op Z (𝓗.pt (!s) e) b ∧ (e' ∈ Q.OM Z ∧ Q.Ti Z e' ∧ e' ∉ Q.Pop Z M ∧ (∃ x, Q.On x o e') ∧
        𝓗.lab e' = 𝓗.lab a) ∧ ∃ e₂, e₂ ∈ Q.OM Z ∧ Q.Ti Z e₂ ∧ e₂ ∉ Q.Pop Z M ∧
          (∃ x, Q.On x (!o) e₂) ∧ 𝓗.lab e₂ = 𝓗.lab b := by
    intro e
    by_cases he : e ∈ X
    · obtain ⟨a, b, s, e', h⟩ := (mem_filter.1 he).2.1.nx hM hΛ o
      exact ⟨a, b, s, e', fun _ => h⟩
    · exact ⟨e, e, true, e, fun h => (he h).elim⟩
  choose A B S nx hh using h0
  have hTi : ∀ e ∈ X, Q.Ti Z e := fun e he => (mem_filter.1 he).2.1.T
  have hOn : ∀ e ∈ X, ∃ x, Q.On x o e := fun e he => (mem_filter.1 he).2.2
  have hAT : ∀ e ∈ X, ∃ x, Q.Tch (𝓗.lab (A e)) x o := by
    intro e he
    obtain ⟨-, -, -, -, ⟨-, -, -, ⟨x, h1⟩, h2⟩, -⟩ := hh e he
    exact ⟨x, _, h1, .inl h2⟩
  have hBT : ∀ e ∈ X, ∃ x, Q.Tch (𝓗.lab (B e)) x (!o) := by
    intro e he
    obtain ⟨-, -, -, -, -, e₂, -, -, -, ⟨x, h1⟩, h2⟩ := hh e he
    exact ⟨x, _, h1, .inl h2⟩
  have hAB : ∀ e ∈ X, ∀ e' ∈ X, 𝓗.lab (A e) ≠ 𝓗.lab (B e') := by
    intro e he e' he'
    obtain ⟨x, h1⟩ := hAT e he
    obtain ⟨y, h2⟩ := hBT e' he'
    exact lab_side h1 h2
  have hnm : ∀ a ∈ M, ∀ b ∈ M, 𝓗.lab a ≠ 𝓗.lab b → ¬𝓗.Meet a b := by
    rintro a ha b hb h (h' | ⟨s, h'⟩)
    · exact h h'
    · exact h (congrArg 𝓗.lab (hM.i a ha b hb s h'))
  have f1 : ∀ l, #(X.filter fun e => 𝓗.lab (B e) = l) ≤ 11 := by
    intro l
    rcases (X.filter fun e => 𝓗.lab (B e) = l).eq_empty_or_nonempty with h | ⟨e₀, he₀⟩
    · rw [h]; simp
    · obtain ⟨he₀, h1⟩ := mem_filter.1 he₀
      obtain ⟨-, -, -, -, -, e₂, h2, h3, h4, -, h5⟩ := hh e₀ he₀
      refine le_trans (card_le_card_of_injOn B (fun e he => ?_) ?_) (pc_le h2 h3 h4)
      · obtain ⟨he, h6⟩ := mem_filter.1 he
        obtain ⟨-, hB, -, hb, -⟩ := hh e he
        refine mem_filter.2 ⟨hB, h6.trans (h1.symm.trans h5.symm), _, ?_, hb.at.2⟩
        rw [hb.at.1]; exact (hTi e he).oj (mem_filter.1 he).1 _
      · intro e he e' he' h
        obtain ⟨he, -⟩ := mem_filter.1 he
        obtain ⟨he', -⟩ := mem_filter.1 he'
        obtain ⟨x, h6⟩ := hOn e he
        obtain ⟨x', h6'⟩ := hOn e' he'
        have h7 := (hh e' he').2.2.2.1
        rw [← h] at h7
        exact op_inj (hTi e he) (hTi e' he') h6 h6' (hh e he).2.2.2.1 h7
  have f2 : ∀ l, #(X.filter fun e => nx e = l) ≤ 11 := by
    intro l
    rcases (X.filter fun e => nx e = l).eq_empty_or_nonempty with h | ⟨e₀, he₀⟩
    · rw [h]; simp
    · obtain ⟨he₀, h1⟩ := mem_filter.1 he₀
      obtain ⟨-, -, -, -, ⟨h2, h3, h4, -, h5⟩, -⟩ := hh e₀ he₀
      refine le_trans (card_le_card_of_injOn A (fun e he => ?_) ?_) (pc_le h2 h3 h4)
      · obtain ⟨he, h6⟩ := mem_filter.1 he
        obtain ⟨hA, -, ha, -, ⟨-, -, -, -, h7⟩, -⟩ := hh e he
        refine mem_filter.2 ⟨hA, h7.symm.trans (by rw [h6, h1]), _, ?_, ha.at.2⟩
        rw [ha.at.1]; exact (hTi e he).oj (mem_filter.1 he).1 _
      · intro e he e' he' h
        obtain ⟨he, -⟩ := mem_filter.1 he
        obtain ⟨he', -⟩ := mem_filter.1 he'
        obtain ⟨x, h6⟩ := hOn e he
        obtain ⟨x', h6'⟩ := hOn e' he'
        have h7 := (hh e' he').2.2.1
        rw [← h] at h7
        exact op_inj (hTi e he) (hTi e' he') h6 h6' (hh e he).2.2.1 h7
  have g1 : ∀ e ∈ X, nx e ∈ X → 𝓗.lab (B (nx e)) = 𝓗.lab (B e) := by
    intro e he he'
    by_contra hne
    obtain ⟨a1, a2, a3, a4, ⟨-, -, -, -, a5⟩, -⟩ := hh e he
    obtain ⟨-, b2, -, b4, -⟩ := hh _ he'
    have h := N.nogainL (fun _ => o) [A e, B e, B (nx e)] {e, nx e}
      (.cons (by simp [hnm _ a1 _ a2 (hAB e he e he), hnm _ a1 _ b2 (hAB e he _ he')])
        (.cons (by simp [hnm _ a2 _ b2 (Ne.symm hne)]) (.cons (by simp) .nil)))
      (by simpa using ⟨hM.av _ a1, hM.av _ a2, hM.av _ b2⟩)
      (by simp only [List.length_cons, List.length_nil]; omega)
      (by
        intro n hn
        simp only [mem_insert, mem_singleton] at hn
        rcases hn with rfl | rfl
        exacts [hOn _ he, hOn _ he'])
      (by
        obtain ⟨x, hx⟩ := hBT e he
        obtain ⟨x', hx'⟩ := hBT _ he'
        intro n hn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl
        · exact ⟨_, a3.at.2, ⟨e, by simp, a3.at.1.symm⟩, .inl ⟨nx e, by simp, a5⟩⟩
        · exact ⟨_, a4.at.2, ⟨e, by simp, a4.at.1.symm⟩, .inr fun _ => no_side hx⟩
        · exact ⟨_, b4.at.2, ⟨nx e, by simp, b4.at.1.symm⟩, .inr fun _ => no_side hx'⟩)
    have h' : #({e, nx e} : Finset E) ≤ 2 := card_le_two
    simp only [List.length_cons, List.length_nil] at h
    omega
  have g3 : ∀ e ∈ X, ∃ e' ∈ X, 𝓗.lab (B e') = 𝓗.lab (B e) ∧ nx e' ∉ X := by
    intro e he
    by_contra! hcon
    set C := X.filter fun e' => 𝓗.lab (B e') = 𝓗.lab (B e) with hC
    have hcl : ∀ e' ∈ C, nx e' ∈ C := by
      intro e' he'
      obtain ⟨h1, h2⟩ := mem_filter.1 he'
      have h3 := hcon e' h1 h2
      exact mem_filter.2 ⟨h3, (g1 e' h1 h3).trans h2⟩
    obtain ⟨W, hW, hmin⟩ := (C.powerset.filter fun W => W.Nonempty ∧ ∀ w ∈ W, nx w ∈ W).exists_min_image
      card ⟨C, mem_filter.2 ⟨mem_powerset_self _, ⟨e, mem_filter.2 ⟨he, rfl⟩⟩, hcl⟩⟩
    obtain ⟨hWC, hWn, hWcl⟩ := mem_filter.1 hW
    have hWC := mem_powerset.1 hWC
    have hWX : ∀ w ∈ W, w ∈ X := fun w hw => (mem_filter.1 (hWC hw)).1
    have hsub : W.image nx ⊆ W := image_subset_iff.2 hWcl
    have hcard := hmin (W.image nx) (mem_filter.2 ⟨mem_powerset.2 (hsub.trans hWC),
      hWn.image _, fun w hw => mem_image_of_mem _ (hsub hw)⟩)
    have hinj := card_image_iff.1 (le_antisymm card_image_le hcard)
    have hW11 : #W ≤ 11 := (card_le_card hWC).trans (f1 _)
    obtain ⟨w₀, hw₀⟩ := hWn
    have hlA : ∀ w ∈ W, ∀ w' ∈ W, 𝓗.lab (A w) = 𝓗.lab (A w') → w = w' := by
      intro w hw w' hw' h
      obtain ⟨-, -, -, -, ⟨h1, -, -, -, h2⟩, -⟩ := hh w (hWX w hw)
      obtain ⟨-, -, -, -, ⟨h1', -, -, -, h2'⟩, -⟩ := hh w' (hWX w' hw')
      exact hinj hw hw' (OM.lab h1 h1' (h2.trans (h.trans h2'.symm)))
    have hc1 : #(W.image A) = #W :=
      card_image_of_injOn fun w hw w' hw' h => hlA w hw w' hw' (congrArg 𝓗.lab h)
    have hnot : B w₀ ∉ W.image A := by
      intro h
      obtain ⟨w, hw, h⟩ := mem_image.1 h
      exact hAB w (hWX w hw) w₀ (hWX w₀ hw₀) (congrArg 𝓗.lab h)
    have hc2 : #(insert (B w₀) (W.image A)) = #W + 1 := by rw [card_insert_of_notMem hnot, hc1]
    have hmemM : ∀ a ∈ insert (B w₀) (W.image A), a ∈ M := by
      intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact (hh _ (hWX _ hw₀)).2.1
      · obtain ⟨w, hw, rfl⟩ := mem_image.1 ha
        exact (hh _ (hWX _ hw)).1
    have h := N.nogain (fun _ => o) (insert (B w₀) (W.image A)) W
      (by
        rintro a ha b hb (h | ⟨s, h⟩)
        · rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb
          · rfl
          · obtain ⟨w, hw, rfl⟩ := mem_image.1 hb
            exact (hAB w (hWX w hw) w₀ (hWX w₀ hw₀) h.symm).elim
          · obtain ⟨w, hw, rfl⟩ := mem_image.1 ha
            exact (hAB w (hWX w hw) w₀ (hWX w₀ hw₀) h).elim
          · obtain ⟨w, hw, rfl⟩ := mem_image.1 ha
            obtain ⟨w', hw', rfl⟩ := mem_image.1 hb
            rw [hlA w hw w' hw' h]
        · exact hM.i a (hmemM a ha) b (hmemM b hb) s h)
      (fun a ha => hM.av a (hmemM a ha)) (by omega) (fun w hw => hOn w (hWX w hw))
      (by
        intro a ha
        rcases mem_insert.1 ha with rfl | ha
        · obtain ⟨x, hx⟩ := hBT w₀ (hWX w₀ hw₀)
          have h1 := (hh w₀ (hWX w₀ hw₀)).2.2.2.1
          exact ⟨_, h1.at.2, ⟨w₀, hw₀, h1.at.1.symm⟩, .inr fun _ => no_side hx⟩
        · obtain ⟨w, hw, rfl⟩ := mem_image.1 ha
          obtain ⟨-, -, h1, -, ⟨-, -, -, -, h2⟩, -⟩ := hh w (hWX w hw)
          exact ⟨_, h1.at.2, ⟨w, hw, h1.at.1.symm⟩, .inl ⟨nx w, hWcl w hw, h2⟩⟩)
    omega
  set X' := X.filter fun e => nx e ∉ X with hX'
  have k1 : #X' ≤ 11 * #(Q.Ne Z M) := by
    refine card_le_mul_card_image_of_maps_to (f := nx) (fun e he => ?_) 11 fun b _ => ?_
    · obtain ⟨he, h1⟩ := mem_filter.1 he
      obtain ⟨-, -, -, -, ⟨h2, -, -, h3, -⟩, -⟩ := hh e he
      exact mem_filter.2 ⟨h2, fun h4 => h1 (mem_filter.2 ⟨h2, h4, h3⟩)⟩
    · exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (f2 b)
  have k2 : #X ≤ 11 * #(X'.image fun e => 𝓗.lab (B e)) := by
    refine card_le_mul_card_image_of_maps_to (f := fun e => 𝓗.lab (B e)) (fun e he => ?_) 11
      fun b _ => f1 b
    obtain ⟨e', h1, h2, h3⟩ := g3 e he
    exact mem_image.2 ⟨e', mem_filter.2 ⟨h1, h3⟩, h2⟩
  have k3 : #(X'.image fun e => 𝓗.lab (B e)) ≤ #X' := card_image_le
  omega

theorem Env.s84 (N : Q.Env Z t L Δ) (ht : 12 ≤ t) :
    #(Q.OM Z) ≤ 300000 * (Q.pp Z + Δ + #Z) := by
  obtain ⟨M, hM, hc⟩ := N.exM ((Q.Nt Z).image 𝓗.lab)
  have hΛ : ∀ e ∈ Q.Nt Z, 𝓗.lab e ∈ (Q.Nt Z).image 𝓗.lab := fun e he => mem_image_of_mem _ he
  have h1 := N.side8 ht hM hΛ true
  have h2 := N.side8 ht hM hΛ false
  have h3 : Q.OM Z ⊆ Q.Ne Z M ∪ ((Q.OM Z).filter fun e => Q.Exc Z M e ∧ ∃ x, Q.On x true e) ∪
      ((Q.OM Z).filter fun e => Q.Exc Z M e ∧ ∃ x, Q.On x false e) := by
    intro e he
    by_cases hx : Q.Exc Z M e
    · obtain ⟨-, x, o, -, ho⟩ := mem_filter.1 he
      cases o
      · exact mem_union_right _ (mem_filter.2 ⟨he, hx, x, ho⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨he, hx, x, ho⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨he, hx⟩))
  have h4 := (card_le_card h3).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have h5 := Q.Ne_le Z M
  have h6 := N.c43 hM hc ∅ (by simp)
  rw [card_empty] at h6
  have h7 : #((Q.Nt Z).image 𝓗.lab) ≤ #(Q.Nt Z) := card_image_le
  have h8 := N.s64
  have h9 := Q.PW_le Z M
  have h10 := N.s71 hM
  have h11 := N.s63
  omega

end Sys

end Erdos167.WeightedFourColorableStability

end

section

open scoped Classical

set_option linter.unusedSectionVars false

namespace Erdos167.WeightedFourColorableStability

variable {E V : Type*} [Fintype E] {𝓗 : Hyp E V}

structure FF (𝓗 : Hyp E V) (s : Bool) (x y z d : E) : Prop where
  l1 : 𝓗.lab y = 𝓗.lab z
  l2 : 𝓗.lab d = 𝓗.lab x
  l3 : 𝓗.lab x ≠ 𝓗.lab y
  p1 : 𝓗.pt s x = 𝓗.pt s z
  p2 : 𝓗.pt s d = 𝓗.pt s y
  p3 : 𝓗.pt s x ≠ 𝓗.pt s y
  q1 : 𝓗.pt (!s) x = 𝓗.pt (!s) y
  q2 : 𝓗.pt (!s) d = 𝓗.pt (!s) z
  q3 : 𝓗.pt (!s) x ≠ 𝓗.pt (!s) z

def FPack (𝓗 : Hyp E V) (W : Finset (Finset E)) : Prop :=
  (∀ T ∈ W, ∃ s x y z d, FF 𝓗 s x y z d ∧ T = {x, y, z, d}) ∧
    ∀ T ∈ W, ∀ T' ∈ W, T ≠ T' → ∀ e ∈ T, ∀ f ∈ T', ¬𝓗.Meet e f

namespace Sys

variable {Q : Sys 𝓗} {Z Λ : Finset V} {t L Δ : ℕ} {M : Finset E}

def Own (Q : Sys 𝓗) (M : Finset E) (k : Q.ι) (x : V) : Prop :=
  (∃ o, Q.Tch x (some k) o) ∨ ∃ g ∈ M, Q.SpF k g ∧ ∃ s, 𝓗.pt s g = x ∧ Q.Fr x

theorem Own.uniq (hM : MM 𝓗 Z Λ M) {k k' : Q.ι} {x : V} (h : Q.Own M k x) (h' : Q.Own M k' x) :
    k = k' := by
  rcases h with ⟨o, h⟩ | ⟨g, hg, h1, s, h2, h3⟩ <;>
    rcases h' with ⟨o', h'⟩ | ⟨g', hg', h1', s', h2', h3'⟩
  · simpa using Tch_comp h h'
  · exact (h3' _ _ h).elim
  · exact (h3 _ _ h').elim
  · obtain rfl := (hM.inj hg hg' (h2.trans h2'.symm)).1
    exact h1.sp.uniq h1'.sp

theorem K4.ff {k : Q.ι} (hk : Q.K4 Z k) {g : E} (hg : g ∈ M) (hF : Q.SpF k g) :
    ∃ T : Finset E, (∃ s x y z d, FF 𝓗 s x y z d ∧ T = {x, y, z, d}) ∧
      ∀ e ∈ T, ∀ v, 𝓗.In v e → Q.Own M k v := by
  obtain ⟨K, β, hK, hKj, h1, h2, i, hi, hio, hl⟩ := hF.view
  rw [hk.1] at hKj
  obtain rfl : i = 1 := by omega
  have hc0 := K.c_zero
  have hc1 : K.c 1 = !K.s := by rw [← hc0]; exact K.c_succ 0
  have a0 := K.pt0 (n := 0) (by omega)
  have a1 := K.pt1 (n := 0) (by omega)
  have b0 := K.pt0 (n := 1) (by omega)
  have b1 := K.pt1 (n := 1) (by omega)
  rw [hc0] at a0 a1
  rw [hc1] at b0 b1
  rw [Bool.not_not] at b1
  obtain ⟨d, d1, d2, d3⟩ := 𝓗.X' K.s (a0.trans h1.symm) (a1.trans b0.symm) hl
    (fun h => absurd (K.li _ _ (by omega) (by omega) (hl.symm.trans h)) (by omega))
    (by rw [a1]; exact hK.fr_ne h2 1 (by omega))
    (by rw [a0, b1]; exact fun h => absurd (K.vi _ _ (by omega) (by omega) h) (by omega))
  have w0 : Q.Own M k (K.v 0) := .inl (hK.exT (by omega))
  have w1 : Q.Own M k (K.v 1) := .inl (hK.exT (by omega))
  have w2 : Q.Own M k (K.v 2) := .inl (hK.exT (by omega))
  have l0 : Q.Own M k (𝓗.lab (K.e 0)) := .inl ⟨_, hK.tchl (by omega)⟩
  have l1 : Q.Own M k (𝓗.lab (K.e 1)) := .inl ⟨_, hK.tchl (by omega)⟩
  have w3 : Q.Own M k (𝓗.pt (!K.s) g) := .inr ⟨g, hg, hF, _, rfl, h2⟩
  have hO : ∀ e, Q.Own M k (𝓗.lab e) → Q.Own M k (𝓗.pt K.s e) → Q.Own M k (𝓗.pt (!K.s) e) →
      ∀ v, 𝓗.In v e → Q.Own M k v := by
    intro e o1 o2 o3 v hv
    rcases (𝓗.in_iff K.s v e).1 hv with rfl | rfl | rfl <;> assumption
  refine ⟨{K.e 0, K.e 1, g, d}, ⟨K.s, _, _, _, _, ⟨hl.symm, d1, ?_, a0.trans h1.symm, d2, ?_,
    a1.trans b0.symm, d3, ?_⟩, rfl⟩, ?_⟩
  · intro h; exact absurd (K.li _ _ (by omega) (by omega) h) (by omega)
  · rw [a0, b1]; intro h; exact absurd (K.vi _ _ (by omega) (by omega) h) (by omega)
  · rw [a1]; exact (hK.fr_ne h2 1 (by omega)).symm
  · intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hO _ l0 (a0 ▸ w0) (a1 ▸ w1)
    · exact hO _ l1 (b1 ▸ w2) (b0 ▸ w1)
    · exact hO _ (hl ▸ l1) (h1 ▸ w0) w3
    · exact hO _ (d1 ▸ l0) (d2 ▸ b1 ▸ w2) (d3 ▸ w3)

theorem exists_pack (hM : MM 𝓗 Z Λ M) : ∃ W, FPack 𝓗 W ∧
    #W = #(univ.filter fun k => Q.K4 Z k ∧ ∃ g ∈ M, Q.SpF k g) := by
  set D := univ.filter fun k => Q.K4 Z k ∧ ∃ g ∈ M, Q.SpF k g with hD
  have h0 : ∀ k, ∃ T : Finset E, k ∈ D → (∃ s x y z d, FF 𝓗 s x y z d ∧ T = {x, y, z, d}) ∧
      ∀ e ∈ T, ∀ v, 𝓗.In v e → Q.Own M k v := by
    intro k
    by_cases hk : k ∈ D
    · obtain ⟨h1, g, hg, h2⟩ := (mem_filter.1 hk).2
      obtain ⟨T, h⟩ := h1.ff hg h2
      exact ⟨T, fun _ => h⟩
    · exact ⟨∅, fun h => (hk h).elim⟩
  choose T hT using h0
  have hne : ∀ k ∈ D, ∀ k' ∈ D, k ≠ k' → ∀ e ∈ T k, ∀ f ∈ T k', ¬𝓗.Meet e f := by
    intro k hk k' hk' h e he f hf hm
    obtain ⟨x, h1, h2⟩ := hm.exists_in
    exact h (((hT k hk).2 e he x h1).uniq hM ((hT k' hk').2 f hf x h2))
  refine ⟨D.image T, ⟨?_, ?_⟩, card_image_of_injOn ?_⟩
  · intro U hU
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hU
    exact (hT k hk).1
  · intro U hU U' hU' h
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hU
    obtain ⟨k', hk', rfl⟩ := mem_image.1 hU'
    exact hne k hk k' hk' fun h' => h (h' ▸ rfl)
  · intro k hk k' hk' h
    by_contra h'
    obtain ⟨s, x, y, z, d, -, h1⟩ := (hT k hk).1
    have h2 : x ∈ T k := by rw [h1]; simp
    exact hne k hk k' hk' h' x h2 x (by rw [← h]; exact h2) (Hyp.Meet.self x)

theorem OM_card (Q : Sys 𝓗) (Z : Finset V) : (#(Q.OM Z) : ℤ) =
    2 * #(Q.cyc false) + ∑ k, if Q.K4 Z k then 0 else 2 * ((Q.P k).j : ℤ) := by
  have h1 : (#(Q.OM Z) : ℤ) = ∑ e ∈ Q.OM Z, 1 := by simp
  have h2 : ∀ c o, ∑ e ∈ Q.side c o, (1 : ℤ) = #(Q.side c o) := fun c o => by simp
  have h3 : ∀ o, Q.side none o = Q.cyc o := fun o => by ext m; simp [side, On]
  rw [h1, OM_sum, sum_filter, Fintype.sum_option]

  have h4 : Q.Out Z none := fun k h => by simp at h
  have h5 : ∀ k, Q.Out Z (some k) ↔ ¬Q.K4 Z k := fun k =>
    ⟨fun h => h k rfl, fun h k' hk' => by obtain rfl : k = k' := by simpa using hk'
                                          exact h⟩
  rw [ite_eq_left h4]
  refine congrArg₂ _ ?_ (sum_congr rfl fun k _ => ?_)
  · rw [Fintype.sum_bool, h2, h2, h3, h3, Q.cyc_card true]; omega
  by_cases h : Q.K4 Z k
  · rw [ite_eq_right (fun h' => (h5 k).1 h' h), ite_eq_left h]
  · rw [ite_eq_left ((h5 k).2 h), ite_eq_right h, Fintype.sum_bool, h2, h2, side_path, side_path]
    omega

theorem half_le (Q : Sys 𝓗) (Z : Finset V) :
    2 * Q.half ≤ #(Q.OM Z) + 2 * #(univ.filter fun k => Q.K4 Z k) := by
  have h1 := Q.OM_card Z
  have h2 : (#(univ.filter fun k => Q.K4 Z k) : ℤ) = ∑ k, if Q.K4 Z k then 1 else 0 := by
    rw [card_filter]; push_cast; rfl
  have h3 : (2 * Q.half : ℤ) = 2 * #(Q.cyc false) + ∑ k, 2 * ((Q.P k).j : ℤ) := by
    rw [half, ← mul_sum]; push_cast; omega
  have h4 : ∑ k, 2 * ((Q.P k).j : ℤ) = (∑ k, if Q.K4 Z k then 0 else 2 * ((Q.P k).j : ℤ)) +
      2 * ∑ k, if Q.K4 Z k then 1 else 0 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : Q.K4 Z k
    · have := h.1; simp only [h, ite_true]; omega
    · simp only [h, ite_false]; omega
  omega

theorem nc_le (Q : Sys 𝓗) (Z : Finset V) {L : ℕ} (hL : 1 ≤ L) :
    L * Q.nc Z L ≤ L * #Z + #(Q.OM Z) := by
  set A := univ.filter fun k => ∃ z ∈ Z, ∃ o, Q.Tch z (some k) o with hA
  set B := univ.filter fun k => L < (Q.P k).j with hB
  have h1 : Q.nc Z L ≤ #A + #B := by
    refine le_trans (card_le_card fun k hk => ?_) (card_union_le _ _)
    have hk := (mem_filter.1 hk).2
    by_cases h : L < (Q.P k).j
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
      unfold Clean Hyp.Av at hk
      push Not at hk
      obtain ⟨n, hn, x, hx, hz⟩ := hk (by omega)
      exact ⟨x, hz, _, _, (Vw.self k).on hn, hx⟩
  have h2 : #A ≤ #Z := by
    refine card_le_card_of_forall_subsingleton (fun k z => ∃ o, Q.Tch z (some k) o) ?_ ?_
    · intro k hk; exact (mem_filter.1 hk).2
    · rintro z - k ⟨-, o, h⟩ k' ⟨-, o', h'⟩
      simpa using Tch_comp h h'
  have h3 : ((L * #B : ℕ) : ℤ) ≤ #(Q.OM Z) := by
    rw [Q.OM_card Z, hB, card_filter]
    push_cast
    rw [mul_sum]
    have : ∑ k, (L : ℤ) * (if L < (Q.P k).j then 1 else 0) ≤
        ∑ k, if Q.K4 Z k then 0 else 2 * ((Q.P k).j : ℤ) := by
      refine sum_le_sum fun k _ => ?_
      by_cases h : L < (Q.P k).j
      · have h' : ¬Q.K4 Z k := fun h' => by have := h'.1; omega
        rw [ite_eq_left h, ite_eq_right h']; omega
      · rw [ite_eq_right h]; split_ifs <;> omega
    omega
  have h4 := (Nat.mul_le_mul_left L h1).trans (Nat.mul_le_mul_left L (Nat.add_le_add_right h2 _))
  rw [Nat.mul_add] at h4
  omega

theorem Env.fin (N : Q.Env Z t L Δ) (hL : L = 60000000) : ∃ W, FPack 𝓗 W ∧
    Q.half ≤ #W + 80000000 * (Δ + #Z) := by
  obtain ⟨M, hM, h1⟩ := N.c5
  obtain ⟨W, hW, h2⟩ := exists_pack (Q := Q) hM
  refine ⟨W, hW, ?_⟩
  have h3 := N.s84 (by have := N.hL; omega)
  have h4 := Q.half_le Z
  have h5 := Q.nc_le Z N.h1
  have h6 : Q.pp Z ≤ #(univ.filter fun k => ¬(Q.K4 Z k ∧ ∃ g ∈ M, Q.SpF k g)) :=
    card_le_card (monotone_filter_right _ fun k _ h h' => h h'.1)
  have h7 : #(univ.filter fun k => Q.K4 Z k) ≤
      #(univ.filter fun k => Q.K4 Z k ∧ ∃ g ∈ M, Q.SpF k g) +
        #(univ.filter fun k => ¬(Q.K4 Z k ∧ ∃ g ∈ M, Q.SpF k g)) := by
    rw [card_filter_add_card_filter_not]
    exact card_le_card (filter_subset _ _)
  subst hL
  omega

end Sys

theorem central : ∃ C : ℕ, ∀ {E V : Type*} [Fintype E] (𝓗 : Hyp E V) (ν κ Δ : ℕ)
    (M : Bool → Finset E), Pr 𝓗 M → 2 * ν ≤ #(M false) + #(M true) + Δ →
    (∀ A, IsM 𝓗 A → #A ≤ ν) → (∀ W, FPack 𝓗 W → #W ≤ κ) →
    (∀ S : Finset V, (∀ e, ∃ x ∈ S, 𝓗.In x e) → 2 * ν ≤ #S + Δ) → ν ≤ κ + C * Δ := by
  obtain ⟨L, hL⟩ : ∃ L, L = 60000000 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 3 + 4 * L := ⟨_, rfl⟩
  refine ⟨1 + 80000000 * (4 + 8 ^ t * (t * 3)), ?_⟩
  intro E V _ 𝓗 ν κ Δ M hM hτ hν hκ hcov
  obtain ⟨Q, M', R, h1, h2, hon, hR, hRc⟩ := exists_sys (τ := 2 * ν - Δ) hν M hM (by omega)
  obtain ⟨Z, h3, h4⟩ := Q.exists_ctx M' R h2 hon hR hRc hν t
  have h5 : Q.half ≤ ν := by rw [← Q.sel_card fun _ => true]; exact hν _ (Q.sel_isM _)
  obtain ⟨W, hW, h6⟩ := Sys.Env.fin (Q := Q) (Z := Z) (t := t) (L := L) (Δ := Δ)
    ⟨h4, ht.ge, by omega, fun S hS => by have := hcov S hS; omega⟩ hL
  have h7 := hκ W hW
  have h8 : 8 ^ t * (ν - Q.half) * (t * 3) ≤ 8 ^ t * (t * 3) * Δ := by
    calc 8 ^ t * (ν - Q.half) * (t * 3) ≤ 8 ^ t * Δ * (t * 3) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 8 ^ t * (t * 3) * Δ := by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  generalize 8 ^ t * (t * 3) = T at h8 ⊢
  have h9 : (1 + 80000000 * (4 + T)) * Δ = Δ + 80000000 * (4 * Δ + T * Δ) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
  rw [h9]
  generalize T * Δ = U at h8 ⊢
  omega

end Erdos167.WeightedFourColorableStability

end

section

open scoped Classical

namespace Erdos167.WeightedFourColorableStability

universe u

variable {A B C : Type u} {H : Finset (A × B × C)}

theorem IsMatching.le {M : Finset (A × B × C)} (h : IsMatching M) (hM : M ⊆ H) :
    #M ≤ matchingNumber H :=
  le_csSup ⟨#H, by rintro n ⟨M, h1, -, rfl⟩; exact card_le_card h1⟩ ⟨M, hM, h, rfl⟩

theorem IsCover.le {S : Finset (A ⊕ B ⊕ C)} (h : IsCover H S) : coverNumber H ≤ #S :=
  Nat.sInf_le ⟨S, h, rfl⟩

theorem packing_le {K : Finset (Finset (A × B × C))}
    (h1 : ∀ T ∈ K, T ⊆ H ∧ IsR (T : Set (A × B × C)))
    (h2 : (K : Set (Finset (A × B × C))).Pairwise fun T T' => ∀ e ∈ T, ∀ f ∈ T', Disj e f) :
    #K ≤ packingNumberR H :=
  le_csSup ⟨#H.powerset, by
    rintro n ⟨K, h1, -, rfl⟩
    exact card_le_card fun T hT => mem_powerset.2 (h1 T hT).1⟩ ⟨K, h1, h2, rfl⟩

def toHyp (H : Finset (A × B × C)) (hX : PropertyX H) : Hyp {e // e ∈ H} (A ⊕ B ⊕ C) where
  lab e := .inl e.1.1
  pt s e := bif s then .inr (.inr e.1.2.2) else .inr (.inl e.1.2.1)
  hcls e f := by simp
  hlp e f s := by cases s <;> simp
  X := by
    rintro ⟨⟨a', b, c⟩, he⟩ ⟨⟨a, b₁, c'⟩, hf⟩ ⟨⟨a₁, b', c₁⟩, hg⟩ h1 h2 h3 h4 h5 h6
    simp only [Bool.cond_false, Bool.cond_true, Sum.inr.injEq, Sum.inl.injEq, ne_eq]
      at h1 h2 h3 h4 h5 h6
    subst h1 h2 h3
    exact ⟨⟨_, hX a a' b b' c c' (Ne.symm h4) (Ne.symm h6) (Ne.symm h5) hf hg he⟩, by simp⟩

theorem disj_of {hX : PropertyX H} {e f : {e // e ∈ H}}
    (h : ¬(toHyp H hX).Meet e f) : Disj e.1 f.1 :=
  ⟨fun h' => h (.inl (by simp [toHyp, h'])), fun h' => h (.inr ⟨false, by simp [toHyp, h']⟩),
    fun h' => h (.inr ⟨true, by simp [toHyp, h']⟩)⟩

theorem not_disj_self (e : A × B × C) : ¬Disj e e := fun h => h.1 rfl

theorem FF.isR {hX : PropertyX H} {s : Bool} {x y z d : {e // e ∈ H}}
    (h : FF (toHyp H hX) s x y z d) :
    IsR ((({x, y, z} : Finset {e // e ∈ H}).image Subtype.val : Finset (A × B × C)) :
      Set (A × B × C)) := by
  obtain ⟨l1, l2, l3, p1, p2, p3, q1, q2, q3⟩ := h
  obtain ⟨⟨x1, x2, x3⟩, hx⟩ := x
  obtain ⟨⟨y1, y2, y3⟩, hy⟩ := y
  obtain ⟨⟨z1, z2, z3⟩, hz⟩ := z
  cases s
  · simp only [toHyp, Bool.not_false, Bool.cond_false, Bool.cond_true, Sum.inr.injEq,
      Sum.inl.injEq, ne_eq] at l1 l3 p1 p3 q1 q3
    subst l1 p1 q1
    refine ⟨y1, x1, x2, y2, x3, z3, Ne.symm l3, p3, q3, ?_⟩
    ext e
    simp only [coe_image, coe_insert, coe_singleton, Set.mem_image, Set.mem_insert_iff,
      Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro (h | h | h) <;> simp [← h]
    · rintro (h | h | h) <;> simp [h]
  · simp only [toHyp, Bool.not_true, Bool.cond_false, Bool.cond_true, Sum.inr.injEq,
      Sum.inl.injEq, ne_eq] at l1 l3 p1 p3 q1 q3
    subst l1 p1 q1
    refine ⟨y1, x1, x2, z2, x3, y3, Ne.symm l3, q3, p3, ?_⟩
    ext e
    simp only [coe_image, coe_insert, coe_singleton, Set.mem_image, Set.mem_insert_iff,
      Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro (h | h | h) <;> simp [← h]
    · rintro (h | h | h) <;> simp [h]

theorem cover_le (hS : SzestopalowTheorem322.{u}) (H : Finset (A × B × C)) :
    coverNumber H ≤ 2 * matchingNumber H := by
  obtain ⟨M₁, h1, M₂, h2, -, h3, h4, h5, -⟩ := hS A B C H
  have := h3.le h1
  have := h4.le h2
  omega

theorem toHyp_Pr {hX : PropertyX H} {M₁ M₂ : Finset (A × B × C)} (h3 : Disjoint M₁ M₂)
    (h4 : IsMatching M₁) (h5 : IsMatching M₂)
    (h7 : ∀ e f, (e ∈ M₁ ∨ e ∈ M₂) → (f ∈ M₁ ∨ f ∈ M₂) → e.1 = f.1 → e = f)
    (h7' : ∀ e f, (e ∈ M₁ ∨ e ∈ M₂) → (f ∈ M₁ ∨ f ∈ M₂) → e.2 = f.2 → e = f) :
    Pr (toHyp H hX) fun o => univ.filter fun e => e.1 ∈ bif o then M₂ else M₁ := by
  have hval : Function.Injective (Subtype.val : {e // e ∈ H} → A × B × C) := Subtype.val_injective
  have hor : ∀ (o : Bool) (e : A × B × C), (e ∈ bif o then M₂ else M₁) → e ∈ M₁ ∨ e ∈ M₂ := by
    intro o e h
    cases o
    exacts [.inl h, .inr h]
  constructor
  · intro o o' e f he hf h
    have he := (mem_filter.1 he).2
    have hf := (mem_filter.1 hf).2
    have h' : e.1.1 = f.1.1 := by simpa [toHyp] using h
    obtain rfl := hval (h7 e.1 f.1 (hor _ _ he) (hor _ _ hf) h')
    refine ⟨rfl, ?_⟩
    cases o <;> cases o'
    exacts [rfl, (disjoint_left.1 h3 he hf).elim, (disjoint_left.1 h3 hf he).elim, rfl]
  · intro o s e f he hf h
    have he := (mem_filter.1 he).2
    have hf := (mem_filter.1 hf).2
    by_contra hne
    have hne' : e.1 ≠ f.1 := fun h' => hne (hval h')
    have hM : IsMatching (bif o then M₂ else M₁) := by cases o <;> assumption
    have := hM he hf hne'
    cases s
    · exact this.2.1 (by simpa [toHyp] using h)
    · exact this.2.2 (by simpa [toHyp] using h)
  · intro o o' e f he hf h
    have he := (mem_filter.1 he).2
    have hf := (mem_filter.1 hf).2
    have h9 : e.1.2.1 = f.1.2.1 := by simpa [toHyp] using h false
    have h10 : e.1.2.2 = f.1.2.2 := by simpa [toHyp] using h true
    exact hval (h7' e.1 f.1 (hor _ _ he) (hor _ _ hf) (Prod.ext h9 h10))

theorem FPack.le {hX : PropertyX H} {W : Finset (Finset {e // e ∈ H})}
    (hW : FPack (toHyp H hX) W) : #W ≤ packingNumberR H := by
  have hval : Function.Injective (Subtype.val : {e // e ∈ H} → A × B × C) := Subtype.val_injective
  have hR : ∀ T, ∃ R : Finset {e // e ∈ H}, T ∈ W → R ⊆ T ∧ R.Nonempty ∧
      IsR ((R.image Subtype.val : Finset (A × B × C)) : Set (A × B × C)) := by
    intro T
    by_cases hT : T ∈ W
    · obtain ⟨s, x, y, z, d, h9, rfl⟩ := hW.1 T hT
      exact ⟨{x, y, z}, fun _ => ⟨by intro e; simp only [mem_insert, mem_singleton]; tauto,
        ⟨x, by simp⟩, h9.isR⟩⟩
    · exact ⟨∅, fun h => (hT h).elim⟩
  choose R hR using hR
  rw [← card_image_of_injOn (s := W) (f := fun T => (R T).image Subtype.val)]
  · refine packing_le ?_ ?_
    · intro T hT
      obtain ⟨T, hT', rfl⟩ := mem_image.1 hT
      refine ⟨fun e he => ?_, (hR T hT').2.2⟩
      obtain ⟨e, -, rfl⟩ := mem_image.1 he
      exact e.2
    · intro T hT₀ T' hT₀' hne e he f hf
      obtain ⟨T, hT, rfl⟩ := mem_image.1 hT₀
      obtain ⟨T', hT', rfl⟩ := mem_image.1 hT₀'
      obtain ⟨e, he', rfl⟩ := mem_image.1 he
      obtain ⟨f, hf', rfl⟩ := mem_image.1 hf
      exact disj_of (hX := hX) (hW.2 T hT T' hT' (fun h => hne (h ▸ rfl)) e
        ((hR T hT).1 he') f ((hR T' hT').1 hf'))
  · intro T hT T' hT' h
    by_contra hne
    obtain ⟨e, he⟩ := (hR T hT).2.1
    have h9 : R T = R T' := image_injective hval h
    exact hW.2 T hT T' hT' hne e ((hR T hT).1 he) e ((hR T' hT').1 (h9 ▸ he)) (Hyp.Meet.self e)

theorem theorem2 (hS : SzestopalowTheorem322.{u}) : Theorem2.{u} := by
  obtain ⟨K, hK⟩ := central.{u, u}
  refine ⟨K, fun A B C H hX => ?_⟩
  have h0 := cover_le hS H
  obtain ⟨M₁, h1, M₂, h2, h3, h4, h5, h6, h7, h7'⟩ := hS A B C H
  have hval : Function.Injective (Subtype.val : {e // e ∈ H} → A × B × C) := Subtype.val_injective
  have hsub : ∀ M ⊆ H, #(univ.filter fun e : {e // e ∈ H} => e.1 ∈ M) = #M := by
    intro M hM
    rw [← card_image_of_injective _ hval]
    congr 1
    ext e
    simp only [mem_image, mem_filter, mem_univ, true_and, Subtype.exists, exists_and_left,
      exists_prop, exists_eq_right_right, and_iff_left_iff_imp]
    exact fun h => hM h
  have h8 := hK (toHyp H hX) (matchingNumber H) (packingNumberR H)
    (2 * matchingNumber H - coverNumber H)
    (fun o => univ.filter fun e => e.1 ∈ bif o then M₂ else M₁) ?_ ?_ ?_ ?_ ?_
  · have h9 : (matchingNumber H : ℝ) ≤ packingNumberR H + K *
        ((2 * matchingNumber H - coverNumber H : ℕ) : ℝ) := by exact_mod_cast h8
    rw [Nat.cast_sub h0] at h9
    push_cast at h9
    linarith
  · exact toHyp_Pr h3 h4 h5 h7 h7'
  · simp only [Bool.cond_false, Bool.cond_true]
    rw [hsub M₁ h1, hsub M₂ h2]
    omega
  · intro A hA
    rw [← card_image_of_injective A hval]
    refine IsMatching.le ?_ ?_
    · intro e he f hf hne
      obtain ⟨e, he', rfl⟩ := mem_image.1 he
      obtain ⟨f, hf', rfl⟩ := mem_image.1 hf
      exact disj_of (hX := hX) fun h => hne (congrArg _ (hA e he' f hf' h))
    · intro e he
      obtain ⟨e, -, rfl⟩ := mem_image.1 he
      exact e.2
  · exact fun W hW => hW.le
  · intro S hS'
    have : IsCover H S := by
      intro e he
      obtain ⟨x, hx, h | ⟨s, h⟩⟩ := hS' ⟨e, he⟩
      · rw [← h] at hx; exact .inl hx
      · rw [← h] at hx
        cases s
        · exact .inr (.inl hx)
        · exact .inr (.inr hx)
    have := this.le
    omega

theorem corollary3 (hS : SzestopalowTheorem322.{u}) : Corollary3.{u} := by
  obtain ⟨C, hC⟩ := theorem2 hS
  have hm : 1 ≤ max C 1 := le_max_right _ _
  have hm' : C ≤ max C 1 := le_max_left _ _
  generalize max C 1 = m at hm hm'
  refine ⟨1 / m, by positivity, fun A B C H hR => ?_⟩
  have h1 := hC A B C H fun a a' b b' c c' h1 h2 h3 h4 h5 h6 => by
    refine (hR {(a, b, c'), (a, b', c), (a', b, c)} ?_ ⟨a, a', b, b', c, c', h1, h2, h3, ?_⟩).elim
    · intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> assumption
    · simp
  have h2 : packingNumberR H = 0 := by
    refine Nat.le_zero.1 (csSup_le ⟨0, ∅, by simp, by simp, rfl⟩ ?_)
    rintro n ⟨K, h1, -, rfl⟩
    rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    exact fun T hT => hR T (h1 T hT).1 (h1 T hT).2
  have h3 : (coverNumber H : ℝ) ≤ 2 * matchingNumber H := by exact_mod_cast cover_le hS H
  rw [h2, Nat.cast_zero, sub_zero] at h1
  have h4 : (1 / m) * (matchingNumber H : ℝ) ≤ 2 * matchingNumber H - coverNumber H := by
    rw [one_div, inv_mul_le_iff₀ (by linarith)]
    exact h1.trans (mul_le_mul_of_nonneg_right hm' (by linarith))
  linarith

end Erdos167.WeightedFourColorableStability

end

section

open scoped Classical

namespace Erdos167.WeightedFourColorableStability

universe u

variable {V : Type u} {G : SimpleGraph V} {col : Sym2 V → Fin 3} {w : Sym2 V → ℕ}

def Rb (G : SimpleGraph V) (col : Sym2 V → Fin 3) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
    col s(x, y) ≠ col s(y, z) ∧ col s(y, z) ≠ col s(x, z) ∧ col s(x, y) ≠ col s(x, z)

theorem rainbow_of_colorable (h : G.Colorable 4) : RainbowTriangles G := by
  obtain ⟨c⟩ := h
  obtain ⟨f, hf, hf3⟩ : ∃ f : Fin 4 → Fin 4 → Fin 3, (∀ a b, f a b = f b a) ∧
      ∀ a b c, a ≠ b → b ≠ c → a ≠ c → f a b ≠ f b c ∧ f b c ≠ f a c ∧ f a b ≠ f a c :=
    ⟨fun a b => if a.val ^^^ b.val = 1 then 0 else if a.val ^^^ b.val = 2 then 1 else 2,
      by decide, by decide⟩
  refine ⟨Sym2.lift ⟨fun x y => f (c x) (c y), fun x y => hf _ _⟩, fun x y z h1 h2 h3 => ?_⟩
  simp only [Sym2.lift_mk]
  exact hf3 _ _ _ (c.valid h1) (c.valid h2) (c.valid h3)

def Tr (G : SimpleGraph V) (col : Sym2 V → Fin 3) (e : Sym2 V × Sym2 V × Sym2 V) : Prop :=
  ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧ e = (s(x, y), s(y, z), s(x, z)) ∧
    col s(x, y) = 0 ∧ col s(y, z) = 1 ∧ col s(x, z) = 2

noncomputable def TH [Fintype V] (G : SimpleGraph V) (col : Sym2 V → Fin 3) :
    Finset (Sym2 V × Sym2 V × Sym2 V) := univ.filter (Tr G col)

variable [Fintype V]

theorem mem_TH {x y z : V} (h1 : G.Adj x y) (h2 : G.Adj y z) (h3 : G.Adj x z)
    (c1 : col s(x, y) = 0) (c2 : col s(y, z) = 1) (c3 : col s(x, z) = 2) :
    (s(x, y), s(y, z), s(x, z)) ∈ TH G col :=
  mem_filter.2 ⟨mem_univ _, x, y, z, h1, h2, h3, rfl, c1, c2, c3⟩

theorem TH_col {e : Sym2 V × Sym2 V × Sym2 V} (h : e ∈ TH G col) :
    col e.1 = 0 ∧ col e.2.1 = 1 ∧ col e.2.2 = 2 := by
  obtain ⟨-, x, y, z, -, -, -, rfl, h'⟩ := mem_filter.1 h
  exact h'

omit [Fintype V] in
theorem tri_eq {x y z x' y' z' : V} (h1 : x ≠ y) (h2 : y ≠ z) (h3 : x ≠ z) (h1' : x' ≠ y')
    (h2' : y' ≠ z') (h3' : x' ≠ z') (a : s(x, y) = s(x', y')) (b : s(y, z) = s(y', z')) :
    x = x' ∧ y = y' ∧ z = z' := by
  rcases Sym2.eq_iff.1 a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases Sym2.eq_iff.1 b with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> simp_all

theorem TH_pair {e f : Sym2 V × Sym2 V × Sym2 V} (he : e ∈ TH G col) (hf : f ∈ TH G col)
    (h : (e.1 = f.1 ∧ e.2.2 = f.2.2) ∨ (e.2.1 = f.2.1 ∧ e.2.2 = f.2.2)) : e = f := by
  obtain ⟨-, x, y, z, h1, h2, h3, rfl, -⟩ := mem_filter.1 he
  obtain ⟨-, x', y', z', h1', h2', h3', rfl, -⟩ := mem_filter.1 hf
  rcases h with h | h
  · obtain ⟨rfl, rfl, rfl⟩ := tri_eq h1.ne' h3.ne h2.ne h1'.ne' h3'.ne h2'.ne
      (Sym2.eq_swap.trans (h.1.trans Sym2.eq_swap)) h.2
    rfl
  · obtain ⟨rfl, rfl, rfl⟩ := tri_eq h2.ne h3.ne' h1.ne' h2'.ne h3'.ne' h1'.ne' h.1
      (Sym2.eq_swap.trans (h.2.trans Sym2.eq_swap))
    rfl

theorem star {a a' b b' c c' : Sym2 V} (h1 : (a, b, c') ∈ TH G col) (h2 : (a, b', c) ∈ TH G col)
    (h3 : (a', b, c) ∈ TH G col) (hc : c ≠ c') : ∃ w p q r, G.Adj w p ∧ G.Adj w q ∧ G.Adj w r ∧
      G.Adj p q ∧ G.Adj p r ∧ G.Adj q r ∧ a = s(w, p) ∧ b = s(w, q) ∧ c = s(w, r) ∧ c' = s(p, q) ∧
      b' = s(p, r) ∧ a' = s(q, r) := by
  obtain ⟨-, x, y, z, a1, a2, a3, a4, -⟩ := mem_filter.1 h1
  obtain ⟨-, x₂, y₂, z₂, b1, b2, b3, b4, -⟩ := mem_filter.1 h2
  obtain ⟨-, x₃, y₃, z₃, c1, c2, c3, c4, -⟩ := mem_filter.1 h3
  simp only [Prod.mk.injEq] at a4 b4 c4
  obtain ⟨rfl, rfl, rfl⟩ := a4
  obtain ⟨d1, rfl, rfl⟩ := b4
  obtain ⟨rfl, d2, d3⟩ := c4
  rcases Sym2.eq_iff.1 d1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases Sym2.eq_iff.1 d2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases Sym2.eq_iff.1 d3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
  case inr.inr.inr =>
    subst h5
    exact ⟨y, x, z, z₂, a1.symm, a2, b3, a3, b2, c1.symm, Sym2.eq_swap, rfl, rfl, rfl, rfl,
      Sym2.eq_swap⟩
  all_goals
    exfalso; subst_vars
    first | exact hc rfl | exact hc Sym2.eq_swap | simp_all

theorem TH_X {a a' b b' c c' : Sym2 V} (hc : c ≠ c') (h1 : (a, b, c') ∈ TH G col)
    (h2 : (a, b', c) ∈ TH G col) (h3 : (a', b, c) ∈ TH G col) : (a', b', c') ∈ TH G col := by
  obtain ⟨w, p, q, r, -, -, -, e1, e2, e3, -, -, -, rfl, rfl, rfl⟩ := star h1 h2 h3 hc
  have k1 := (TH_col h1).2.2
  have k2 := (TH_col h2).2.1
  have k3 := (TH_col h3).1
  simp only at k1 k2 k3
  have := mem_TH (col := col) e3 e2.symm e1.symm k3 (by rw [Sym2.eq_swap]; exact k2)
    (by rw [Sym2.eq_swap]; exact k1)
  rwa [Sym2.eq_swap (a := r), Sym2.eq_swap (a := q) (b := p)] at this

abbrev Cp (V : Type u) : Type u := (Sym2 V × ℕ) × (Sym2 V × ℕ) × (Sym2 V × ℕ)

def pr (e : Cp V) : Sym2 V × Sym2 V × Sym2 V := (e.1.1, e.2.1.1, e.2.2.1)

noncomputable def WU (w : Sym2 V → ℕ) : Finset (Sym2 V × ℕ) :=
  univ.biUnion fun f => (range (w f)).image (Prod.mk f)

noncomputable def TW (G : SimpleGraph V) (col : Sym2 V → Fin 3) (w : Sym2 V → ℕ) : Finset (Cp V) :=
  (WU w ×ˢ WU w ×ˢ WU w).filter fun e => pr e ∈ TH G col

theorem mem_WU {x : Sym2 V × ℕ} : x ∈ WU w ↔ x.2 < w x.1 := by
  obtain ⟨f, i⟩ := x
  simp [WU]

theorem mem_TW {e : Cp V} : e ∈ TW G col w ↔ e.1.2 < w e.1.1 ∧ e.2.1.2 < w e.2.1.1 ∧
    e.2.2.2 < w e.2.2.1 ∧ pr e ∈ TH G col := by
  simp only [TW, mem_filter, mem_product, mem_WU, and_assoc]

theorem TW_X : PropertyX (TW G col w) := by
  rintro ⟨a, i⟩ ⟨a', i'⟩ ⟨b, j⟩ ⟨b', j'⟩ ⟨c, k⟩ ⟨c', k'⟩ - - - h1 h2 h3
  obtain ⟨-, -, q1, h1⟩ := mem_TW.1 h1
  obtain ⟨-, q2, -, h2⟩ := mem_TW.1 h2
  obtain ⟨q3, -, -, h3⟩ := mem_TW.1 h3
  refine mem_TW.2 ⟨q3, q2, q1, ?_⟩
  by_cases hc : c = c'
  · subst hc
    have h4 := TH_pair h1 h2 (.inl ⟨rfl, rfl⟩)
    have h5 := TH_pair h1 h3 (.inr ⟨rfl, rfl⟩)
    simp only [pr, Prod.mk.injEq] at h4 h5
    obtain rfl := h4.2.1
    obtain rfl := h5.1
    exact h1
  · exact TH_X hc h1 h2 h3

def Cov (e : Cp V) (f : Sym2 V) : Prop := f = e.1.1 ∨ f = e.2.1.1 ∨ f = e.2.2.1

def ix (col : Sym2 V → Fin 3) (e : Cp V) (f : Sym2 V) : ℕ :=
  if col f = 0 then e.1.2 else if col f = 1 then e.2.1.2 else e.2.2.2

theorem ix_eq {e : Cp V} (he : e ∈ TW G col w) {f : Sym2 V} (h : Cov e f) :
    (col f = 0 ∧ e.1 = (f, ix col e f)) ∨ (col f = 1 ∧ e.2.1 = (f, ix col e f)) ∨
      (col f = 2 ∧ e.2.2 = (f, ix col e f)) := by
  obtain ⟨c1, c2, c3⟩ := TH_col (mem_TW.1 he).2.2.2
  simp only [pr] at c1 c2 c3
  rcases h with rfl | rfl | rfl
  · exact .inl ⟨c1, by simp [ix, c1]⟩
  · exact .inr (.inl ⟨c2, by simp [ix, c2]⟩)
  · exact .inr (.inr ⟨c3, by simp [ix, c3]⟩)

theorem ix_lt {e : Cp V} (he : e ∈ TW G col w) {f : Sym2 V} (h : Cov e f) : ix col e f < w f := by
  obtain ⟨q1, q2, q3, -⟩ := mem_TW.1 he
  rcases ix_eq he h with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
  · rwa [h1] at q1
  · rwa [h1] at q2
  · rwa [h1] at q3

theorem ix_ne {e e' : Cp V} (he : e ∈ TW G col w) (he' : e' ∈ TW G col w) {f : Sym2 V}
    (h : Cov e f) (h' : Cov e' f) (hd : Disj e e') : ix col e f ≠ ix col e' f := by
  intro hi
  rcases ix_eq he h with ⟨c, h1⟩ | ⟨c, h1⟩ | ⟨c, h1⟩ <;>
    rcases ix_eq he' h' with ⟨c', h1'⟩ | ⟨c', h1'⟩ | ⟨c', h1'⟩ <;>
    first
    | exact hd.1 (by rw [h1, h1', hi])
    | exact hd.2.1 (by rw [h1, h1', hi])
    | exact hd.2.2 (by rw [h1, h1', hi])
    | (rw [c] at c'; exact absurd c' (by decide))

theorem card_le_countP (S : Finset (Sym2 V)) (T : Multiset (Finset V))
    (h : ∀ t ∈ T, ∃ f ∈ S, ∀ x ∈ f, x ∈ t) :
    T.card ≤ ∑ f ∈ S, T.countP fun t => ∀ x ∈ f, x ∈ t := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons t T ih =>
    simp only [Multiset.countP_cons, sum_add_distrib, Multiset.card_cons]
    have h1 := ih fun s hs => h s (Multiset.mem_cons_of_mem hs)
    obtain ⟨f, hf, h2⟩ := h t (Multiset.mem_cons_self t T)
    have h3 : 1 ≤ ∑ f ∈ S, if ∀ x ∈ f, x ∈ t then 1 else 0 := by
      refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => Nat.zero_le _) hf)
      simpa using h2
    omega

theorem wbdd {n : ℕ} (hn : 2 ≤ n) :
    BddAbove {m | ∃ T, IsWeightedCliquePacking G w n T ∧ T.card = m} := by
  refine ⟨∑ f ∈ univ.filter (· ∈ G.edgeSet), w f, ?_⟩
  rintro m ⟨T, ⟨h1, h2⟩, rfl⟩
  refine (card_le_countP (univ.filter (· ∈ G.edgeSet)) T fun t ht => ?_).trans
    (sum_le_sum fun f hf => by convert h2 f (mem_filter.1 hf).2)
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (by rw [(h1 t ht).card_eq]; omega : 1 < #t)
  exact ⟨s(x, y), mem_filter.2 ⟨mem_univ _, (h1 t ht).isClique hx hy hxy⟩, by simp [hx, hy]⟩

theorem wpack {ι : Type*} {n : ℕ} (hn : 2 ≤ n) (K : Finset ι) (T : ι → Finset (Cp V))
    (hT : ∀ i ∈ K, T i ⊆ TW G col w) (q : ι → Finset V)
    (hq : ∀ i ∈ K, G.IsNClique n (q i) ∧ ∀ u ∈ q i, ∀ v ∈ q i, u ≠ v → ∃ e ∈ T i, Cov e s(u, v))
    (hd : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → ∀ e ∈ T i, ∀ f ∈ T j, Disj e f) :
    #K ≤ weightedCliquePacking G w n := by
  refine le_csSup (wbdd hn) ⟨K.val.map q, ⟨?_, ?_⟩, by simp⟩
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 ht
    exact (hq i hi).1
  · intro f hf
    have h0 : ∀ i, ∃ e, i ∈ K → (∀ x ∈ f, x ∈ q i) → e ∈ T i ∧ Cov e f := by
      intro i
      by_cases h : i ∈ K ∧ ∀ x ∈ f, x ∈ q i
      · induction f using Sym2.ind with
        | _ u v =>
          obtain ⟨e, he⟩ := (hq i h.1).2 u (h.2 u (by simp)) v (h.2 v (by simp))
            (SimpleGraph.Adj.ne hf)
          exact ⟨e, fun _ _ => he⟩
      · exact ⟨((f, 0), (f, 0), (f, 0)), fun a b => (h ⟨a, b⟩).elim⟩
    choose c hc using h0
    refine le_trans (b := #(K.filter fun i => ∀ x ∈ f, x ∈ q i)) (le_of_eq ?_) ?_
    · rw [Multiset.countP_map, card_def, filter_val]
      congr
    · rw [← card_range (w f)]
      refine card_le_card_of_injOn (fun i => ix col (c i) f) (fun i hi => ?_) ?_
      · obtain ⟨hi, h1⟩ := mem_filter.1 hi
        obtain ⟨h2, h3⟩ := hc i hi h1
        exact mem_coe.2 (mem_range.2 (ix_lt (hT i hi h2) h3))
      · intro i hi j hj h
        obtain ⟨hi, h1⟩ := mem_filter.1 hi
        obtain ⟨hj, h1'⟩ := mem_filter.1 hj
        obtain ⟨h2, h3⟩ := hc i hi h1
        obtain ⟨h2', h3'⟩ := hc j hj h1'
        by_contra hij
        exact ix_ne (hT i hi h2) (hT j hj h2') h3 h3' (hd i hi j hj hij _ h2 _ h2') h

theorem nu_le : matchingNumber (TW G col w) ≤ weightedCliquePacking G w 3 := by
  obtain ⟨M, hM, h1, h2⟩ := Nat.sSup_mem
    (s := {n | ∃ M ⊆ TW G col w, IsMatching M ∧ #M = n}) ⟨0, ∅, by simp, by simp [IsMatching], rfl⟩
    ⟨#(TW G col w), by rintro n ⟨M, h1, -, rfl⟩; exact card_le_card h1⟩
  have h0 : ∀ e, ∃ q : Finset V, e ∈ M → G.IsNClique 3 q ∧
      ∀ u ∈ q, ∀ v ∈ q, u ≠ v → ∃ f ∈ ({e} : Finset _), Cov f s(u, v) := by
    intro e
    by_cases he : e ∈ M
    · obtain ⟨-, x, y, z, h3, h4, h5, h6, -⟩ := mem_filter.1 (mem_TW.1 (hM he)).2.2.2
      simp only [pr, Prod.mk.injEq] at h6
      obtain ⟨g1, g2, g3⟩ := h6
      refine ⟨{x, y, z}, fun _ => ⟨SimpleGraph.is3Clique_triple_iff.2 ⟨h3, h5, h4⟩, ?_⟩⟩
      intro u hu v hv huv
      refine ⟨_, mem_singleton_self _, ?_⟩
      unfold Cov
      rw [g1, g2, g3]
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact (huv rfl).elim | simp
    · exact ⟨∅, fun h => (he h).elim⟩
  choose q hq using h0
  rw [matchingNumber, ← h2]
  exact wpack (n := 3) (by omega) M (fun e => {e})
    (fun e he => by simpa using hM he) q hq (by
      intro e he f hf hef e' he' f' hf'
      obtain rfl := mem_singleton.1 he'
      obtain rfl := mem_singleton.1 hf'
      exact h1 he hf hef)

def Big (G : SimpleGraph V) (T : Finset (Cp V)) (q : Finset V) : Prop :=
  G.IsNClique 4 q ∧ ∀ u ∈ q, ∀ v ∈ q, u ≠ v → ∃ e ∈ T, Cov e s(u, v)

def Sb (N T : Finset (Cp V)) : Prop :=
  ∀ e ∈ N, (∃ f ∈ T, e.1 = f.1) ∧ (∃ f ∈ T, e.2.1 = f.2.1) ∧ ∃ f ∈ T, e.2.2 = f.2.2

omit [Fintype V] in
theorem Sb.disj {N N' T T' : Finset (Cp V)} (h : Sb N T) (h' : Sb N' T')
    (hd : ∀ e ∈ T, ∀ f ∈ T', Disj e f) : ∀ e ∈ N, ∀ f ∈ N', Disj e f := by
  intro e he f hf
  obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩, c, hc, h3⟩ := h e he
  obtain ⟨⟨a', ha', h1'⟩, ⟨b', hb', h2'⟩, c', hc', h3'⟩ := h' f hf
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h1']; exact (hd a ha a' ha').1
  · rw [h2, h2']; exact (hd b hb b' hb').2.1
  · rw [h3, h3']; exact (hd c hc c' hc').2.2

theorem R_kind {T : Finset (Cp V)} (hs : T ⊆ TW G col w) (hR : IsR (T : Set (Cp V))) :
    ∃ N ⊆ TW G col w, IsMatching N ∧ Sb N T ∧ 1 ≤ #N ∧ ((∃ q, Big G T q) ∨ 2 ≤ #N) := by
  obtain ⟨a, a', b, b', c, c', ha, hb, hc, hTe⟩ := hR
  have m : ∀ e, e ∈ T ↔ e = (a, b, c') ∨ e = (a, b', c) ∨ e = (a', b, c) := by
    intro e; rw [← mem_coe, hTe]; simp
  have m1 : (a, b, c') ∈ T := (m _).2 (by simp)
  have m2 : (a, b', c) ∈ T := (m _).2 (by simp)
  have m3 : (a', b, c) ∈ T := (m _).2 (by simp)
  by_cases hcc : c.1 = c'.1
  · obtain ⟨-, -, q1, h1⟩ := mem_TW.1 (hs m1)
    obtain ⟨-, q2, q3, h2⟩ := mem_TW.1 (hs m2)
    obtain ⟨q4, -, -, h3⟩ := mem_TW.1 (hs m3)
    have h4 := TH_pair h2 h1 (.inl ⟨rfl, hcc⟩)
    have h5 := TH_pair h3 h1 (.inr ⟨rfl, hcc⟩)
    have hd : Disj (a, b, c') (a', b', c) := ⟨ha, hb, hc.symm⟩
    have hne : ((a, b, c') : Cp V) ≠ (a', b', c) := fun h => ha (congrArg Prod.fst h)
    have h6 : pr (a', b', c) = pr (a, b, c') := by
      simp only [pr, Prod.mk.injEq] at h4 h5 ⊢
      exact ⟨h5.1, h4.2.1, h5.2.2⟩
    refine ⟨{(a, b, c'), (a', b', c)}, ?_, ?_, ?_, ?_, .inr ?_⟩
    · intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact hs m1
      · exact mem_TW.2 ⟨q4, q2, q3, h6 ▸ h1⟩
    · intro e he f hf hef
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at he hf
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl
      exacts [(hef rfl).elim, hd, ⟨ha.symm, hb.symm, hc⟩, (hef rfl).elim]
    · intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact ⟨⟨_, m1, rfl⟩, ⟨_, m1, rfl⟩, _, m1, rfl⟩
      · exact ⟨⟨_, m3, rfl⟩, ⟨_, m2, rfl⟩, _, m2, rfl⟩
    · rw [card_pair hne]; omega
    · rw [card_pair hne]
  · refine ⟨{(a, b, c')}, by simpa using hs m1, by simp [IsMatching], ?_, by simp, .inl ?_⟩
    · intro e he
      rw [mem_singleton.1 he]
      exact ⟨⟨_, m1, rfl⟩, ⟨_, m1, rfl⟩, _, m1, rfl⟩
    · obtain ⟨v, x, y, z, e1, e2, e3, e4, e5, e6, k1, k2, k3, k4, k5, k6⟩ :=
        star (mem_TW.1 (hs m1)).2.2.2 (mem_TW.1 (hs m2)).2.2.2 (mem_TW.1 (hs m3)).2.2.2 hcc
      refine ⟨{v, x, y, z}, ?_, ?_⟩
      · refine SimpleGraph.IsNClique.insert (n := 3)
          (SimpleGraph.is3Clique_triple_iff.2 ⟨e4, e5, e6⟩) ?_
        intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · have k : ∀ i j, (s(i, j) = s(v, x) ∨ s(i, j) = s(v, y) ∨ s(i, j) = s(v, z) ∨
            s(i, j) = s(x, y) ∨ s(i, j) = s(x, z) ∨ s(i, j) = s(y, z)) →
            ∃ f ∈ T, Cov f s(i, j) := by
          rintro i j (h | h | h | h | h | h)
          exacts [⟨_, m1, .inl (h.trans k1.symm)⟩, ⟨_, m1, .inr (.inl (h.trans k2.symm))⟩,
            ⟨_, m2, .inr (.inr (h.trans k3.symm))⟩, ⟨_, m1, .inr (.inr (h.trans k4.symm))⟩,
            ⟨_, m2, .inr (.inl (h.trans k5.symm))⟩, ⟨_, m3, .inl (h.trans k6.symm)⟩]
        intro i hi j hj hij
        refine k i j ?_
        simp only [mem_insert, mem_singleton] at hi hj
        rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
          first | exact (hij rfl).elim | simp

theorem kappa_le : ∃ m, packingNumberR (TW G col w) ≤ weightedCliquePacking G w 4 + m ∧
    packingNumberR (TW G col w) + m ≤ matchingNumber (TW G col w) := by
  obtain ⟨K, h1, h2, h3⟩ := Nat.sSup_mem
    (s := {n | ∃ K : Finset (Finset (Cp V)),
      (∀ T ∈ K, T ⊆ TW G col w ∧ IsR (T : Set (Cp V))) ∧
      (K : Set (Finset (Cp V))).Pairwise
        (fun T T' => ∀ e ∈ T, ∀ f ∈ T', Disj e f) ∧ #K = n}) ⟨0, ∅, by simp, by simp, rfl⟩
    ⟨#(TW G col w).powerset, by
      rintro n ⟨K, h1, -, rfl⟩
      exact card_le_card fun T hT => mem_powerset.2 (h1 T hT).1⟩
  have h0 : ∀ T, ∃ N : Finset (Cp V), T ∈ K → N ⊆ TW G col w ∧ IsMatching N ∧ Sb N T ∧ 1 ≤ #N ∧
      ((∃ q, Big G T q) ∨ 2 ≤ #N) := by
    intro T
    by_cases hT : T ∈ K
    · obtain ⟨N, h4, h5⟩ := R_kind (h1 T hT).1 (h1 T hT).2
      exact ⟨N, fun _ => ⟨h4, h5⟩⟩
    · exact ⟨∅, fun h => (hT h).elim⟩
  choose N hN using h0
  have h4 : packingNumberR (TW G col w) = #K := h3.symm
  have hNd : ∀ T ∈ K, ∀ T' ∈ K, T ≠ T' → ∀ e ∈ N T, ∀ f ∈ N T', Disj e f := fun T hT T' hT' h =>
    (hN T hT).2.2.1.disj (hN T' hT').2.2.1 (h2 hT hT' h)
  refine ⟨#(K.filter fun T => ¬∃ q, Big G T q), ?_, ?_⟩
  · rw [h4, ← card_filter_add_card_filter_not (s := K) fun T => ∃ q, Big G T q]
    refine Nat.add_le_add_right ?_ _
    have h5 : ∀ T, ∃ q : Finset V, T ∈ K.filter (fun T => ∃ q, Big G T q) → Big G T q := by
      intro T
      by_cases hT : T ∈ K.filter fun T => ∃ q, Big G T q
      · obtain ⟨q, hq⟩ := (mem_filter.1 hT).2
        exact ⟨q, fun _ => hq⟩
      · exact ⟨∅, fun h => (hT h).elim⟩
    choose q hq using h5
    exact wpack (n := 4) (by omega) _ id (fun T hT => (h1 T (mem_filter.1 hT).1).1) q hq
      fun T hT T' hT' h => h2 (mem_filter.1 hT).1 (mem_filter.1 hT').1 h
  · have h6 : #(K.biUnion N) ≤ matchingNumber (TW G col w) := by
      refine IsMatching.le ?_ (biUnion_subset.2 fun T hT => (hN T hT).1)
      intro e he f hf hef
      obtain ⟨T, hT, he⟩ := mem_biUnion.1 (mem_coe.1 he)
      obtain ⟨T', hT', hf⟩ := mem_biUnion.1 (mem_coe.1 hf)
      by_cases h : T = T'
      · subst h; exact (hN T hT).2.1 he hf hef
      · exact hNd T hT T' hT' h e he f hf
    refine le_trans ?_ h6
    rw [card_biUnion fun T hT T' hT' h => disjoint_left.2 fun e he he' =>
      not_disj_self e (hNd T hT T' hT' h e he e he'), h4, card_eq_sum_ones, card_filter,
      ← sum_add_distrib]
    refine sum_le_sum fun T hT => ?_
    obtain ⟨-, -, -, h7, h8⟩ := hN T hT
    split_ifs with h9
    · exact h7
    · exact h8.resolve_left h9

theorem ord (hR : Rb G col) {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj a c) :
    ∃ e ∈ TH G col, ∀ w, w = e.1 ∨ w = e.2.1 ∨ w = e.2.2 → w = s(a, b) ∨ w = s(b, c) ∨ w = s(a, c) := by
  have hd : ∀ p q r : Fin 3, p ≠ q → q ≠ r → p ≠ r → (p = 0 ∧ q = 1 ∧ r = 2) ∨
      (p = 0 ∧ q = 2 ∧ r = 1) ∨ (p = 1 ∧ q = 0 ∧ r = 2) ∨ (p = 1 ∧ q = 2 ∧ r = 0) ∨
      (p = 2 ∧ q = 0 ∧ r = 1) ∨ (p = 2 ∧ q = 1 ∧ r = 0) := by decide
  obtain ⟨n1, n2, n3⟩ := hR a b c h1 h2 h3
  have sw : ∀ {x y : V} {i : Fin 3}, col s(x, y) = i → col s(y, x) = i := fun h => by
    rw [Sym2.eq_swap]; exact h
  rcases hd _ _ _ n1 n2 n3 with ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩
  · exact ⟨_, mem_TH h1 h2 h3 p q r, by rintro w (rfl | rfl | rfl) <;> simp⟩
  · exact ⟨_, mem_TH h1.symm h3 h2 (sw p) r q, by rintro w (rfl | rfl | rfl) <;> simp⟩
  · exact ⟨_, mem_TH h2.symm h1.symm h3.symm (sw q) (sw p) (sw r), by
      rintro w (rfl | rfl | rfl) <;> simp⟩
  · exact ⟨_, mem_TH h3.symm h1 h2.symm (sw r) p (sw q), by
      rintro w (rfl | rfl | rfl) <;> simp⟩
  · exact ⟨_, mem_TH h2 h3.symm h1.symm q (sw r) (sw p), by
      rintro w (rfl | rfl | rfl) <;> simp⟩
  · exact ⟨_, mem_TH h3 h2.symm h1 r (sw q) p, by
      rintro w (rfl | rfl | rfl) <;> simp⟩

theorem tau_le (hR : Rb G col) : weightedTriangleCover G w ≤ coverNumber (TW G col w) := by
  obtain ⟨S, hS, h⟩ := Nat.sInf_mem (s := {n | ∃ S, IsCover (TW G col w) S ∧ #S = n})
    ⟨_, (TW G col w).image fun e => .inl e.1, fun e he => .inl (mem_image.2 ⟨e, he, rfl⟩), rfl⟩
  rw [coverNumber, ← h]
  set F := S.image (Sum.elim id (Sum.elim id id) :
    (Sym2 V × ℕ) ⊕ (Sym2 V × ℕ) ⊕ (Sym2 V × ℕ) → Sym2 V × ℕ) with hF
  set D := univ.filter fun f => f ∈ G.edgeSet ∧ ∀ i < w f, (f, i) ∈ F with hD
  refine le_trans (b := ∑ f ∈ D, w f) (Nat.sInf_le ⟨D, ⟨?_, ?_⟩, rfl⟩) ?_
  · intro f hf; exact (mem_filter.1 hf).2.1
  · intro t ht _
    obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    by_contra! hcon
    have key : ∀ f, f = s(a, b) ∨ f = s(b, c) ∨ f = s(a, c) → ∃ i < w f, (f, i) ∉ F := by
      intro f hf
      by_contra! h4
      have h5 : f ∈ G.edgeSet ∧ ∀ x ∈ f, x ∈ ({a, b, c} : Finset V) := by
        rcases hf with rfl | rfl | rfl
        exacts [⟨h1, by simp⟩, ⟨h3, by simp⟩, ⟨h2, by simp⟩]
      obtain ⟨x, hx, hx'⟩ := hcon f (mem_filter.2 ⟨mem_univ _, h5.1, h4⟩)
      exact hx' (h5.2 x hx)
    obtain ⟨e, he, hw⟩ := ord hR h1 h3 h2
    obtain ⟨i, hi, hi'⟩ := key e.1 (hw _ (.inl rfl))
    obtain ⟨j, hj, hj'⟩ := key e.2.1 (hw _ (.inr (.inl rfl)))
    obtain ⟨k, hk, hk'⟩ := key e.2.2 (hw _ (.inr (.inr rfl)))
    rcases hS ((e.1, i), (e.2.1, j), (e.2.2, k)) (mem_TW.2 ⟨hi, hj, hk, he⟩) with h4 | h4 | h4
    · exact hi' (mem_image.2 ⟨_, h4, rfl⟩)
    · exact hj' (mem_image.2 ⟨_, h4, rfl⟩)
    · exact hk' (mem_image.2 ⟨_, h4, rfl⟩)
  · have h1 : #(D.biUnion fun f => (range (w f)).image (Prod.mk f)) = ∑ f ∈ D, w f := by
      rw [card_biUnion]
      · refine sum_congr rfl fun f _ => ?_
        rw [card_image_of_injective _ (Prod.mk_right_injective f), card_range]
      · intro f _ f' _ hne
        refine disjoint_left.2 fun x hx hx' => hne ?_
        obtain ⟨i, -, rfl⟩ := mem_image.1 hx
        obtain ⟨i', -, h2⟩ := mem_image.1 hx'
        exact (congrArg Prod.fst h2).symm
    rw [← h1]
    refine le_trans (card_le_card (t := F) fun x hx => ?_) card_image_le
    obtain ⟨f, hf, hx⟩ := mem_biUnion.1 hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    exact (mem_filter.1 hf).2.2 i (mem_range.1 hi)

omit [Fintype V] in
theorem theorem1 (hS : SzestopalowTheorem322.{u}) : Theorem1.{u} := by
  obtain ⟨C, hC⟩ := theorem2 hS
  have hm : 1 ≤ max C 1 := le_max_right _ _
  have hm' : C ≤ max C 1 := le_max_left _ _
  generalize max C 1 = m at hm hm'
  refine ⟨1 / (2 * m), by positivity, fun V _ G w hG => ?_⟩
  have := Fintype.ofFinite V
  obtain ⟨col, hR⟩ := hG.elim rainbow_of_colorable id
  have h1 := hC _ _ _ (TW G col w) TW_X
  have h2 : (coverNumber (TW G col w) : ℝ) ≤ 2 * matchingNumber (TW G col w) := by
    exact_mod_cast cover_le hS (TW G col w)
  have h3 : (weightedTriangleCover G w : ℝ) ≤ coverNumber (TW G col w) := by
    exact_mod_cast tau_le hR
  have h4 : (matchingNumber (TW G col w) : ℝ) ≤ weightedCliquePacking G w 3 := by
    exact_mod_cast nu_le (G := G) (col := col) (w := w)
  obtain ⟨k, h5, h5'⟩ := kappa_le (G := G) (col := col) (w := w)
  have h5 : (packingNumberR (TW G col w) : ℝ) ≤ weightedCliquePacking G w 4 + k := by
    exact_mod_cast h5
  have h5' : (packingNumberR (TW G col w) : ℝ) + k ≤ matchingNumber (TW G col w) := by
    exact_mod_cast h5'
  have h9 := h1.trans (mul_le_mul_of_nonneg_right hm' (by linarith))
  have h6 : (1 / (2 * m)) * ((matchingNumber (TW G col w) : ℝ) - weightedCliquePacking G w 4) ≤
      2 * matchingNumber (TW G col w) - coverNumber (TW G col w) := by
    rw [one_div, inv_mul_le_iff₀ (by linarith)]
    linarith
  have h7 : 1 / (2 * m) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h10 := mul_nonneg (sub_nonneg.2 h7) (sub_nonneg.2 h4)
  nlinarith

theorem szestopalow : SzestopalowTheorem322.{u} := fun A B C H =>
  Szestopalow322.theorem322 A B C H

theorem main : Theorem1.{u} ∧ Theorem2.{u} ∧ Corollary3.{u} :=
  ⟨theorem1 szestopalow, theorem2 szestopalow, corollary3 szestopalow⟩

end Erdos167.WeightedFourColorableStability

end
