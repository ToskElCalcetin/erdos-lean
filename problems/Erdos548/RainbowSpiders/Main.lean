import Mathlib

namespace Erdos548.RainbowSpiders

universe u v w

inductive SpiderVertex (a m : ℕ) : Type
  | center : SpiderVertex a m
  | mid (i : Fin a) : SpiderVertex a m
  | tip (i : Fin a) : SpiderVertex a m
  | leaf (j : Fin m) : SpiderVertex a m

def spider (a m : ℕ) : SimpleGraph (SpiderVertex a m) :=
  SimpleGraph.fromRel fun x y =>
    (x = .center ∧ ∃ i, y = .mid i) ∨ (∃ i, x = .mid i ∧ y = .tip i) ∨
      (x = .center ∧ ∃ j, y = .leaf j)

def cube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rw [hammingDist_comm]; exact h⟩
  loopless := ⟨fun x h => by simp at h⟩

def IsProper {V : Type u} {C : Type v} (G : SimpleGraph V) (χ : Sym2 V → C) : Prop :=
  ∀ x y z : V, G.Adj x y → G.Adj x z → y ≠ z → χ s(x, y) ≠ χ s(x, z)

def HasRainbowCopy {W : Type w} {V : Type u} {C : Type v} (T : SimpleGraph W)
    (G : SimpleGraph V) (χ : Sym2 V → C) : Prop :=
  ∃ f : T.Copy G, Set.InjOn (fun e : Sym2 W => χ (e.map f)) T.edgeSet

noncomputable def exStar {V : Type u} {W : Type w} (G : SimpleGraph V) (T : SimpleGraph W) : ℕ :=
  sSup {e : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet.ncard = e ∧
    ∃ χ : Sym2 V → ℕ, IsProper H χ ∧ ¬ HasRainbowCopy T H χ}

section Legs

variable {V : Type u} {C : Type v} {G : SimpleGraph V} {χ : Sym2 V → C} {c : V}

structure Leg (G : SimpleGraph V) (c : V) (p : V × V) : Prop where
  base : G.Adj c p.1
  step : G.Adj p.1 p.2
  ne : p.2 ≠ c

structure Far (χ : Sym2 V → C) (c : V) (p q : V × V) : Prop where
  tips : p.2 ≠ q.2
  bb : χ s(c, p.1) ≠ χ s(c, q.1)
  bs : χ s(c, p.1) ≠ χ s(q.1, q.2)
  sb : χ s(p.1, p.2) ≠ χ s(c, q.1)
  ss : χ s(p.1, p.2) ≠ χ s(q.1, q.2)

structure Sys (G : SimpleGraph V) (χ : Sym2 V → C) (c : V) (M : Finset (V × V)) : Prop where
  leg : ∀ p ∈ M, Leg G c p
  far : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Far χ c p q

lemma Far.symm {p q : V × V} (h : Far χ c p q) : Far χ c q p :=
  ⟨h.tips.symm, h.bb.symm, h.sb.symm, h.bs.symm, h.ss.symm⟩

lemma Leg.colors (hp : IsProper G χ) {p : V × V} (h : Leg G c p) :
    χ s(c, p.1) ≠ χ s(p.1, p.2) := by
  rw [Sym2.eq_swap]
  exact hp _ _ _ h.base.symm h.step h.ne.symm

lemma Sys.mono {M N : Finset (V × V)} (h : Sys G χ c M) (hN : N ⊆ M) : Sys G χ c N :=
  ⟨fun p hp => h.leg p (hN hp), fun p hp q hq => h.far p (hN hp) q (hN hq)⟩

open scoped Classical in
lemma Sys.insert {M : Finset (V × V)} (h : Sys G χ c M) {p : V × V} (hp : Leg G c p)
    (hf : ∀ q ∈ M, Far χ c p q) :
    Sys G χ c (insert p M) ∧ (insert p M).card = M.card + 1 := by
  refine ⟨⟨?_, ?_⟩, Finset.card_insert_of_notMem fun hm => (hf p hm).tips rfl⟩
  · intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hp
    · exact h.leg q hq
  · intro q hq r hr hqr
    rcases Finset.mem_insert.1 hq with h1 | h1 <;> rcases Finset.mem_insert.1 hr with h2 | h2
    · exact absurd (h1.trans h2.symm) hqr
    · exact h1 ▸ hf r h2
    · exact h2 ▸ (hf q h1).symm
    · exact h.far q h1 r h2 hqr

lemma spider_edge {a m : ℕ} {e : Sym2 (SpiderVertex a m)} (he : e ∈ (spider a m).edgeSet) :
    (∃ i, e = s(.center, .mid i)) ∨ (∃ i, e = s(.mid i, .tip i)) ∨
      ∃ j, e = s(.center, .leaf j) := by
  induction e with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet, spider, SimpleGraph.fromRel_adj] at he
    rcases he.2 with (⟨rfl, i, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨rfl, j, rfl⟩) |
      (⟨rfl, i, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨rfl, j, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr ⟨j, rfl⟩)
    · exact Or.inl ⟨i, Sym2.eq_swap⟩
    · exact Or.inr (Or.inl ⟨i, Sym2.eq_swap⟩)
    · exact Or.inr (Or.inr ⟨j, Sym2.eq_swap⟩)

def place {a m : ℕ} (c : V) (g : Fin a → V × V) (l : Fin m → V) : SpiderVertex a m → V
  | .center => c
  | .mid i => (g i).1
  | .tip i => (g i).2
  | .leaf j => l j

lemma copy_of_data {a m : ℕ} (hp : IsProper G χ)
    (ht : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (g : Fin a → V × V) (l : Fin m → V) (hg : ∀ i, Leg G c (g i))
    (hgg : ∀ i j, i ≠ j → Far χ c (g i) (g j)) (hl : ∀ j, G.Adj c (l j))
    (hli : Function.Injective l)
    (hlg : ∀ j i, χ s(c, l j) ≠ χ s(c, (g i).1) ∧ χ s(c, l j) ≠ χ s((g i).1, (g i).2)) :
    HasRainbowCopy (spider a m) G χ := by
  have hinj : Function.Injective (place c g l) := by
    have hcm : ∀ i, c ≠ (g i).1 := fun i => (hg i).base.ne
    have hct : ∀ i, c ≠ (g i).2 := fun i => (hg i).ne.symm
    have hcl : ∀ j, c ≠ l j := fun j => (hl j).ne
    have hmm : ∀ i j, (g i).1 = (g j).1 → i = j := fun i j h => by
      by_contra hij
      exact (hgg i j hij).bb (by rw [h])
    have hmt : ∀ i j, (g i).1 ≠ (g j).2 := fun i j h =>
      ht _ _ _ (hg j).base (hg j).step (h ▸ (hg i).base)
    have hml : ∀ i j, (g i).1 ≠ l j := fun i j h => (hlg j i).1 (by rw [h])
    have htt : ∀ i j, (g i).2 = (g j).2 → i = j := fun i j h => by
      by_contra hij
      exact (hgg i j hij).tips h
    have htl : ∀ i j, (g i).2 ≠ l j := fun i j h =>
      ht _ _ _ (hg i).base (hg i).step (h ▸ hl j)
    rintro (_ | i | i | i) (_ | j | j | j) h
    · rfl
    · exact absurd h (hcm j)
    · exact absurd h (hct j)
    · exact absurd h (hcl j)
    · exact absurd h.symm (hcm i)
    · rw [hmm i j h]
    · exact absurd h (hmt i j)
    · exact absurd h (hml i j)
    · exact absurd h.symm (hct i)
    · exact absurd h.symm (hmt j i)
    · rw [htt i j h]
    · exact absurd h (htl i j)
    · exact absurd h.symm (hcl i)
    · exact absurd h.symm (hml j i)
    · exact absurd h.symm (htl j i)
    · rw [hli h]
  have hadj : ∀ x y, (spider a m).Adj x y → G.Adj (place c g l x) (place c g l y) := by
    intro x y h
    rcases spider_edge ((SimpleGraph.mem_edgeSet _).2 h) with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨j, hi⟩ <;>
      rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hg i).base
    · exact (hg i).base.symm
    · exact (hg i).step
    · exact (hg i).step.symm
    · exact hl j
    · exact (hl j).symm
  refine ⟨⟨⟨place c g l, fun {x y} h => hadj x y h⟩, hinj⟩, ?_⟩
  have hms : ∀ i j, χ s(c, (g i).1) ≠ χ s((g j).1, (g j).2) := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · exact (hg i).colors hp
    · exact (hgg i j hij).bs
  intro e he e' he' h
  rcases spider_edge he with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases spider_edge he' with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rcases eq_or_ne i j with rfl | hij
    · rfl
    · exact absurd h (hgg i j hij).bb
  · exact absurd h (hms i j)
  · exact absurd h.symm (hlg j i).1
  · exact absurd h.symm (hms j i)
  · rcases eq_or_ne i j with rfl | hij
    · rfl
    · exact absurd h (hgg i j hij).ss
  · exact absurd h.symm (hlg j i).2
  · exact absurd h (hlg i j).1
  · exact absurd h (hlg i j).2
  · rcases eq_or_ne (l i) (l j) with hij | hij
    · rw [hli hij]
    · exact absurd h (hp _ _ _ (hl i) (hl j) hij)

end Legs

section Count

open scoped Classical

variable {V : Type u} {C : Type v} {G : SimpleGraph V} {χ : Sym2 V → C} {c : V}

def NoThree (G : SimpleGraph V) : Prop :=
  ∀ x y, x ≠ y → ∀ p q r, G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q →
    G.Adj x r → G.Adj y r → p ≠ q → p ≠ r → q = r

lemma pair_aux (hC : NoThree G) {Y : Finset (V × V)} {z : V × V} (hY : ∀ y ∈ Y, Leg G c y)
    (hz : Leg G c z) (iY : ∀ y ∈ Y, ∀ y' ∈ Y, y.1 = y'.1 → y = y')
    (sw : ∀ y ∈ Y, y.1 ≠ z.1 → y.2 = z.2) :
    (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → y.1 = z.1 ∨ y'.1 = z.1) ∧ Y.card ≤ 2 := by
  have key : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → y.1 = z.1 ∨ y'.1 = z.1 := by
    intro y hy y' hy' hne
    by_contra hcon
    push Not at hcon
    have e1 := sw y hy hcon.1
    have e2 := sw y' hy' hcon.2
    refine hne (iY y hy y' hy' (hC c z.2 hz.ne.symm z.1 y.1 y'.1 hz.base hz.step.symm
      (hY y hy).base ?_ (hY y' hy').base ?_ hcon.1.symm hcon.2.symm))
    · rw [← e1]; exact (hY y hy).step.symm
    · rw [← e2]; exact (hY y' hy').step.symm
  refine ⟨key, ?_⟩
  by_contra hcard
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.1 (not_le.1 hcard)
  rcases key p hp q hq hpq with h1 | h1
  · rcases key q hq r hr hqr with h2 | h2
    · exact hpq (iY p hp q hq (h1.trans h2.symm))
    · exact hpr (iY p hp r hr (h1.trans h2.symm))
  · rcases key p hp r hr hpr with h2 | h2
    · exact hpq (iY p hp q hq (h2.trans h1.symm))
    · exact hqr (iY q hq r hr (h1.trans h2.symm))

lemma pair_count (hC : NoThree G) {Y Z : Finset (V × V)} {n : ℕ} (hn : 3 ≤ n)
    (hY : ∀ y ∈ Y, Leg G c y) (hZ : ∀ z ∈ Z, Leg G c z)
    (iY : ∀ y ∈ Y, ∀ y' ∈ Y, y.1 = y'.1 → y = y')
    (iZ : ∀ z ∈ Z, ∀ z' ∈ Z, z.1 = z'.1 → z = z') (hYZ : ∀ y ∈ Y, ∀ z ∈ Z, y ≠ z)
    (sw : ∀ y ∈ Y, ∀ z ∈ Z, y.1 ≠ z.1 → y.2 = z.2) (cY : Y.card ≤ n) (cZ : Z.card ≤ n) :
    Y.card + Z.card ≤ n := by
  by_contra hcon
  obtain ⟨y0, hy0⟩ : Y.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨z0, hz0⟩ : Z.Nonempty := Finset.card_pos.1 (by omega)
  have kY := fun z hz => pair_aux hC hY (hZ z hz) iY fun y hy => sw y hy z hz
  have kZ := fun y hy => pair_aux hC hZ (hY y hy) iZ fun z hz h => (sw y hy z hz h.symm).symm
  have h1 := (kY z0 hz0).2
  have h2 := (kZ y0 hy0).2
  obtain ⟨y1, y2, hy, rfl⟩ := Finset.card_eq_two.1 (show Y.card = 2 by omega)
  obtain ⟨z1, z2, hz, rfl⟩ := Finset.card_eq_two.1 (show Z.card = 2 by omega)
  have fin : ∀ y ∈ ({y1, y2} : Finset (V × V)), ∀ y' ∈ ({y1, y2} : Finset (V × V)),
      ∀ z ∈ ({z1, z2} : Finset (V × V)), ∀ z' ∈ ({z1, z2} : Finset (V × V)),
      y ≠ y' → y.1 = z.1 → y'.1 = z'.1 → False := by
    intro y hy y' hy' z hz z' hz' hne e e'
    have hne1 : y.1 ≠ y'.1 := fun h => hne (iY y hy y' hy' h)
    have t1 := sw y hy z' hz' (e' ▸ hne1)
    have t2 := sw y' hy' z hz (e ▸ hne1.symm)
    have hx : y.2 ≠ y'.2 := fun h => hYZ y hy z hz (Prod.ext e (h.trans t2))
    refine hx (hC y.1 y'.1 hne1 c y.2 y'.2 (hY y hy).base.symm (hY y' hy').base.symm
      (hY y hy).step ?_ ?_ (hY y' hy').step (hY y hy).ne.symm (hY y' hy').ne.symm)
    · rw [t1, e']; exact (hZ z' hz').step
    · rw [t2, e]; exact (hZ z hz).step
  have m1 : y1 ∈ ({y1, y2} : Finset (V × V)) := by simp
  have m2 : y2 ∈ ({y1, y2} : Finset (V × V)) := by simp
  have l1 : z1 ∈ ({z1, z2} : Finset (V × V)) := by simp
  have l2 : z2 ∈ ({z1, z2} : Finset (V × V)) := by simp
  rcases (kY z1 l1).1 y1 m1 y2 m2 hy with p | p <;>
    rcases (kY z2 l2).1 y1 m1 y2 m2 hy with q | q
  · exact hz (iZ z1 l1 z2 l2 (p.symm.trans q))
  · exact fin y1 m1 y2 m2 z1 l1 z2 l2 hy p q
  · exact fin y1 m1 y2 m2 z2 l2 z1 l1 hy q p
  · exact hz (iZ z1 l1 z2 l2 (p.symm.trans q))

structure FreeNbr (G : SimpleGraph V) (χ : Sym2 V → C) (c : V) (M : Finset (V × V)) (p : V) :
    Prop where
  adj : G.Adj c p
  col : ∀ j ∈ M, χ s(c, p) ≠ χ s(c, j.1) ∧ χ s(c, p) ≠ χ s(j.1, j.2)

def Clean (χ : Sym2 V → C) (M : Finset (V × V)) (d : C) (l : V × V) : Prop :=
  (∀ j ∈ M, l.2 ≠ j.2) ∧ χ s(l.1, l.2) = d

variable {M : Finset (V × V)} {P : Finset V} {L : Finset (V × V)}

lemma bad_le (hC : NoThree G) (hM : Sys G χ c M) (hP : ∀ p ∈ P, FreeNbr G χ c M p)
    (hL : ∀ l ∈ L, l.1 ∈ P ∧ Leg G c l) {i : V × V} (hi : i ∈ M) :
    (L.filter fun l => l.2 = i.2).card ≤ 1 := by
  refine Finset.card_le_one.2 fun l hl l' hl' => ?_
  obtain ⟨hl, e⟩ := Finset.mem_filter.1 hl
  obtain ⟨hl', e'⟩ := Finset.mem_filter.1 hl'
  have hne : ∀ k ∈ L, i.1 ≠ k.1 := fun k hk h =>
    ((hP _ (hL k hk).1).col i hi).1 (by rw [h])
  refine Prod.ext (hC c i.2 (hM.leg i hi).ne.symm i.1 l.1 l'.1 (hM.leg i hi).base
    (hM.leg i hi).step.symm (hL l hl).2.base ?_ (hL l' hl').2.base ?_ (hne l hl) (hne l' hl'))
    (e.trans e'.symm)
  · rw [← e]; exact (hL l hl).2.step.symm
  · rw [← e']; exact (hL l' hl').2.step.symm

lemma good_le (hp : IsProper G χ) (hC : NoThree G) (hM : Sys G χ c M)
    (hmax : ∀ N, Sys G χ c N → N.card ≤ M.card) (hP : ∀ p ∈ P, FreeNbr G χ c M p)
    (hu : 3 ≤ P.card) (hL : ∀ l ∈ L, l.1 ∈ P ∧ Leg G c l) {i : V × V} (hi : i ∈ M) :
    (L.filter (Clean χ M (χ s(c, i.1)))).card +
      (L.filter (Clean χ M (χ s(i.1, i.2)))).card ≤ P.card := by
  have inj : ∀ (d : C), ∀ y ∈ L.filter (Clean χ M d),
      ∀ y' ∈ L.filter (Clean χ M d),
      y.1 = y'.1 → y = y' := by
    intro d y hy y' hy' h
    obtain ⟨hy, -, e⟩ := Finset.mem_filter.1 hy
    obtain ⟨hy', -, e'⟩ := Finset.mem_filter.1 hy'
    refine Prod.ext h ?_
    by_contra hne
    refine hp y.1 y.2 y'.2 (hL y hy).2.step (h ▸ (hL y' hy').2.step) hne ?_
    rw [e, h, e']
  have card : ∀ (d : C),
      (L.filter (Clean χ M d)).card ≤ P.card := fun d =>
    Finset.card_le_card_of_injOn Prod.fst (fun y hy => (hL y (Finset.mem_filter.1 hy).1).1)
      fun y hy y' hy' h => inj d y hy y' hy' h
  have hii := (hM.leg i hi).colors hp
  refine pair_count (c := c) hC hu (fun y hy => (hL y (Finset.mem_filter.1 hy).1).2)
    (fun y hy => (hL y (Finset.mem_filter.1 hy).1).2) (inj _) (inj _) ?_ ?_ (card _) (card _)
  · rintro y hy z hz rfl
    exact hii ((Finset.mem_filter.1 hy).2.2.symm.trans (Finset.mem_filter.1 hz).2.2)
  · intro y hy z hz hne
    obtain ⟨hy, ty, ey⟩ := Finset.mem_filter.1 hy
    obtain ⟨hz, tz, ez⟩ := Finset.mem_filter.1 hz
    have fy := hP _ (hL y hy).1
    have fz := hP _ (hL z hz).1
    by_contra htip
    have hsub : ∀ j ∈ M.erase i, j ∈ M ∧ Far χ c i j := fun j hj =>
      ⟨Finset.mem_of_mem_erase hj, hM.far i hi j (Finset.mem_of_mem_erase hj)
        (Finset.ne_of_mem_erase hj).symm⟩
    obtain ⟨s1, c1⟩ := (hM.mono (Finset.erase_subset i M)).insert (hL z hz).2 fun j hj =>
      ⟨tz j (hsub j hj).1, (fz.col j (hsub j hj).1).1, (fz.col j (hsub j hj).1).2,
        ez ▸ (hsub j hj).2.sb, ez ▸ (hsub j hj).2.ss⟩
    obtain ⟨s2, c2⟩ := s1.insert (hL y hy).2 (by
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact ⟨htip, hp _ _ _ fy.adj fz.adj hne, ez ▸ (fy.col i hi).2,
          ey ▸ (fz.col i hi).1.symm, by rw [ey, ez]; exact hii⟩
      · exact ⟨ty j (hsub j hj).1, (fy.col j (hsub j hj).1).1, (fy.col j (hsub j hj).1).2,
          ey ▸ (hsub j hj).2.bb, ey ▸ (hsub j hj).2.bs⟩)
    have := hmax _ s2
    have := Finset.card_erase_add_one hi
    omega

lemma legs_le (hp : IsProper G χ) (hC : NoThree G) (hM : Sys G χ c M)
    (hmax : ∀ N, Sys G χ c N → N.card ≤ M.card) (hP : ∀ p ∈ P, FreeNbr G χ c M p)
    (hu : 3 ≤ P.card) (hL : ∀ l ∈ L, l.1 ∈ P ∧ Leg G c l) :
    L.card ≤ M.card * (P.card + 1) := by
  have hsub : L ⊆ M.biUnion fun i => (L.filter fun l => l.2 = i.2) ∪
      ((L.filter (Clean χ M (χ s(c, i.1)))) ∪
        (L.filter (Clean χ M (χ s(i.1, i.2))))) := by
    intro l hl
    by_contra hcon
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter, hl, true_and,
      not_exists, not_and, not_or] at hcon
    have ht : ∀ j ∈ M, l.2 ≠ j.2 := fun j hj => (hcon j hj).1
    have hf := hP _ (hL l hl).1
    obtain ⟨s, hs⟩ := hM.insert (hL l hl).2 fun j hj =>
      ⟨ht j hj, (hf.col j hj).1, (hf.col j hj).2, fun e => (hcon j hj).2.1 ⟨ht, e⟩,
        fun e => (hcon j hj).2.2 ⟨ht, e⟩⟩
    have := hmax _ s
    omega
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun i hi => ?_)
  have h1 := bad_le hC hM hP hL hi
  have h2 := good_le hp hC hM hmax hP hu hL hi
  have h3 := Finset.card_union_le (L.filter fun l => l.2 = i.2)
    ((L.filter (Clean χ M (χ s(c, i.1)))) ∪
        (L.filter (Clean χ M (χ s(i.1, i.2)))))
  have h4 := Finset.card_union_le
    (L.filter (Clean χ M (χ s(c, i.1))))
    (L.filter (Clean χ M (χ s(i.1, i.2))))
  omega

end Count

section General

open scoped Classical

variable {V : Type u} {C : Type v} {G : SimpleGraph V} {χ : Sym2 V → C} {c : V}

lemma exists_center [Fintype V] (G : SimpleGraph V) (K : ℕ)
    (h : K * Fintype.card V < ∑ v, G.degree v) :
    ∃ c, K < G.degree c ∧
      ∑ w ∈ G.neighborFinset c, max 0 ((K : ℝ) / G.degree w - 1) < (G.degree c : ℝ) - K := by
  by_contra hcon
  push Not at hcon
  have swap : ∑ v, ∑ w ∈ G.neighborFinset v, max 0 ((K : ℝ) / G.degree w - 1) =
      ∑ w, (G.degree w : ℝ) * max 0 ((K : ℝ) / G.degree w - 1) := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun w => G.neighborFinset w)]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    · intro x y
      simp [G.adj_comm]
  have h1 : ∀ v, (G.degree v : ℝ) - K + max 0 ((K : ℝ) - G.degree v) ≤
      ∑ w ∈ G.neighborFinset v, max 0 ((K : ℝ) / G.degree w - 1) := by
    intro v
    rcases lt_or_ge K (G.degree v) with hv | hv
    · have : (K : ℝ) < G.degree v := by exact_mod_cast hv
      rw [max_eq_left (by linarith), add_zero]
      exact hcon v hv
    · have : (G.degree v : ℝ) ≤ K := by exact_mod_cast hv
      rw [max_eq_right (by linarith), show (G.degree v : ℝ) - K + (K - G.degree v) = 0 by ring]
      exact Finset.sum_nonneg fun w _ => le_max_left _ _
  have h2 : ∀ w, (G.degree w : ℝ) * max 0 ((K : ℝ) / G.degree w - 1) ≤
      max 0 ((K : ℝ) - G.degree w) := by
    intro w
    rcases (Nat.cast_nonneg (α := ℝ) (G.degree w)).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have e : (G.degree w : ℝ) * ((K : ℝ) / G.degree w - 1) = K - G.degree w := by
        field_simp
      rw [mul_max_of_nonneg _ _ h0.le, mul_zero, e]
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h1 v
  have h4 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h2 v
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, swap] at h3
  have h5 : (K : ℝ) * Fintype.card V < ∑ v, (G.degree v : ℝ) := by exact_mod_cast h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
  linarith [mul_comm (K : ℝ) (Fintype.card V)]

lemma exists_max [Fintype V] : ∃ M, Sys G χ c M ∧ ∀ N, Sys G χ c N → N.card ≤ M.card := by
  obtain ⟨M, hM, h⟩ := Finset.exists_max_image (Finset.univ.filter (Sys G χ c)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp, by simp⟩⟩
  exact ⟨M, (Finset.mem_filter.1 hM).2, fun N hN =>
    h N (Finset.mem_filter.2 ⟨Finset.mem_univ _, hN⟩)⟩

variable {M : Finset (V × V)} {P : Finset V}

lemma free_count [Fintype V] (hp : IsProper G χ) : ∃ P : Finset V, (∀ p ∈ P, FreeNbr G χ c M p) ∧
    P ⊆ G.neighborFinset c ∧ G.degree c ≤ P.card + 2 * M.card := by
  refine ⟨(G.neighborFinset c).filter (FreeNbr G χ c M), fun p h => (Finset.mem_filter.1 h).2,
    Finset.filter_subset _ _, ?_⟩
  have h1 := Finset.card_filter_add_card_filter_not (s := G.neighborFinset c) (FreeNbr G χ c M)
  have h2 : ((G.neighborFinset c).filter fun w => ¬ FreeNbr G χ c M w).card ≤
      (M.biUnion fun p => {χ s(c, p.1), χ s(p.1, p.2)}).card := by
    refine Finset.card_le_card_of_injOn (fun w => χ s(c, w)) ?_ ?_
    · intro w hw
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hw
      by_contra hcon
      refine h4 ⟨(G.mem_neighborFinset c w).1 h3, fun j hj => ⟨fun h => ?_, fun h => ?_⟩⟩
      · exact hcon (Finset.mem_biUnion.2 ⟨j, hj, by simp [h]⟩)
      · exact hcon (Finset.mem_biUnion.2 ⟨j, hj, by simp [h]⟩)
    · intro w hw w' hw' h
      by_contra hne
      exact hp c w w' ((G.mem_neighborFinset c w).1 (Finset.mem_filter.1 hw).1)
        ((G.mem_neighborFinset c w').1 (Finset.mem_filter.1 hw').1) hne h
  have h3 := Finset.card_biUnion_le_card_mul M
    (fun p => ({χ s(c, p.1), χ s(p.1, p.2)} : Finset C)) 2 fun _ _ => Finset.card_le_two
  rw [G.card_neighborFinset_eq_degree] at h1
  omega

lemma copy_of_sys [Fintype V] {a m : ℕ} (hp : IsProper G χ)
    (ht : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z) (hM : Sys G χ c M)
    (ha : a ≤ M.card) (hd : 2 * a + m ≤ G.degree c) : HasRainbowCopy (spider a m) G χ := by
  obtain ⟨N, hN, hNc⟩ := Finset.exists_subset_card_eq ha
  obtain ⟨P, hP, -, hPc⟩ := free_count hp (M := N) (c := c)
  obtain ⟨L, hL, hLc⟩ := Finset.exists_subset_card_eq (show m ≤ P.card by omega)
  let e := (N.equivFinOfCardEq hNc).symm
  let l := (L.equivFinOfCardEq hLc).symm
  have hs := hM.mono hN
  exact copy_of_data hp ht (fun i => (e i).1) (fun j => (l j).1) (fun i => hs.leg _ (e i).2)
    (fun i j hij => hs.far _ (e i).2 _ (e j).2 fun h => hij (e.injective (Subtype.ext h)))
    (fun j => (hP _ (hL (l j).2)).adj) (Subtype.val_injective.comp l.injective)
    fun j i => (hP _ (hL (l j).2)).col _ (e i).2

lemma degree_sum_le [Fintype V] (hp : IsProper G χ) (hC : NoThree G) (hM : Sys G χ c M)
    (hmax : ∀ N, Sys G χ c N → N.card ≤ M.card) (hP : ∀ p ∈ P, FreeNbr G χ c M p)
    (hu : 3 ≤ P.card) : ∑ p ∈ P, G.degree p ≤ P.card + M.card * (P.card + 1) := by
  have h := legs_le (L := (P.sigma fun p => (G.neighborFinset p).erase c).image
    fun s => (s.1, s.2)) hp hC hM hmax hP hu (by
      intro l hl
      obtain ⟨⟨p, x⟩, hs, rfl⟩ := Finset.mem_image.1 hl
      obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hs
      obtain ⟨h3, h4⟩ := Finset.mem_erase.1 h2
      exact ⟨h1, (hP p h1).adj, (G.mem_neighborFinset p x).1 h4, h3⟩)
  rw [Finset.card_image_of_injective _ (by rintro ⟨p, x⟩ ⟨q, y⟩ h; simpa using h),
    Finset.card_sigma] at h
  have h2 : ∑ p ∈ P, G.degree p = ∑ p ∈ P, (((G.neighborFinset p).erase c).card + 1) :=
    Finset.sum_congr rfl fun p hq => by
      rw [Finset.card_erase_add_one ((G.mem_neighborFinset p c).2 (hP p hq).adj.symm),
        G.card_neighborFinset_eq_degree]
  rw [h2, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  omega

lemma general_case [Fintype V] {a m : ℕ} (hm : 1 ≤ m)
    (ht : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z) (hC : NoThree G) (hp : IsProper G χ)
    (hd : (2 * a + m - 1) * Fintype.card V < ∑ v, G.degree v) :
    HasRainbowCopy (spider a m) G χ := by
  obtain ⟨c, hc, hw⟩ := exists_center G _ hd
  obtain ⟨M, hM, hmax⟩ := exists_max (G := G) (χ := χ) (c := c)
  by_cases hs : a ≤ M.card
  · exact copy_of_sys hp ht hM hs (by omega)
  exfalso
  obtain ⟨P, hP, hPN, hPc⟩ := free_count hp (M := M) (c := c)
  have hu : 3 ≤ P.card := by omega
  have hS := degree_sum_le hp hC hM hmax hP hu
  have hK : 2 * M.card + 2 ≤ 2 * a + m - 1 := by omega
  have pos : ∀ p ∈ P, (0 : ℝ) < G.degree p := fun p hq => by
    exact_mod_cast (G.degree_pos_iff_exists_adj p).2 ⟨c, (hP p hq).adj.symm⟩
  generalize 2 * a + m - 1 = K at hc hw hK
  have sed := Finset.sq_sum_div_le_sum_sq_div P (fun _ => (1 : ℝ)) pos
  have low : ∑ p ∈ P, ((K : ℝ) / G.degree p - 1) ≤
      ∑ w ∈ G.neighborFinset c, max 0 ((K : ℝ) / G.degree w - 1) :=
    (Finset.sum_le_sum fun p _ => le_max_right 0 _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hPN fun _ _ _ => le_max_left _ _)
  have e1 : ∑ p ∈ P, ((K : ℝ) / G.degree p - 1) =
      K * ∑ p ∈ P, (1 : ℝ) ^ 2 / G.degree p - P.card := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    simp [div_eq_mul_inv]
  have Spos : (0 : ℝ) < ∑ p ∈ P, (G.degree p : ℝ) :=
    Finset.sum_pos pos (Finset.card_pos.1 (by omega))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at sed
  have hS' : ∑ p ∈ P, (G.degree p : ℝ) ≤ P.card + M.card * (P.card + 1) := by
    exact_mod_cast hS
  have hPc' : (G.degree c : ℝ) ≤ P.card + 2 * M.card := by exact_mod_cast hPc
  have hK' : 2 * (M.card : ℝ) + 2 ≤ K := by exact_mod_cast hK
  have hu' : (3 : ℝ) ≤ P.card := by exact_mod_cast hu
  have hM0 : (0 : ℝ) ≤ M.card := Nat.cast_nonneg _
  generalize ∑ p ∈ P, (G.degree p : ℝ) = S at sed Spos hS'
  have hKS : (K : ℝ) * ((P.card : ℝ) ^ 2 / S) < 2 * P.card - 2 := by
    have := mul_le_mul_of_nonneg_left sed (Nat.cast_nonneg (α := ℝ) K)
    linarith
  rw [← mul_div_assoc, div_lt_iff₀ Spos] at hKS
  have t1 : (2 * (M.card : ℝ) + 2) * (P.card : ℝ) ^ 2 ≤ K * (P.card : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hK' (sq_nonneg _)
  have t2 : (2 * (P.card : ℝ) - 2) * S ≤
      (2 * P.card - 2) * (P.card + M.card * (P.card + 1)) :=
    mul_le_mul_of_nonneg_left hS' (by linarith)
  nlinarith

lemma two_ncard [Fintype V] (H : SimpleGraph V) :
    2 * H.edgeSet.ncard = ∑ v, H.degree v := by
  rw [H.sum_degrees_eq_twice_card_edges, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

end General

section Cube

variable {n : ℕ}

def FlipAt (x y : Fin n → Bool) (i : Fin n) : Prop := ∀ j, x j ≠ y j ↔ j = i

lemma cube_adj {x y : Fin n → Bool} : (cube n).Adj x y ↔ ∃ i, FlipAt x y i := by
  simp only [cube, hammingDist, Finset.card_eq_one, Finset.ext_iff, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_singleton, FlipAt]

lemma bool_ne : ∀ p q r : Bool, p ≠ q → q ≠ r → p = r := by decide

lemma FlipAt.symm {x y : Fin n → Bool} {i : Fin n} (h : FlipAt x y i) : FlipAt y x i :=
  fun j => ne_comm.trans (h j)

lemma FlipAt.off {x y : Fin n → Bool} {i j : Fin n} (h : FlipAt x y i) (hj : j ≠ i) : x j = y j :=
  not_not.1 (mt (h j).1 hj)

lemma FlipAt.on {x y : Fin n → Bool} {i : Fin n} (h : FlipAt x y i) : x i ≠ y i := (h i).2 rfl

lemma FlipAt.unique {x y z : Fin n → Bool} {i : Fin n} (h : FlipAt x y i) (h' : FlipAt x z i) :
    y = z := by
  funext j
  by_cases hj : j = i
  · subst hj
    exact bool_ne _ _ _ h.on.symm h'.on
  · rw [← h.off hj, h'.off hj]

lemma cube_tri (x y z : Fin n → Bool) (h1 : (cube n).Adj x y) (h2 : (cube n).Adj y z) :
    ¬ (cube n).Adj x z := by
  intro h3
  obtain ⟨i, hi⟩ := cube_adj.1 h1
  obtain ⟨j, hj⟩ := cube_adj.1 h2
  obtain ⟨k, hk⟩ := cube_adj.1 h3
  rcases eq_or_ne i j with rfl | hij
  · exact hk.on (congrFun (hi.symm.unique hj) k)
  · have e1 : i = k := (hk i).1 (hj.off hij ▸ hi.on)
    have e2 : j = k := (hk j).1 (hi.off hij.symm ▸ hj.on)
    exact hij (e1.trans e2.symm)

lemma cube_noThree : NoThree (cube n) := by
  have aux : ∀ x y : Fin n → Bool, x ≠ y → ∀ p q, ∀ i i' k, FlipAt x p i → FlipAt y p i' →
      FlipAt x q k → (cube n).Adj y q → p ≠ q → k = i' := by
    intro x y hxy p q i i' k h1 h2 h3 h4 hpq
    obtain ⟨k', h4⟩ := cube_adj.1 h4
    have hki : k ≠ i := fun h => hpq (h1.unique (h ▸ h3))
    have hkk : k ≠ k' := fun h => hxy (h3.symm.unique (h ▸ h4.symm))
    by_contra hk
    exact h3.on ((h1.off hki).trans ((h2.off hk).symm.trans (h4.off hkk)))
  intro x y hxy p q r h1 h2 h3 h4 h5 h6 hpq hpr
  obtain ⟨i, hi⟩ := cube_adj.1 h1
  obtain ⟨i', hi'⟩ := cube_adj.1 h2
  obtain ⟨k, hk⟩ := cube_adj.1 h3
  obtain ⟨l, hl⟩ := cube_adj.1 h5
  have e1 := aux x y hxy p q i i' k hi hi' hk h4 hpq
  have e2 := aux x y hxy p r i i' l hi hi' hl h6 hpr
  subst e1 e2
  exact hk.unique hl

lemma cube_case {C : Type v} {a m : ℕ} (hm : 1 ≤ m) (H : SimpleGraph (Fin n → Bool))
    (χ : Sym2 (Fin n → Bool) → C) (hH : H ≤ cube n)
    (he : (2 * a + m - 1) * 2 ^ (n - 1) < H.edgeSet.ncard) (hp : IsProper H χ) :
    HasRainbowCopy (spider a m) H χ := by
  classical
  refine general_case hm (fun x y z h1 h2 h3 => cube_tri x y z (hH h1) (hH h2) (hH h3))
    (fun x y hxy p q r h1 h2 h3 h4 h5 h6 => cube_noThree x y hxy p q r (hH h1) (hH h2) (hH h3)
      (hH h4) (hH h5) (hH h6)) hp ?_
  have h1 := two_ncard H
  have h2 : 2 ^ n ≤ 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 := Nat.mul_le_mul_left (2 * a + m - 1) h2
  have h4 : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  rw [h4]
  convert lt_of_le_of_lt h3 (show _ < 2 * H.edgeSet.ncard by linarith) using 1
  rw [h1]

end Cube

section Exact

variable {n : ℕ}

lemma spider_ncard (a m : ℕ) : (spider a m).edgeSet.ncard = 2 * a + m := by
  let g : Fin a ⊕ Fin a ⊕ Fin m → Sym2 (SpiderVertex a m) := fun
    | .inl i => s(.center, .mid i)
    | .inr (.inl i) => s(.mid i, .tip i)
    | .inr (.inr j) => s(.center, .leaf j)
  have hg : Function.Injective g := by
    rintro (i | i | i) (j | j | j) h <;> simp [g] at h ⊢ <;> exact h
  have hr : (spider a m).edgeSet = Set.range g := by
    ext e
    constructor
    · intro he
      rcases spider_edge he with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨.inl i, rfl⟩
      · exact ⟨.inr (.inl i), rfl⟩
      · exact ⟨.inr (.inr j), rfl⟩
    · rintro ⟨i | i | i, rfl⟩ <;> simp [g, spider]
  rw [hr, ← Set.image_univ, Set.ncard_image_of_injective _ hg, Set.ncard_univ]
  simp
  ring

lemma star_ncard (k : ℕ) : (completeBipartiteGraph (Fin 1) (Fin k)).edgeSet.ncard = k := by
  let g : Fin k → Sym2 (Fin 1 ⊕ Fin k) := fun i => s(.inl 0, .inr i)
  have hg : Function.Injective g := by
    intro i j h
    simpa [g] using h
  have hr : (completeBipartiteGraph (Fin 1) (Fin k)).edgeSet = Set.range g := by
    ext e
    constructor
    · induction e with
      | _ x y =>
        rcases x with x | x <;> rcases y with y | y <;> intro he <;> simp at he
        · exact ⟨y, by simp [g, Subsingleton.elim x 0]⟩
        · exact ⟨x, by simp [g, Subsingleton.elim y 0]⟩
    · rintro ⟨i, rfl⟩
      simp [g]
  rw [hr, ← Set.image_univ, Set.ncard_image_of_injective _ hg, Set.ncard_univ]
  simp

lemma star_copy {V : Type u} {C : Type v} {H : SimpleGraph V} {χ : Sym2 V → C} {k : ℕ}
    (h : HasRainbowCopy (spider 0 k) H χ) :
    HasRainbowCopy (completeBipartiteGraph (Fin 1) (Fin k)) H χ := by
  obtain ⟨f, hf⟩ := h
  let g : Fin 1 ⊕ Fin k → SpiderVertex 0 k := fun
    | .inl _ => .center
    | .inr j => .leaf j
  have hg : Function.Injective g := by
    rintro (x | x) (y | y) h
    · rw [Subsingleton.elim x y]
    · cases h
    · cases h
    · cases h; rfl
  have hadj : ∀ x y, (completeBipartiteGraph (Fin 1) (Fin k)).Adj x y →
      (spider 0 k).Adj (g x) (g y) := by
    rintro (x | x) (y | y) h <;> simp [g, spider] at h ⊢
  refine ⟨f.comp ⟨⟨g, fun {x y} h => hadj x y h⟩, hg⟩, fun e he e' he' h => ?_⟩
  have hmem : ∀ e ∈ (completeBipartiteGraph (Fin 1) (Fin k)).edgeSet,
      e.map g ∈ (spider 0 k).edgeSet := by
    intro e he
    induction e with
    | _ x y => exact hadj x y he
  refine Sym2.map.injective hg (hf (hmem e he) (hmem e' he') ?_)
  simpa [Sym2.map_map] using h

def slab (n j : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := ∃ i : Fin n, i.val < j ∧ FlipAt x y i
  symm := ⟨fun _ _ ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ => h.on rfl⟩

def direction (n : ℕ) : Sym2 (Fin n → Bool) → ℕ :=
  Sym2.lift ⟨fun x y => ∑ i, if x i ≠ y i then i.val else 0, fun x y =>
    Finset.sum_congr rfl fun i _ => by simp only [ne_comm]⟩

lemma direction_flip {x y : Fin n → Bool} {i : Fin n} (h : FlipAt x y i) :
    direction n s(x, y) = i.val := by
  have : direction n s(x, y) = ∑ j, if x j ≠ y j then j.val else 0 := rfl
  rw [this, Finset.sum_congr rfl fun j _ => if_congr (h j) rfl rfl]
  simp

lemma slab_proper (j : ℕ) : IsProper (slab n j) (direction n) := by
  rintro x y z ⟨i, -, hi⟩ ⟨k, -, hk⟩ hne h
  rw [direction_flip hi, direction_flip hk] at h
  obtain rfl := Fin.ext h
  exact hne (hi.unique hk)

lemma slab_no_copy {W : Type w} (T : SimpleGraph W) {j : ℕ} (hT : j < T.edgeSet.ncard) :
    ¬ HasRainbowCopy T (slab n j) (direction n) := by
  rintro ⟨f, hf⟩
  have h := Set.ncard_le_ncard_of_injOn (t := Set.Iio j) _ (fun e he => ?_) hf (Set.finite_Iio j)
  · simp at h
    omega
  · induction e with
    | _ x y =>
      obtain ⟨i, hi, h⟩ := f.toHom.map_adj he
      exact (direction_flip h).trans_lt hi

lemma slab_ncard (n j : ℕ) : (slab n j).edgeSet.ncard = min n j * 2 ^ (n - 1) := by
  classical
  have hdeg : ∀ x, (slab n j).degree x = min n j := by
    intro x
    rw [← Fin.card_filter_val_lt, ← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    have hflip : ∀ i, FlipAt x (Function.update x i (!x i)) i := by
      intro i k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    refine Finset.card_bij (fun i _ => Function.update x i (!x i)) ?_ ?_ ?_
    · intro i hi
      exact (SimpleGraph.mem_neighborFinset _ _ _).2 ⟨i, (Finset.mem_filter.1 hi).2, hflip i⟩
    · intro i _ k _ h
      exact (hflip k i).1 (h ▸ (hflip i).on)
    · intro y hy
      obtain ⟨i, hi, h⟩ := (SimpleGraph.mem_neighborFinset _ _ _).1 hy
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, (hflip i).unique h⟩
  have h := two_ncard (slab n j)
  simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  rcases n with _ | n
  · simp at h ⊢
    exact h
  · simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, pow_succ] at h
    rw [Nat.add_sub_cancel]
    linarith

lemma exStar_cube {W : Type w} (T : SimpleGraph W) {k : ℕ} (hk : 1 ≤ k)
    (hT : T.edgeSet.ncard = k)
    (h : ∀ (H : SimpleGraph (Fin n → Bool)) (χ : Sym2 (Fin n → Bool) → ℕ), H ≤ cube n →
      (k - 1) * 2 ^ (n - 1) < H.edgeSet.ncard → IsProper H χ → HasRainbowCopy T H χ) :
    exStar (cube n) T = min (k - 1) n * 2 ^ (n - 1) := by
  have hle : ∀ H : SimpleGraph (Fin n → Bool), H ≤ cube n →
      H.edgeSet.ncard ≤ n * 2 ^ (n - 1) := by
    intro H hH
    have h1 : H ≤ slab n n := fun x y hxy => by
      obtain ⟨i, hi⟩ := cube_adj.1 (hH hxy)
      exact ⟨i, i.2, hi⟩
    have h2 := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono h1) (Set.toFinite _)
    rwa [slab_ncard, min_self] at h2
  have hmem : ∃ H : SimpleGraph (Fin n → Bool), H ≤ cube n ∧
      H.edgeSet.ncard = min (k - 1) n * 2 ^ (n - 1) ∧
      ∃ χ : Sym2 (Fin n → Bool) → ℕ, IsProper H χ ∧ ¬ HasRainbowCopy T H χ :=
    ⟨slab n (k - 1), fun x y ⟨i, _, hi⟩ => cube_adj.2 ⟨i, hi⟩, by rw [slab_ncard, min_comm],
      direction n, slab_proper _, slab_no_copy T (by omega)⟩
  refine le_antisymm (csSup_le ⟨_, hmem⟩ ?_) (le_csSup ⟨n * 2 ^ (n - 1), ?_⟩ hmem)
  · rintro e ⟨H, hH, rfl, χ, hp, hno⟩
    rcases le_total (k - 1) n with hc | hc
    · rw [min_eq_left hc]
      exact not_lt.1 fun hlt => hno (h H χ hH hlt hp)
    · rw [min_eq_right hc]
      exact hle H hH
  · rintro e ⟨H, hH, rfl, -⟩
    exact hle H hH

end Exact

theorem rainbow_spiders (a m : ℕ) (hm : 1 ≤ m) :
    (∀ (V : Type u) (C : Type v) [Finite V] (G : SimpleGraph V) (χ : Sym2 V → C),
      G.CliqueFree 3 → (∀ x y, x ≠ y → (G.commonNeighbors x y).ncard ≤ 2) →
      (2 * a + m - 1) * Nat.card V < 2 * G.edgeSet.ncard → IsProper G χ →
      HasRainbowCopy (spider a m) G χ) ∧
    (∀ (n : ℕ) (C : Type v) (H : SimpleGraph (Fin n → Bool)) (χ : Sym2 (Fin n → Bool) → C),
      H ≤ cube n → (2 * a + m - 1) * 2 ^ (n - 1) < H.edgeSet.ncard → IsProper H χ →
      HasRainbowCopy (spider a m) H χ) ∧
    ∀ n : ℕ, exStar (cube n) (spider a m) = min (2 * a + m - 1) n * 2 ^ (n - 1) ∧
      exStar (cube n) (completeBipartiteGraph (Fin 1) (Fin (2 * a + m))) =
        min (2 * a + m - 1) n * 2 ^ (n - 1) := by
  refine ⟨?_, fun n C H χ hH he hp => cube_case hm H χ hH he hp, fun n => ⟨?_, ?_⟩⟩
  · intro V C _ G χ h3 h2 he hp
    classical
    have := Fintype.ofFinite V
    refine general_case hm (fun x y z hxy hyz hxz =>
      h3 {x, y, z} (SimpleGraph.is3Clique_triple_iff.2 ⟨hxy, hxz, hyz⟩)) ?_ hp ?_
    · intro x y hxy p q r h1 h2' h3 h4 h5 h6 hpq hpr
      by_contra hqr
      have hlt : 2 < (G.commonNeighbors x y).ncard := (Set.two_lt_ncard (Set.toFinite _)).2
        ⟨p, ⟨h1, h2'⟩, q, ⟨h3, h4⟩, r, ⟨h5, h6⟩, hpq, hpr, hqr⟩
      exact absurd hlt (not_lt.2 (h2 x y hxy))
    · rw [← two_ncard, ← Nat.card_eq_fintype_card]
      exact he
  · exact exStar_cube _ (by omega) (spider_ncard a m) fun H χ hH he hp =>
      cube_case hm H χ hH he hp
  · refine exStar_cube _ (by omega) (star_ncard _) fun H χ hH he hp =>
      star_copy (cube_case (a := 0) (m := 2 * a + m) (by omega) H χ hH ?_ hp)
    simpa using he

end Erdos548.RainbowSpiders
