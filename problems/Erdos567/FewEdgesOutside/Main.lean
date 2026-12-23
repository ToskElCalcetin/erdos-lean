import Mathlib

open Finset SimpleGraph

namespace Erdos567.FewEdgesOutside

def H5 : SimpleGraph (Fin 5) := .cycleGraph 5 ⊔ .edge 0 2 ⊔ .edge 1 3

section
open scoped Classical

variable {V W : Type*} {G : SimpleGraph V} {F : SimpleGraph W}

noncomputable def nb (G : SimpleGraph V) (x : V) (U : Finset V) : Finset V := {y ∈ U | G.Adj x y}

theorem mem_nb {x y : V} {U : Finset V} : y ∈ nb G x U ↔ y ∈ U ∧ G.Adj x y := by simp [nb]

theorem nb_mono {x : V} {U T : Finset V} (h : U ⊆ T) : #(nb G x U) ≤ #(nb G x T) :=
  card_le_card (filter_subset_filter _ h)

theorem nb_comm (A B : Finset V) : ∑ a ∈ A, #(nb G a B) = ∑ b ∈ B, #(nb G b A) := by
  simpa only [nb, bipartiteAbove, bipartiteBelow, G.adj_comm] using
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := B) G.Adj

theorem markov (A : Finset V) (g : V → ℕ) (L c : ℕ) (h : ∑ a ∈ A, g a ≤ c) :
    #{a ∈ A | L ≤ g a} * L ≤ c :=
  (card_nsmul_le_sum _ g L (by simp)).trans
    ((sum_le_sum_of_subset (filter_subset _ _)).trans h)

def PEmb (F : SimpleGraph W) (G : SimpleGraph V) (A : Finset W) (f : W → V) : Prop :=
  Set.InjOn f A ∧ ∀ a ∈ A, ∀ b ∈ A, F.Adj a b → ¬ G.Adj (f a) (f b)

theorem indep (d k : ℕ) : ∀ X : Finset V, (∀ x ∈ X, #(nb G x X) ≤ d) → k * (d + 1) ≤ #X →
    ∃ I ⊆ X, #I = k ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  induction k with
  | zero => exact fun X _ _ => ⟨∅, by simp⟩
  | succ k ih =>
    intro X hd hk
    obtain ⟨x, hx⟩ : X.Nonempty := card_pos.1 (by nlinarith)
    have h1 := hd x hx
    have h2 : #X ≤ #((X \ nb G x X).erase x) + (d + 1) := by
      have := pred_card_le_card_erase (s := X \ nb G x X) (a := x)
      have := le_card_sdiff (nb G x X) X
      omega
    have hs : (X \ nb G x X).erase x ⊆ X := (erase_subset _ _).trans sdiff_subset
    obtain ⟨I, hI, hc, hi⟩ := ih _ (fun y hy => (nb_mono hs).trans (hd y (hs hy)))
      (by rw [add_mul, one_mul] at hk; omega)
    have hx' : ∀ y ∈ I, y ≠ x ∧ ¬ G.Adj x y := fun y hy => by
      have := hI hy
      simp only [mem_erase, mem_sdiff, mem_nb] at this
      tauto
    refine ⟨insert x I, insert_subset hx (hI.trans hs), ?_, ?_⟩
    · rw [card_insert_of_notMem fun h => (hx' x h).1 rfl, hc]
    · simp only [mem_insert]
      rintro a (rfl | ha) b (rfl | hb)
      · exact G.irrefl
      · exact (hx' b hb).2
      · exact fun h => (hx' a ha).2 h.symm
      · exact hi a ha b hb

theorem top (g : W → ℕ) (k : ℕ) : ∀ A : Finset W,
    ∃ B ⊆ A, #B ≤ k ∧ ∀ b ∈ A \ B, g b * (k + 1) ≤ ∑ a ∈ A, g a := by
  induction k with
  | zero => exact fun A => ⟨∅, by simp, by simp, fun b hb => by
      simpa using single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (sdiff_subset hb)⟩
  | succ k ih =>
    intro A
    obtain rfl | hA := A.eq_empty_or_nonempty
    · exact ⟨∅, by simp⟩
    obtain ⟨a, ha, hm⟩ := A.exists_max_image g hA
    obtain ⟨B, hB, hc, hb⟩ := ih (A.erase a)
    refine ⟨insert a B, insert_subset ha (hB.trans (erase_subset _ _)),
      (card_insert_le _ _).trans (by omega), fun b h => ?_⟩
    simp only [mem_sdiff, mem_insert, not_or] at h
    have := hb b (by simp [h])
    have := hm b h.1
    have := add_sum_erase A g ha
    nlinarith

theorem inj [Nonempty V] {A : Finset W} {I : Finset V} (h : #A ≤ #I) :
    ∃ f : W → V, Set.InjOn f A ∧ ∀ a ∈ A, f a ∈ I := by
  obtain ⟨f, h1, h2⟩ := A.finite_toSet.exists_injOn_of_encard_le (t := (I : Set V))
    (by simpa using h)
  exact ⟨f, h2, fun a ha => h1 ha⟩

theorem PEmb.mono {A B : Finset W} {f : W → V} (h : PEmb F G B f) (hs : A ⊆ B) : PEmb F G A f :=
  ⟨h.1.mono (by simpa using hs), fun a ha b hb => h.2 a (hs ha) b (hs hb)⟩

theorem glue {A B : Finset W} {f g : W → V} (hf : PEmb F G A f) (hg : PEmb F G B g)
    (hd : Disjoint A B)
    (h : ∀ a ∈ A, ∀ b ∈ B, f a ≠ g b ∧ (F.Adj a b → ¬ G.Adj (f a) (g b))) :
    ∃ e, PEmb F G (A ∪ B) e ∧ (∀ a ∈ A, e a = f a) ∧ ∀ b ∈ B, e b = g b := by
  have h1 : ∀ a ∈ A, (if a ∈ A then f a else g a) = f a := fun a ha => ite_eq_left ha
  have h2 : ∀ b ∈ B, (if b ∈ A then f b else g b) = g b :=
    fun b hb => ite_eq_right fun ha => disjoint_left.1 hd ha hb
  refine ⟨fun w => if w ∈ A then f w else g w, ⟨?_, ?_⟩, h1, h2⟩
  · intro a ha b hb hab
    simp only [coe_union, Set.mem_union, mem_coe] at ha hb hab
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [h1 a ha, h1 b hb] at hab; exact hf.1 ha hb hab
    · rw [h1 a ha, h2 b hb] at hab; exact absurd hab (h a ha b hb).1
    · rw [h2 a ha, h1 b hb] at hab; exact absurd hab.symm (h b hb a ha).1
    · rw [h2 a ha, h2 b hb] at hab; exact hg.1 ha hb hab
  · intro a ha b hb hab
    rw [mem_union] at ha hb
    dsimp only
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [h1 a ha, h1 b hb]; exact hf.2 a ha b hb hab
    · rw [h1 a ha, h2 b hb]; exact (h a ha b hb).2 hab
    · rw [h2 a ha, h1 b hb]; exact fun k => (h b hb a ha).2 hab.symm k.symm
    · rw [h2 a ha, h2 b hb]; exact hg.2 a ha b hb hab

theorem greedy [Fintype W] {A B : Finset W} {f : W → V} {R : Finset V} {K : ℕ}
    (hf : PEmb F G A f) (hd : Disjoint A B)
    (h1 : ∀ b ∈ B, ∀ a ∈ A, F.Adj b a → #(nb G (f a) R) ≤ K)
    (h2 : ∀ b ∈ B, ∀ a ∈ B, F.Adj b a → ∀ x ∈ R, #(nb G x R) ≤ K)
    (h3 : ∀ b ∈ B, #(nb F b univ) * K + Fintype.card W ≤ #R) :
    ∃ e, PEmb F G (A ∪ B) e ∧ (∀ a ∈ A, e a = f a) ∧ ∀ b ∈ B, e b ∈ R := by
  induction B using Finset.induction_on with
  | empty => exact ⟨f, by simpa using hf, by simp⟩
  | insert b B hb ih =>
    rw [disjoint_insert_right] at hd
    obtain ⟨e, he, e1, e2⟩ := ih hd.2 (fun c hc => h1 c (mem_insert_of_mem hc))
      (fun c hc a ha => h2 c (mem_insert_of_mem hc) a (mem_insert_of_mem ha))
      (fun c hc => h3 c (mem_insert_of_mem hc))
    have hb' : b ∉ A ∪ B := by simp [hd.1, hb]
    have c1 : #((A ∪ B).image e) < Fintype.card W :=
      card_image_le.trans_lt (card_lt_univ_of_notMem hb')
    have c2 : #((nb F b (A ∪ B)).biUnion fun a => nb G (e a) R) ≤ #(nb F b univ) * K := by
      refine (card_biUnion_le_card_mul _ _ K fun a ha => ?_).trans
        (Nat.mul_le_mul_right _ (nb_mono (subset_univ _)))
      rw [mem_nb, mem_union] at ha
      rcases ha with ⟨ha | ha, hab⟩
      · rw [e1 a ha]; exact h1 b (mem_insert_self _ _) a ha hab
      · exact h2 b (mem_insert_self _ _) a (mem_insert_of_mem ha) hab _ (e2 a ha)
    obtain ⟨x, hx, hn⟩ := exists_mem_notMem_of_card_lt_card
      (s := (A ∪ B).image e ∪ (nb F b (A ∪ B)).biUnion fun a => nb G (e a) R) (t := R)
      ((card_union_le _ _).trans_lt (by have := h3 b (mem_insert_self _ _); omega))
    rw [mem_union, not_or, mem_image, mem_biUnion] at hn
    obtain ⟨i, i1, i2, i3⟩ := glue (g := fun _ => x) he (B := {b})
      ⟨by simp, by simp⟩ (by simpa using hb') (fun a ha c hc => by
        rw [mem_singleton] at hc
        subst hc
        exact ⟨fun h => hn.1 ⟨a, ha, h⟩,
          fun h k => hn.2 ⟨a, mem_nb.2 ⟨ha, h.symm⟩, mem_nb.2 ⟨hx, k⟩⟩⟩)
    refine ⟨i, ?_, fun a ha => (i2 a (mem_union_left _ ha)).trans (e1 a ha), fun c hc => ?_⟩
    · rwa [insert_eq, union_comm {b}, ← union_assoc]
    · obtain rfl | hc := mem_insert.1 hc
      · rw [i3 c (mem_singleton_self _)]; exact hx
      · rw [i2 c (mem_union_right _ hc)]; exact e2 c hc

structure Del [Fintype V] (G : SimpleGraph V) (M : ℕ) (U : ℕ → Finset V) (v : ℕ → V) : Prop where
  card : ∀ j ≤ M, #(U j) + j = Fintype.card V
  mem : ∀ j < M, v j ∈ U j
  out : ∀ i j, i < j → v i ∉ U j
  anti : Antitone U
  max : ∀ j < M, ∀ x ∈ U j, #(nb G x (U j)) ≤ #(nb G (v j) (U j))

theorem exists_del [Fintype V] [Nonempty V] (G : SimpleGraph V) {M : ℕ}
    (h : M ≤ Fintype.card V) : ∃ U v, Del G M U v := by
  have hc : ∀ U : Finset V, ∃ x, U.Nonempty → x ∈ U ∧ ∀ y ∈ U, #(nb G y U) ≤ #(nb G x U) :=
    fun U => by
      by_cases hU : U.Nonempty
      · obtain ⟨x, hx⟩ := U.exists_max_image (fun y => #(nb G y U)) hU
        exact ⟨x, fun _ => hx⟩
      · exact ⟨Classical.arbitrary V, fun k => absurd k hU⟩
  choose c hc using hc
  set U : ℕ → Finset V := fun j => (fun U => U.erase (c U))^[j] univ with hU
  have hs : ∀ j, U (j + 1) = (U j).erase (c (U j)) := fun j => Function.iterate_succ_apply' _ _ _
  have ha : Antitone U := antitone_nat_of_succ_le fun j => hs j ▸ erase_subset _ _
  have hk : ∀ j ≤ M, #(U j) + j = Fintype.card V := fun j => by
    induction j with
    | zero => simp [hU]
    | succ j ih =>
      intro hj
      have := ih (by omega)
      rw [hs, card_erase_of_mem (hc _ (card_pos.1 (by omega))).1]
      omega
  have hn : ∀ j < M, (U j).Nonempty := fun j hj => card_pos.1 (by have := hk j hj.le; omega)
  exact ⟨U, fun j => c (U j), hk, fun j hj => (hc _ (hn j hj)).1,
    fun i j hij hm => by simpa [hs] using ha (Nat.succ_le_of_lt hij) hm, ha,
    fun j hj => (hc _ (hn j hj)).2⟩

theorem few [Fintype V] [Fintype W] {M E j : ℕ} {U : ℕ → Finset V} {v : ℕ → V} (h : Del G M U v)
    (hj : j < M) {X : Finset V} (hX : X ⊆ nb G (v j) (U j))
    (h2 : #(nb G (v j) (U j)) ≤ 2 * #X) (hc : ∑ w ∈ X, #(nb G w X).offDiag ≤ 48 * #X)
    (hE : ∑ b, #(nb F b univ) ≤ E) (hM : 40 * E + Fintype.card W ≤ #(U j)) :
    ∃ f, PEmb F G univ f := by
  have : Nonempty V := ⟨v 0⟩
  have hXU : X ⊆ U j := hX.trans (filter_subset _ _)
  have c1 := markov X (fun w => #(nb G w X).offDiag) 110 _ hc
  have c2 : #X ≤ #{w ∈ X | #(nb G w X) ≤ 10} + #{w ∈ X | 110 ≤ #(nb G w X).offDiag} := by
    rw [← card_filter_add_card_filter_not (s := X) (fun w => #(nb G w X) ≤ 10)]
    refine Nat.add_le_add_left (card_le_card fun w hw => ?_) _
    simp only [mem_filter, not_le, offDiag_card] at hw ⊢
    exact ⟨hw.1, Nat.le_sub_of_add_le (by nlinarith)⟩
  set Y : Finset V := {w ∈ X | #(nb G w X) ≤ 10}
  have hY : Y ⊆ X := filter_subset _ _
  obtain ⟨I, hI, hk, hi⟩ := indep (G := G) 10 (#Y / 11) Y
    (fun x hx => (nb_mono hY).trans (mem_filter.1 hx).2) (by omega)
  obtain ⟨B, -, hB, hb⟩ := top (fun b => #(nb F b univ)) (#Y / 11) univ
  obtain ⟨f, f1, f2⟩ := inj (hB.trans hk.ge)
  obtain ⟨e, he, -⟩ := greedy (B := Bᶜ) (F := F) (G := G) (R := U j) (K := #(nb G (v j) (U j)))
    ⟨f1, fun a ha b hb _ => hi _ (f2 a ha) _ (f2 b hb)⟩ disjoint_compl_right
    (fun b _ a ha _ => h.max j hj _ (hXU (hY (hI (f2 a ha))))) (fun _ _ _ _ _ => h.max j hj)
    (fun b hbB => by
      have := hb b (by simpa using hbB)
      have h3 : #(nb G (v j) (U j)) ≤ 40 * (#Y / 11 + 1) := by omega
      have := Nat.mul_le_mul_left #(nb F b univ) h3
      nlinarith)
  exact ⟨e, by simpa using he⟩

def NoH (G : SimpleGraph V) : Prop := ∀ x w y z u, y ≠ z → u ≠ x → u ≠ w → G.Adj x w →
  G.Adj x y → G.Adj x z → G.Adj w y → G.Adj w z → G.Adj u y → ¬ G.Adj u z

theorem noH (h : ¬ H5 ⊑ G) : NoH G := fun x w y z u hyz hx hw h1 h2 h3 h4 h5 h6 h7 => h
  ⟨⟨⟨![y, x, w, z, u], fun {a b} hab => by
    fin_cases a <;> fin_cases b <;>
      simp_all [H5, cycleGraph, SimpleGraph.adj_comm, SimpleGraph.edge] <;>
      exact absurd hab (by decide)⟩, fun a b hab => by
    have := h1.ne
    have := h2.ne
    have := h3.ne
    have := h4.ne
    have := h5.ne
    have := h6.ne
    have := h7.ne
    fin_cases a <;> fin_cases b <;> simp_all⟩⟩

theorem Del.le [Fintype V] {M i j : ℕ} {U : ℕ → Finset V} {v : ℕ → V} (h : Del G M U v)
    (hij : i ≤ j) (hj : j < M) : #(nb G (v j) (U j)) ≤ #(nb G (v i) (U i)) :=
  (nb_mono (h.anti hij)).trans (h.max i (by omega) _ (h.anti hij (h.mem j hj)))

noncomputable def pr [Fintype V] (G : SimpleGraph V) (R : Finset V) (z : V) : Finset V :=
  {y | #(nb G y R) ≤ #(nb G z R) ∧ #(nb G y (nb G z univ)) ≤ 2}

def Lk (G : SimpleGraph V) (X : Finset V) (y z : V) : Prop :=
  y ≠ z ∧ y ∈ X ∧ z ∈ X ∧ ∃ w ∈ X, G.Adj w y ∧ G.Adj w z

theorem lk_card (hG : NoH G) {X : Finset V} {x : V} (hX : ∀ y ∈ X, G.Adj x y) (d : V → ℕ)
    [Fintype V] : ∑ w ∈ X, #(nb G w X).offDiag ≤ 2 * ∑ z, #{y | Lk G X y z ∧ d y ≤ d z} := by
  obtain ⟨T, hT⟩ : ∃ T : Finset (V × V), T = ({q | Lk G X q.1 q.2} : Finset (V × V)) := ⟨_, rfl⟩
  have mT : ∀ q, q ∈ T ↔ Lk G X q.1 q.2 := fun q => by simp [hT]
  have h0 : ∑ w ∈ X, #(nb G w X).offDiag ≤ #T := by
    rw [← card_biUnion]
    · refine card_le_card (biUnion_subset.2 fun w hw q hq => (mT q).2 ?_)
      obtain ⟨a, b, c⟩ := mem_offDiag.1 hq
      rw [mem_nb] at a b
      exact ⟨c, a.1, b.1, w, hw, a.2, b.2⟩
    · intro w hw w' hw' hne
      refine Finset.disjoint_left.2 fun q hq hq' => ?_
      obtain ⟨a, b, c⟩ := mem_offDiag.1 hq
      obtain ⟨a', b', -⟩ := mem_offDiag.1 hq'
      rw [mem_nb] at a b a' b'
      exact hG x w q.1 q.2 w' c (hX w' hw').ne' hne.symm (hX w hw) (hX _ a.1) (hX _ b.1)
        a.2 b.2 a'.2 b'.2
  have h1 : #{q ∈ T | ¬ d q.1 ≤ d q.2} ≤ #{q ∈ T | d q.1 ≤ d q.2} :=
    card_le_card_of_injOn Prod.swap (fun q hq => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hq
      obtain ⟨c, a, b, w, hw, i, j⟩ := (mT q).1 h1
      exact mem_filter.2 ⟨(mT _).2 ⟨c.symm, b, a, w, hw, j, i⟩, (not_le.1 h2).le⟩)
      Prod.swap_injective.injOn
  have h2 := card_filter_add_card_filter_not (s := T) (fun q => d q.1 ≤ d q.2)
  have h3 := card_eq_sum_card_fiberwise (s := {q ∈ T | d q.1 ≤ d q.2}) (t := univ)
    (f := Prod.snd) fun _ _ => mem_univ _
  have h4 := sum_le_sum fun z (_ : z ∈ univ) =>
    card_le_card_of_injOn (s := {q ∈ {q ∈ T | d q.1 ≤ d q.2} | q.2 = z})
      (t := {y | Lk G X y z ∧ d y ≤ d z}) Prod.fst (fun q hq => by
        obtain ⟨h5, rfl⟩ := mem_filter.1 hq
        obtain ⟨h6, k⟩ := mem_filter.1 h5
        exact mem_filter.2 ⟨mem_univ _, (mT q).1 h6, k⟩) fun q hq q' hq' e =>
          Prod.ext e ((mem_filter.1 hq).2.trans (mem_filter.1 hq').2.symm)
  omega

theorem up [Fintype V] {M : ℕ} {U : ℕ → Finset V} {v : ℕ → V} (h : Del G M U v) (hG : NoH G)
    {J : Finset ℕ} (hJ : ∀ j ∈ J, j < M) {X : ℕ → Finset V} {R : Finset V}
    (D0 : ∀ j ∈ J, 0 < #(nb G (v j) (U j))) (hX : ∀ j, X j ⊆ nb G (v j) (U j))
    (hk : ∀ j ∈ J, ∀ z ∈ X j, #(pr G R z) ≤ 4 * #(nb G (v j) (U j))) (z : V) :
    ∑ j ∈ J, (#{y | Lk G (X j) y z ∧ #(nb G y R) ≤ #(nb G z R)} / #(nb G (v j) (U j)) : ℝ) ≤
      4 := by
  obtain ⟨C, hC⟩ : ∃ C : ℕ → Finset V, ∀ j, C j =
    ({y | Lk G (X j) y z ∧ #(nb G y R) ≤ #(nb G z R)} : Finset V) := ⟨_, fun _ => rfl⟩
  have mC : ∀ j, ∀ y ∈ C j, Lk G (X j) y z ∧ #(nb G y R) ≤ #(nb G z R) := fun j y hy => by
    rw [hC, mem_filter] at hy
    exact hy.2
  have xv : ∀ j, ∀ x ∈ X j, x ∈ U j ∧ G.Adj (v j) x := fun j x hx => mem_nb.1 (hX j hx)
  have sB : ∀ j ∈ J, C j ⊆ pr G R z := fun j _ y hy => by
    obtain ⟨⟨c, a1, b1, w, hw, a2, b2⟩, h2⟩ := mC j y hy
    refine mem_filter.2 ⟨mem_univ _, h2,
      (card_le_card (t := {v j, w}) fun u hu => ?_).trans card_le_two⟩
    obtain ⟨u1, u2⟩ := mem_nb.1 hu
    by_contra k
    rw [mem_insert, mem_singleton, not_or] at k
    exact hG (v j) w y z u c k.1 k.2 (xv j w hw).2 (xv j y a1).2 (xv j z b1).2 a2 b2
      u2.symm (mem_nb.1 u1).2.symm
  have ds : ∀ i, ∀ j ∈ J, i < j → ∀ y ∈ C i, y ∉ C j := fun i j hj hij y h1 h2 => by
    obtain ⟨⟨c, a1, b1, w, hw, a2, b2⟩, -⟩ := mC j y h2
    obtain ⟨⟨-, a3, b3, -⟩, -⟩ := mC i y h1
    exact hG (v j) w y z (v i) c (fun e => h.out i j hij (e ▸ h.mem j (hJ j hj)))
      (fun e => h.out i j hij (e ▸ (xv j w hw).1)) (xv j w hw).2 (xv j y a1).2
      (xv j z b1).2 a2 b2 (xv i y a3).2 (xv i z b3).2
  have tot : ∑ j ∈ J, #(C j) ≤ #(pr G R z) := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.2 sB)
    · intro i hi j hj hne
      exact Finset.disjoint_left.2 fun y h1 h2 =>
        hne.lt_or_gt.elim (fun k => ds i j hj k y h1 h2) fun k => ds j i hi k y h2 h1
  have tot' : (∑ j ∈ J, #(C j) : ℝ) ≤ #(pr G R z) := by exact_mod_cast tot
  simp only [← hC]
  refine (sum_le_sum fun j hj => ?_).trans ((sum_mul _ _ (4 / #(pr G R z) : ℝ)).ge.trans
    ((mul_le_mul_of_nonneg_right tot' (by positivity)).trans ?_))
  · obtain k | ⟨y, hy⟩ := (C j).eq_empty_or_nonempty
    · rw [k]; simp
    have b1 : 0 < #(pr G R z) := card_pos.2 ⟨y, sB j hj hy⟩
    have b3 := hk j hj z (mC j y hy).1.2.2.1
    have b4 := D0 j hj
    generalize #(nb G (v j) (U j)) = D at *
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ (by exact_mod_cast b4) (by exact_mod_cast b1), one_mul]
    exact_mod_cast b3
  · rw [mul_div_left_comm]
    exact mul_le_of_le_one_right (by norm_num) (div_self_le_one _)

theorem half {A B : Finset ℕ} {f : ℕ → ℝ} {c : ℝ} (hAB : A ⊆ B) (h0 : ∀ j ∈ B, 0 ≤ f j)
    (h : ∀ j ∈ A, 1 / 2 ≤ f j) (hc : ∑ j ∈ B, f j ≤ c) : #A * (1 / 2 : ℝ) ≤ c := by
  have h1 := card_nsmul_le_sum A f (1 / 2) h
  have h2 := sum_le_sum_of_subset_of_nonneg hAB fun j hj _ => h0 j hj
  rw [nsmul_eq_mul] at h1
  linarith

theorem cheap [Nonempty V] {R : Finset V} {K : ℕ} (hK : ∀ x ∈ R, #(nb G x R) ≤ K) (Φ : W → V → ℝ)
    (h0 : ∀ i, ∀ x, 0 ≤ Φ i x) (A : Finset W) : 2 * (#A * (K + 1)) ≤ #R →
    ∃ a : W → V, PEmb F G A a ∧ (∀ i ∈ A, a i ∈ R) ∧
      ∀ i ∈ A, Φ i (a i) * #R ≤ 2 * ∑ x ∈ R, Φ i x := by
  induction A using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => Classical.arbitrary V, by simp [PEmb], by simp, by simp⟩
  | insert i A hi ih =>
    intro hA
    rw [card_insert_of_notMem hi, add_mul, one_mul] at hA
    obtain ⟨a, a1, a2, a3⟩ := ih (by omega)
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = A.biUnion fun j => insert (a j) (nb G (a j) R) := ⟨_, rfl⟩
    have cZ : #Z ≤ #A * (K + 1) := hZ ▸ card_biUnion_le_card_mul A _ _ fun j hj =>
      (card_insert_le _ _).trans (Nat.succ_le_succ (hK _ (a2 j hj)))
    have c1 := le_card_sdiff Z R
    have c2 : (R \ Z).Nonempty := card_pos.1 (by omega)
    obtain ⟨x, hx, hm⟩ := (R \ Z).exists_min_image (Φ i) c2
    obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
    have hx3 : ∀ j ∈ A, x ∉ insert (a j) (nb G (a j) R) := fun j hj k =>
      hx2 (hZ ▸ mem_biUnion.2 ⟨j, hj, k⟩)
    obtain ⟨e, e1, e2, e3⟩ := glue (g := fun _ => x) a1 (B := {i})
      ⟨by simp, by simp⟩ (by simpa using hi) (fun j hj c _ =>
        ⟨fun k => hx3 j hj (mem_insert.2 (Or.inl k.symm)),
          fun _ k => hx3 j hj (mem_insert_of_mem (mem_nb.2 ⟨hx1, k⟩))⟩)
    have e3 := e3 i (mem_singleton_self i)
    refine ⟨e, by rwa [insert_eq, union_comm], fun j hj => ?_, fun j hj => ?_⟩
    · obtain rfl | hj := mem_insert.1 hj
      · rw [e3]; exact hx1
      · rw [e2 j hj]; exact a2 j hj
    · obtain rfl | hj := mem_insert.1 hj
      · rw [e3]
        have h1 := card_nsmul_le_sum _ _ _ hm
        have h2 : ∑ y ∈ R \ Z, Φ j y ≤ ∑ y ∈ R, Φ j y :=
          sum_le_sum_of_subset_of_nonneg sdiff_subset fun y _ _ => h0 j y
        have h3 : (#R : ℝ) ≤ 2 * #(R \ Z) := by exact_mod_cast show #R ≤ 2 * #(R \ Z) by omega
        have h4 := mul_le_mul_of_nonneg_left h3 (h0 j x)
        rw [nsmul_eq_mul] at h1
        linarith
      · rw [e2 j hj]; exact a3 j hj

theorem av {S : Finset V} {f : V → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x ∈ S, f x ≤ c) :
    (2 / #S : ℝ) * ∑ x ∈ S, f x ≤ 2 * c := by
  have h1 := sum_le_card_nsmul S f c h
  rw [nsmul_eq_mul] at h1
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [show (2 / #S : ℝ) * (#S * c) = 2 * c * (#S / #S) by ring]
  exact mul_le_of_le_one_right (by positivity) (div_self_le_one _)

theorem hal {S T : Finset V} {f : V → ℝ} (h0 : ∀ x ∈ S, 0 ≤ f x) (hT : T ⊆ S)
    (h1 : ∀ x ∈ T, 1 ≤ f x) (hc : #S < 2 * #T) : 1 ≤ (2 / #S : ℝ) * ∑ x ∈ S, f x := by
  have h2 := card_nsmul_le_sum T f 1 h1
  have h3 := sum_le_sum_of_subset_of_nonneg hT fun x hx _ => h0 x hx
  have h4 := card_le_card hT
  have h5 : (0 : ℝ) < #S := by exact_mod_cast show 0 < #S by omega
  have h6 : (#S : ℝ) < 2 * #T := by exact_mod_cast hc
  rw [nsmul_eq_mul, mul_one] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ h5]
  linarith

noncomputable def lam (G : SimpleGraph V) (X R B : Finset V) (z : V) : (V → ℝ) →ₗ[ℝ] ℝ :=
  (2 / #(nb G z X) : ℝ) • ∑ u ∈ nb G z X, ((LinearMap.proj u : (V → ℝ) →ₗ[ℝ] ℝ) +
    (2 / #(nb G u R) : ℝ) • ∑ w ∈ nb G u R, (LinearMap.proj w : (V → ℝ) →ₗ[ℝ] ℝ)) +
    (2 / #B : ℝ) • ∑ y ∈ B, (LinearMap.proj y : (V → ℝ) →ₗ[ℝ] ℝ)

theorem lam_apply {X R B : Finset V} {z : V} (f : V → ℝ) : lam G X R B z f =
    (2 / #(nb G z X) : ℝ) * ∑ u ∈ nb G z X, (f u + (2 / #(nb G u R) : ℝ) * ∑ w ∈ nb G u R, f w) +
      (2 / #B : ℝ) * ∑ y ∈ B, f y := by
  simp [lam, LinearMap.sum_apply]

theorem lam_mono {X R B : Finset V} {z : V} {f g : V → ℝ} (h : ∀ u, f u ≤ g u) :
    lam G X R B z f ≤ lam G X R B z g := by
  rw [lam_apply, lam_apply]
  have h1 : ∀ S : Finset V, ∑ u ∈ S, f u ≤ ∑ u ∈ S, g u := fun S => sum_le_sum fun u _ => h u
  refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => add_le_add (h u)
    (mul_le_mul_of_nonneg_left (h1 _) (by positivity))) (by positivity))
    (mul_le_mul_of_nonneg_left (h1 _) (by positivity))

theorem lam_nonneg {X R B : Finset V} {z : V} {f : V → ℝ} (h : ∀ u, 0 ≤ f u) :
    0 ≤ lam G X R B z f := by
  simpa using lam_mono (G := G) (X := X) (R := R) (B := B) (z := z) (f := 0) (g := f) h

theorem lam_le {X R B : Finset V} {z : V} {f : V → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ u ∈ nb G z X, f u ≤ c) (h2 : ∀ u ∈ R, f u ≤ c) (h3 : ∀ u ∈ B, f u ≤ c) :
    lam G X R B z f ≤ 8 * c := by
  rw [lam_apply]
  have h4 := av (S := nb G z X) (f := fun u => f u + (2 / #(nb G u R) : ℝ) * ∑ w ∈ nb G u R, f w)
    (c := c + 2 * c) (by positivity) fun u hu =>
      add_le_add (h1 u hu) (av hc fun w hw => h2 w (mem_nb.1 hw).1)
  have h5 := av hc h3
  linarith

noncomputable def cl (G : SimpleGraph V) (X R Z : Finset V) : Finset V :=
  {u ∈ X | u ∉ Z ∧ #(nb G u R) ≤ 2 * #(nb G u (R \ Z))}

def Cln [Fintype V] (G : SimpleGraph V) (X R Z : Finset V) (z : V) : Prop :=
  #(nb G z X) ≤ 2 * #(nb G z (cl G X R Z)) ∧ #(pr G R z) ≤ 2 * #(pr G R z \ Z)

theorem drt [Fintype V] {X R Z : Finset V} {z : V} {f : V → ℝ} (h0 : ∀ u, 0 ≤ f u)
    (h1 : ∀ u ∈ Z, 1 ≤ f u) (h : ¬ Cln G X R Z z) : 1 ≤ lam G X R (pr G R z) z f := by
  have p : ∀ S : Finset V, 0 ≤ (2 / #S : ℝ) * ∑ u ∈ S, f u := fun S =>
    mul_nonneg (by positivity) (sum_nonneg fun u _ => h0 u)
  have q : ∀ S : Finset V, #S < 2 * #(S ∩ Z) → 1 ≤ (2 / #S : ℝ) * ∑ u ∈ S, f u := fun S hS =>
    hal (fun u _ => h0 u) inter_subset_left (fun u hu => h1 u (mem_inter.1 hu).2) hS
  rw [lam_apply]
  rw [Cln, not_and_or, not_le, not_le] at h
  obtain h | h := h
  · refine le_add_of_le_of_nonneg (hal (T := nb G z X \ nb G z (cl G X R Z))
      (fun u _ => add_nonneg (h0 u) (p _)) sdiff_subset (fun u hu => ?_) ?_) (p _)
    · obtain ⟨hu, hn⟩ := mem_sdiff.1 hu
      obtain ⟨hu, hz⟩ := mem_nb.1 hu
      by_cases k : u ∈ Z
      · exact le_add_of_le_of_nonneg (h1 u k) (p _)
      · refine le_add_of_nonneg_of_le (h0 u) (q _ ?_)
        have k1 : ¬ #(nb G u R) ≤ 2 * #(nb G u (R \ Z)) := fun k1 =>
          hn (mem_nb.2 ⟨mem_filter.2 ⟨hu, k, k1⟩, hz⟩)
        have k2 := card_sdiff_add_card_inter (nb G u R) Z
        have k3 : nb G u R \ Z = nb G u (R \ Z) := by
          ext w
          simp only [mem_sdiff, mem_nb]
          tauto
        rw [k3] at k2
        omega
    · have := card_sdiff_of_subset (show nb G z (cl G X R Z) ⊆ nb G z X from
        filter_subset_filter _ (filter_subset _ _))
      omega
  · refine le_add_of_nonneg_of_le (mul_nonneg (by positivity)
      (sum_nonneg fun u _ => add_nonneg (h0 u) (p _))) (q _ ?_)
    have := card_sdiff_add_card_inter (pr G R z) Z
    omega

noncomputable def zz [Fintype V] (G : SimpleGraph V) (a : W → V) (L : Finset W) : Finset V :=
  L.biUnion fun i => insert (a i) (nb G (a i) univ)

theorem ball_sum {R : Finset V} (u : V) :
    ∑ x ∈ R, (if u = x ∨ G.Adj x u then 1 else 0 : ℝ) ≤ #(nb G u R) + 1 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have : #{x ∈ R | u = x ∨ G.Adj x u} ≤ #(insert u (nb G u R)) := card_le_card fun x hx => by
    obtain ⟨hx, rfl | k⟩ := mem_filter.1 hx
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_nb.2 ⟨hx, k.symm⟩)
  exact_mod_cast this.trans (card_insert_le _ _)

theorem step_le [Fintype V] {M j : ℕ} {U : ℕ → Finset V} {v : ℕ → V} (h : Del G M U v)
    (hj : j < M) (D0 : 0 < #(nb G (v j) (U j))) :
    ∑ x ∈ U M, (∑ z ∈ nb G (v j) (U j), lam G (U j) (U M) (pr G (U M) z) z
      fun u => if u = x ∨ G.Adj x u then 1 else 0) / (#(nb G (v j) (U j)) : ℝ) ≤
      16 * #(nb G (v j) (U j)) := by
  have hR : U M ⊆ U j := h.anti hj.le
  have hd : ∀ u ∈ U j, #(nb G u (U M)) ≤ #(nb G (v j) (U j)) := fun u hu =>
    (nb_mono hR).trans (h.max j hj u hu)
  have hz : ∀ z ∈ nb G (v j) (U j), z ∈ U j := fun z hz => (mem_nb.1 hz).1
  generalize nb G (v j) (U j) = T at *
  have D1 : (1 : ℝ) ≤ #T := by exact_mod_cast D0
  rw [← sum_div, sum_comm, div_le_iff₀ (by linarith)]
  refine (sum_le_card_nsmul _ _ (8 * (2 * #T : ℝ)) fun z k => ?_).trans_eq
    (by rw [nsmul_eq_mul]; ring)
  rw [← map_sum]
  have b : ∀ u, #(nb G u (U M)) ≤ #T →
      (∑ x ∈ U M, fun u => (if u = x ∨ G.Adj x u then 1 else 0 : ℝ)) u ≤ 2 * #T := fun u hu => by
    rw [Finset.sum_apply]
    have : (#(nb G u (U M)) : ℝ) ≤ #T := by exact_mod_cast hu
    linarith [ball_sum (G := G) (R := U M) u]
  exact lam_le (by positivity) (fun u hu => b u (hd u (mem_nb.1 hu).1)) (fun u hu => b u (hd u (hR hu)))
    fun u hu => b u ((mem_filter.1 hu).2.1.trans (hd z (hz z k)))

theorem step_ge [Fintype V] {X R T : Finset V} (a : W → V) (L : Finset W) :
    (#{z ∈ T | ¬ Cln G X R (zz G a L) z} / #T : ℝ) ≤ ∑ i ∈ L, (∑ z ∈ T, lam G X R (pr G R z) z
      fun u => if u = a i ∨ G.Adj (a i) u then 1 else 0) / (#T : ℝ) := by
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have n0 : ∀ i u, (0 : ℝ) ≤ if u = a i ∨ G.Adj (a i) u then 1 else 0 := fun i u => by
    split_ifs <;> norm_num
  have n1 : ∀ u, (0 : ℝ) ≤ (∑ i ∈ L, fun u => if u = a i ∨ G.Adj (a i) u then 1 else 0) u :=
    fun u => by
      rw [Finset.sum_apply]
      exact sum_nonneg fun i _ => n0 i u
  rw [sum_comm, ← sum_boole]
  refine sum_le_sum fun z _ => ?_
  rw [← map_sum]
  split_ifs with k
  · exact lam_nonneg n1
  · refine drt n1 (fun u hu => ?_) k
    obtain ⟨i, hi, hu⟩ := mem_biUnion.1 hu
    rw [Finset.sum_apply]
    refine le_trans ?_ (single_le_sum (fun i _ => n0 i u) hi)
    rw [ite_eq_left ((mem_insert.1 hu).imp_right fun k => (mem_nb.1 k).2)]

theorem seats [Fintype V] {M : ℕ} {U : ℕ → Finset V} {v : ℕ → V} (h : Del G M U v) (hM : 0 < M)
    (hR : M ≤ #(U M)) (D0 : ∀ j < M, 0 < #(nb G (v j) (U j))) {L : ℕ → Finset W}
    (hL : ∀ i j, i ≤ j → j < M → L i ⊆ L j)
    (hc : ∀ j < M, 1024 * (#(L j) * #(nb G (v j) (U j))) ≤ M) :
    ∃ a : W → V, PEmb F G (L (M - 1)) a ∧ (∀ i ∈ L (M - 1), a i ∈ U M) ∧
      ∑ j ∈ range M, (#{z ∈ nb G (v j) (U j) | ¬ Cln G (U j) (U M) (zz G a (L j)) z} /
        #(nb G (v j) (U j)) : ℝ) ≤ M / 32 := by
  have : Nonempty V := ⟨v 0⟩
  obtain ⟨c, hc'⟩ : ∃ c : ℕ → V → ℝ, ∀ j x, c j x = (∑ z ∈ nb G (v j) (U j),
      lam G (U j) (U M) (pr G (U M) z) z fun u => if u = x ∨ G.Adj x u then 1 else 0) /
        (#(nb G (v j) (U j)) : ℝ) := ⟨_, fun _ _ => rfl⟩
  have c0 : ∀ j x, 0 ≤ c j x := fun j x => by
    rw [hc']
    exact div_nonneg (sum_nonneg fun z _ => lam_nonneg fun u => by split_ifs <;> norm_num)
      (by positivity)
  have hl : ∀ x ∈ U M, #(nb G x (U M)) ≤ #(nb G (v (M - 1)) (U (M - 1))) := fun x hx =>
    (nb_mono (h.anti (by omega))).trans (h.max _ (by omega) x (h.anti (by omega) hx))
  obtain ⟨a, a1, a2, a3⟩ := cheap (F := F) hl (fun i x => ∑ j ∈ range M with i ∈ L j, c j x)
    (fun i x => sum_nonneg fun j _ => c0 j x) (L (M - 1)) (by
      have h1 := hc (M - 1) (by omega)
      have h2 := D0 (M - 1) (by omega)
      nlinarith)
  refine ⟨a, a1, a2, ?_⟩
  have sw : ∀ f : W → ℕ → ℝ, ∑ j ∈ range M, ∑ i ∈ L j, f i j =
      ∑ i ∈ L (M - 1), ∑ j ∈ range M with i ∈ L j, f i j := fun f => sum_comm' fun j i => by
    rw [mem_filter, mem_range]
    exact ⟨fun ⟨k1, k2⟩ => ⟨⟨k1, k2⟩, hL j _ (by omega) (by omega) k2⟩, fun k => k.1⟩
  have s1 : ∑ j ∈ range M, (#{z ∈ nb G (v j) (U j) | ¬ Cln G (U j) (U M) (zz G a (L j)) z} /
        #(nb G (v j) (U j)) : ℝ) ≤ ∑ j ∈ range M, ∑ i ∈ L j, c j (a i) :=
    sum_le_sum fun j _ => by
      simp only [hc']
      exact step_ge a (L j)
  have s2 : (∑ j ∈ range M, ∑ i ∈ L j, c j (a i)) * #(U M) ≤ M * (M / 32) := calc
    _ ≤ ∑ i ∈ L (M - 1), 2 * ∑ x ∈ U M, ∑ j ∈ range M with i ∈ L j, c j x := by
        rw [sw fun i j => c j (a i), sum_mul]
        exact sum_le_sum a3
    _ = 2 * ∑ j ∈ range M, #(L j) * ∑ x ∈ U M, c j x := by
        rw [← mul_sum]
        congr 1
        rw [sum_congr rfl fun i _ => sum_comm, ← sw fun i j => ∑ x ∈ U M, c j x]
        exact sum_congr rfl fun j _ => by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * ∑ j ∈ range M, (M / 64 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (by norm_num)
        have hj := mem_range.1 hj
        have h1 : ∑ x ∈ U M, c j x ≤ 16 * #(nb G (v j) (U j)) := by
          simp only [hc']
          exact step_le h hj (D0 j hj)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ #(L j))
        have h3 : (1024 * (#(L j) * #(nb G (v j) (U j))) : ℝ) ≤ M := by exact_mod_cast hc j hj
        linarith
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring
  have h1 : (M : ℝ) ≤ #(U M) := by exact_mod_cast hR
  have h2 : (0 : ℝ) < M := by exact_mod_cast hM
  have h3 : 0 ≤ ∑ j ∈ range M, ∑ i ∈ L j, c j (a i) := sum_nonneg fun j _ => sum_nonneg fun i _ => c0 _ _
  refine s1.trans (le_of_mul_le_mul_left ?_ h2)
  nlinarith

theorem rank [Fintype W] (g : W → ℕ) :
    ∃ r : W ≃ Fin (Fintype.card W), ∀ a b, r a ≤ r b → g b ≤ g a := by
  have hs := Tuple.monotone_sort fun i => OrderDual.toDual (g ((Fintype.equivFin W).symm i))
  refine ⟨(Fintype.equivFin W).trans (Tuple.sort fun i =>
    OrderDual.toDual (g ((Fintype.equivFin W).symm i))).symm, fun a b h => ?_⟩
  simpa using hs h

theorem rlt [Fintype W] {n : ℕ} (r : W ≃ Fin n) (c : Fin n) : #{b | r b < c} = c := by
  rw [← Fin.card_Iio c, ← card_map r.symm.toEmbedding]
  congr 1
  ext b
  simp

theorem rle [Fintype W] {n : ℕ} (r : W ≃ Fin n) (c : Fin n) : #{b | r b ≤ c} = c + 1 := by
  rw [← Fin.card_Iic c, ← card_map r.symm.toEmbedding]
  congr 1
  ext b
  simp

def Dgn (F : SimpleGraph W) (B : Finset W) (x : ℕ) : Prop :=
  ∀ C ⊆ B, C.Nonempty → ∃ b ∈ C, #(nb F b C) ≤ x

structure Lis (F : SimpleGraph W) (T Q : Finset W) (d : ℕ) (L : ℕ → Finset W) (x : ℕ → ℕ) :
    Prop where
  mono : Monotone L
  sub : ∀ K, L K ⊆ T
  card : ∀ K, #(L K) ≤ K
  dg : ∀ K, Dgn F (T \ L K) (x K)
  small : ∀ K, K < 2 * d → x K ≤ 3 * d
  prod : ∀ K, (K + 1) * x K ≤ 8 * d ^ 2
  big : ∀ K, 2 * d ≤ K → 0 < x K → K ≤ 2 * #{q ∈ Q | x K ≤ #(nb F q Q)}
  sumQ : ∑ q ∈ Q, #(nb F q Q) ≤ 2 * d ^ 2

theorem dgn_all {S Q : Finset W} {d : ℕ} (hS : #S ≤ d) (hs : ∑ q ∈ Q, #(nb F q Q) ≤ 2 * d ^ 2) :
    Dgn F (S ∪ Q) (3 * d) := fun C hC hne => by
  have h1 : #C ≤ #S + #(C ∩ Q) := by
    refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
    obtain k | k := mem_union.1 (hC ha)
    · exact mem_union_left _ k
    · exact mem_union_right _ (mem_inter.2 ⟨ha, k⟩)
  by_cases c : #(C ∩ Q) ≤ 2 * d
  · obtain ⟨b, hb⟩ := hne
    refine ⟨b, hb, (card_le_card (filter_subset _ _)).trans (by omega)⟩
  have h2 : ∃ b ∈ C ∩ Q, #(nb F b Q) ≤ d := by
    by_contra! k
    have h3 := card_nsmul_le_sum (C ∩ Q) (fun q => #(nb F q Q)) (d + 1) k
    have h4 : ∑ q ∈ C ∩ Q, #(nb F q Q) ≤ _ := (sum_le_sum_of_subset inter_subset_right).trans hs
    rw [smul_eq_mul] at h3
    push Not at c
    nlinarith
  obtain ⟨b, hb, h2⟩ := h2
  refine ⟨b, (mem_inter.1 hb).1, ?_⟩
  have h3 : nb F b C ⊆ S ∪ nb F b Q := fun a ha => by
    obtain ⟨ha, k⟩ := mem_nb.1 ha
    exact (mem_union.1 (hC ha)).elim (mem_union_left _) fun i => mem_union_right _ (mem_nb.2 ⟨i, k⟩)
  have := (card_le_card h3).trans (card_union_le _ _)
  omega

theorem exists_lis [Fintype W] {S Q : Finset W} {d : ℕ} (hd : 0 < d) (hS : #S ≤ d)
    (hs : ∑ q ∈ Q, #(nb F q Q) ≤ 2 * d ^ 2) : ∃ L x, Lis F (S ∪ Q) Q d L x := by
  have he : ∀ a ∈ Q, #(nb F a Q) ≤ 2 * d ^ 2 := fun a ha =>
    (single_le_sum (f := fun q => #(nb F q Q)) (fun _ _ => Nat.zero_le _) ha).trans hs
  obtain ⟨e, hee⟩ : ∃ e : W → ℕ, ∀ a, e a = #(nb F a Q) := ⟨_, fun _ => rfl⟩
  simp only [← hee] at he hs
  obtain ⟨g, hg⟩ : ∃ g : W → ℕ, ∀ a, g a = if a ∈ S then 2 * d ^ 2 + 2 else
    if a ∈ Q then 1 + e a else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨r, hr⟩ := rank g
  obtain ⟨L, hL⟩ : ∃ L : ℕ → Finset W, ∀ K, L K = {a ∈ S ∪ Q | (r a).val < K} := ⟨_, fun _ => rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℕ, ∀ K, x K = if K < 2 * d then 3 * d else ((S ∪ Q) \ L K).sup e :=
    ⟨_, fun _ => rfl⟩
  have inS : ∀ K, 2 * d ≤ K → ∀ a ∈ S, a ∈ L K := fun K hK a ha => by
    rw [hL, mem_filter]
    refine ⟨mem_union_left _ ha, ?_⟩
    have h1 : ({b | r b ≤ r a} : Finset W) ⊆ S := fun b hb => by
      by_contra k
      have h2 := hr b a (mem_filter.1 hb).2
      rw [hg, hg, ite_eq_left ha, ite_eq_right k] at h2
      split_ifs at h2 with k2
      · have := he b k2
        omega
      · omega
    have := card_le_card h1
    rw [rle] at this
    omega
  have big : ∀ K, 2 * d ≤ K → 0 < x K → K ≤ 2 * #{q ∈ Q | x K ≤ e q} := fun K hK h0 => by
    have hxK : x K = ((S ∪ Q) \ L K).sup e := by rw [hx, ite_eq_right (by omega)]
    obtain k | k := ((S ∪ Q) \ L K).eq_empty_or_nonempty
    · rw [hxK, k] at h0
      simp at h0
    obtain ⟨a, ha, h1⟩ := exists_mem_eq_sup _ k e
    rw [← hxK] at h1
    obtain ⟨ha, hn⟩ := mem_sdiff.1 ha
    have aS : a ∉ S := fun k => hn (inS K hK a k)
    have aQ : a ∈ Q := (mem_union.1 ha).resolve_left aS
    have hK' : K ≤ (r a).val := by
      by_contra! k
      exact hn (by rw [hL, mem_filter]; exact ⟨ha, k⟩)
    have h2 : ({b | r b < r a} : Finset W) ⊆ S ∪ {q ∈ Q | x K ≤ e q} := fun b hb => by
      have h2 := hr b a (mem_filter.1 hb).2.le
      rw [hg, hg, ite_eq_right aS, ite_eq_left aQ] at h2
      split_ifs at h2 with k1 k2
      · exact mem_union_left _ k1
      · exact mem_union_right _ (mem_filter.2 ⟨k2, by omega⟩)
      · omega
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    rw [rlt] at h3
    omega
  refine ⟨L, x, ?_, ?_, ?_, ?_, ?_, ?_, by simpa only [← hee] using big, by simpa only [← hee] using hs⟩
  · intro K K' h a ha
    rw [hL, mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.trans_le h⟩
  · intro K
    rw [hL]
    exact filter_subset _ _
  · intro K
    conv_rhs => rw [← card_range K]
    refine card_le_card_of_injOn (fun a => (r a).val) (fun a ha => ?_) fun a _ b _ k =>
      r.injective (Fin.val_injective k)
    rw [mem_coe, hL, mem_filter] at ha
    exact mem_coe.2 (mem_range.2 ha.2)
  · intro K C hC hne
    by_cases hK : K < 2 * d
    · rw [hx, ite_eq_left hK]
      exact dgn_all hS (by simpa only [← hee] using hs) C (hC.trans sdiff_subset) hne
    · obtain ⟨b, hb⟩ := hne
      have cQ : C ⊆ Q := fun a ha => by
        obtain ⟨h1, h2⟩ := mem_sdiff.1 (hC ha)
        exact (mem_union.1 h1).resolve_left fun k => h2 (inS K (by omega) a k)
      refine ⟨b, hb, (nb_mono cQ).trans ?_⟩
      rw [hx, ite_eq_right hK, ← hee]
      exact le_sup (hC hb)
  · intro K hK
    rw [hx, ite_eq_left hK]
  · intro K
    by_cases hK : K < 2 * d
    · rw [hx, ite_eq_left hK]
      nlinarith
    · obtain h0 | h0 := Nat.eq_zero_or_pos (x K)
      · rw [h0]; simp
      have h1 := big K (by omega) h0
      have h2 := card_nsmul_le_sum {q ∈ Q | x K ≤ e q} e (x K) fun q hq => (mem_filter.1 hq).2
      have h3 := (h2.trans (sum_le_sum_of_subset (filter_subset _ _))).trans hs
      rw [smul_eq_mul] at h3
      have h4 : K + 1 ≤ 4 * #{q ∈ Q | x K ≤ e q} := by omega
      have := Nat.mul_le_mul_right (x K) h4
      nlinarith

theorem sumb [Fintype W] {M : ℕ} (hM : 0 < M) {J : Finset ℕ} {t D : ℕ → ℕ} (g : W → ℕ)
    (D0 : ∀ j ∈ J, 0 < D j) (ht : Set.InjOn t J)
    (h : ∀ j ∈ J, t j / 64 < #{w | M < 8 * (g w * D j)}) :
    ∑ j ∈ J, (1 / D j : ℝ) ≤ 512 * (∑ w, g w) / M := by
  obtain ⟨r, hr⟩ := rank g
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ∀ j ∈ J, (1 / D j : ℝ) ≤ ∑ w with (r w).val = t j / 64, (8 * g w / M : ℝ) := fun j hj => by
    have h2 := h j hj
    have h3 : t j / 64 < Fintype.card W := h2.trans_le (card_le_univ _)
    obtain ⟨w, hw⟩ : ∃ w, w = r.symm ⟨t j / 64, h3⟩ := ⟨_, rfl⟩
    have rw' : r w = ⟨t j / 64, h3⟩ := by rw [hw, r.apply_symm_apply]
    have h4 : M < 8 * (g w * D j) := by
      by_contra! k
      have : ({w | M < 8 * (g w * D j)} : Finset W) ⊆ ({b | r b < r w} : Finset W) := fun b hb => by
        rw [mem_filter] at hb ⊢
        refine ⟨mem_univ _, ?_⟩
        by_contra! k2
        have := Nat.mul_le_mul_right (D j) (hr w b k2)
        omega
      have := card_le_card this
      rw [rlt, rw'] at this
      exact absurd h2 (not_lt.2 this)
    refine le_trans ?_ (single_le_sum (f := fun w => (8 * g w / M : ℝ)) (fun w _ => by positivity)
      (mem_filter.2 ⟨mem_univ w, by rw [rw']⟩))
    rw [div_le_div_iff₀ (by exact_mod_cast D0 j hj) hM', one_mul]
    exact_mod_cast h4.le.trans_eq (by ring)
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm' (t' := univ) (s' := fun w => {j ∈ J | (r w).val = t j / 64}) (fun j w => by
    simp only [mem_filter, mem_univ, true_and, and_true])]
  have h2 : ∀ w, #{j ∈ J | (r w).val = t j / 64} ≤ 64 := fun w => by
    refine (card_le_card_of_injOn (t := Ico (64 * (r w).val) (64 * (r w).val + 64)) t (fun j hj => ?_)
      (ht.mono (coe_subset.2 (filter_subset _ _)))).trans_eq (by simp)
    have := (mem_filter.1 (mem_coe.1 hj)).2
    rw [mem_coe, mem_Ico]
    omega
  rw [Nat.cast_sum, mul_sum, sum_div]
  refine sum_le_sum fun w _ => ?_
  rw [sum_const, nsmul_eq_mul, mul_div_assoc, mul_div_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : (#{j ∈ J | (r w).val = t j / 64} : ℝ) ≤ 64 := by exact_mod_cast h2 w
  linarith

theorem sumx {M d : ℕ} (hM : 0 < M) (hd : 0 < d) {T Q : Finset W} {L : ℕ → Finset W} {x : ℕ → ℕ}
    (hL : Lis F T Q d L x) {J : Finset ℕ} {t D : ℕ → ℕ} (D0 : ∀ j ∈ J, 0 < D j)
    (ht : Set.InjOn t J) (h : ∀ j ∈ J, t j < 64 * x (M / (1024 * D j))) :
    ∑ j ∈ J, (1 / D j : ℝ) ≤ 1000000 * d ^ 2 / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h0 : ∀ j ∈ J, M < 1024 * D j * (M / (1024 * D j) + 1) := fun j hj =>
    Nat.lt_mul_div_succ _ (by have := D0 j hj; omega)
  rw [← sum_filter_add_sum_filter_not J fun j => M / (1024 * D j) < 2 * d]
  have a1 : ∑ j ∈ J with M / (1024 * D j) < 2 * d, (1 / D j : ℝ) ≤ 192 * d * (2048 * d / M) := by
    refine (sum_le_card_nsmul _ _ (2048 * d / M : ℝ) fun j hj => ?_).trans ?_
    · obtain ⟨hj, k⟩ := mem_filter.1 hj
      rw [div_le_div_iff₀ (by exact_mod_cast D0 j hj) hM', one_mul]
      have := Nat.mul_le_mul_left (1024 * D j) k
      have := h0 j hj
      have : M ≤ 2048 * d * D j := by nlinarith
      exact_mod_cast this
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : #{j ∈ J | M / (1024 * D j) < 2 * d} ≤ 192 * d := by
        conv_rhs => rw [← card_range (192 * d)]
        refine card_le_card_of_injOn t (fun j hj => ?_) (ht.mono (coe_subset.2 (filter_subset _ _)))
        obtain ⟨hj, k⟩ := mem_filter.1 (mem_coe.1 hj)
        have := h j hj
        have := hL.small (M / (1024 * D j)) k
        rw [mem_coe, mem_range]
        omega
      exact_mod_cast this
  have a2 : ∑ j ∈ J with ¬ M / (1024 * D j) < 2 * d, (1 / D j : ℝ) ≤ 4096 / M * (64 * (2 * d ^ 2)) := by
    have h1 : ∀ j ∈ J, ¬ M / (1024 * D j) < 2 * d → (1 / D j : ℝ) ≤
        ∑ q ∈ Q with t j < 64 * #(nb F q Q), (4096 / M : ℝ) := fun j hj k => by
      have h2 := h j hj
      have h3 := h0 j hj
      have h4 := hL.big (M / (1024 * D j)) (by omega) (by omega)
      generalize M / (1024 * D j) = K at *
      have h5 : #{q ∈ Q | x K ≤ #(nb F q Q)} ≤ #{q ∈ Q | t j < 64 * #(nb F q Q)} :=
        card_le_card fun q hq => by
          rw [mem_filter] at hq ⊢
          exact ⟨hq.1, by omega⟩
      rw [sum_const, nsmul_eq_mul, mul_div_assoc', div_le_div_iff₀ (by exact_mod_cast D0 j hj) hM',
        one_mul]
      have h6 : K + 1 ≤ 4 * #{q ∈ Q | t j < 64 * #(nb F q Q)} := by omega
      have := Nat.mul_le_mul_left (1024 * D j) h6
      have : M ≤ #{q ∈ Q | t j < 64 * #(nb F q Q)} * 4096 * D j := by nlinarith
      exact_mod_cast this
    refine (sum_le_sum fun j hj => h1 j (mem_filter.1 hj).1 (mem_filter.1 hj).2).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ J) fun j _ _ => by positivity).trans ?_
    rw [sum_comm' (t' := Q) (s' := fun q => {j ∈ J | t j < 64 * #(nb F q Q)}) (fun j q => by
      simp only [mem_filter]
      tauto)]
    simp only [sum_const, nsmul_eq_mul]
    rw [← sum_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 : ∑ q ∈ Q, #{j ∈ J | t j < 64 * #(nb F q Q)} ≤ 64 * (2 * d ^ 2) := by
      refine le_trans (sum_le_sum fun q _ => ?_) ((mul_sum _ _ 64).ge.trans
        (Nat.mul_le_mul_left 64 hL.sumQ))
      conv_rhs => rw [← card_range (64 * _)]
      refine card_le_card_of_injOn t (fun j hj => ?_) (ht.mono (coe_subset.2 (filter_subset _ _)))
      exact mem_coe.2 (mem_range.2 (mem_filter.1 (mem_coe.1 hj)).2)
    exact_mod_cast h2
  refine (add_le_add a1 a2).trans ?_
  rw [show (192 * d * (2048 * d / M) + 4096 / M * (64 * (2 * d ^ 2)) : ℝ) = 917504 * d ^ 2 / M by
    ring]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (d : ℝ)]) hM'.le

structure Cla [Fintype V] (M : ℕ) (m : ℝ) (D x : ℕ → ℕ) (p t : ℕ → V → ℕ) (A : ℕ → V → Prop) :
    Prop where
  D0 : ∀ j < M, 0 < D j
  hx : ∀ j < M, (x j : ℝ) ≤ m * D j
  hp : ∀ i j z, i ≤ j → j < M → p j z ≤ p i z
  cnt : ∀ z, ∀ J : Finset ℕ, J.Nonempty → (∀ j ∈ J, j < M ∧ A j z) → ∃ i ∈ J, #J ≤ t i z
  s1 : ∀ j < M, (∑ z, p j z : ℝ) ≤ 18 * M ^ 2
  s2 : ∀ j < M, (∑ z, p j z : ℝ) ≤ 36 * M * (D j * (1 + x j))
  hV : (Fintype.card V : ℝ) ≤ 3 * M

theorem cube {N θ Y : ℝ} (hN : 0 ≤ N) (h : 0 < θ) (hY : N ^ 3 ≤ Y) : N ≤ θ + Y / θ ^ 2 := by
  have h0 : 0 ≤ Y := (pow_nonneg hN 3).trans hY
  obtain k | k := le_total N θ
  · exact le_add_of_le_of_nonneg k (by positivity)
  · refine le_add_of_nonneg_of_le h.le ((le_div_iff₀ (by positivity)).2 ?_)
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le k 2) hN
    nlinarith

theorem p64 (l : ℕ) : (64 : ℝ) ^ l = (8 ^ l) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

theorem Dsq {D l : ℕ} (hl : Nat.log 8 D = l) : (D : ℝ) ^ 2 ≤ 64 * 64 ^ l := by
  have h1 : D < 8 ^ (l + 1) := hl ▸ Nat.lt_pow_succ_log_self (by norm_num) D
  have h2 : (D : ℝ) ≤ 8 * 8 ^ l := by
    rw [mul_comm, ← pow_succ]
    exact_mod_cast h1.le
  refine (pow_le_pow_left₀ (by positivity) h2 2).trans_eq ?_
  rw [p64]
  ring

theorem inner [Fintype V] {M : ℕ} {m : ℝ} {D x : ℕ → ℕ} {p t : ℕ → V → ℕ} {A : ℕ → V → Prop}
    (h : Cla M m D x p t A) {l q : ℕ} {z : V} {J : Finset ℕ}
    (hJ : ∀ j ∈ J, (j < M ∧ A j z) ∧ Nat.log 8 (D j) = l ∧ t j z ^ 3 < 4096 * x j ^ 2 * p j z ∧
      p j z ≤ q) {θ : ℝ} (hθ : 0 < θ) :
    ∑ j ∈ J, (1 / D j : ℝ) ≤ (θ + 262144 * m ^ 2 * 64 ^ l * q / θ ^ 2) / 8 ^ l := by
  obtain rfl | hne := J.eq_empty_or_nonempty
  · rw [sum_empty]
    positivity
  obtain ⟨i, hi, h1⟩ := h.cnt z J hne fun j hj => (hJ j hj).1
  obtain ⟨⟨i1, -⟩, i2, i3, i4⟩ := hJ i hi
  have h2 : (#J : ℝ) ^ 3 ≤ 262144 * m ^ 2 * 64 ^ l * q := calc
    (#J : ℝ) ^ 3 ≤ 4096 * (x i : ℝ) ^ 2 * p i z := by
      exact_mod_cast (Nat.pow_le_pow_left h1 3).trans i3.le
    _ ≤ 4096 * (m * D i) ^ 2 * q := by
      have := pow_le_pow_left₀ (by positivity) (h.hx i i1) 2
      have h4 : (p i z : ℝ) ≤ q := by exact_mod_cast i4
      gcongr
    _ = 4096 * m ^ 2 * q * (D i : ℝ) ^ 2 := by ring
    _ ≤ 4096 * m ^ 2 * q * (64 * 64 ^ l) := mul_le_mul_of_nonneg_left (Dsq i2) (by positivity)
    _ = _ := by ring
  refine (sum_le_card_nsmul _ _ (1 / 8 ^ l : ℝ) fun j hj => ?_).trans ?_
  · obtain ⟨⟨j1, -⟩, j2, -⟩ := hJ j hj
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast j2 ▸ Nat.pow_log_le_self 8 (h.D0 j j1).ne'
  · rw [nsmul_eq_mul, mul_one_div]
    exact div_le_div_of_nonneg_right (cube (by positivity) hθ h2) (by positivity)

theorem clas [Fintype V] {M : ℕ} {m : ℝ} {D x : ℕ → ℕ} {p t : ℕ → V → ℕ} {A : ℕ → V → Prop}
    (h : Cla M m D x p t A) (hm : 0 < m) (l : ℕ) :
    ∃ P : ℝ, P ≤ 18 * M ^ 2 ∧ P ≤ 4608 * M * m * 64 ^ l ∧ ∀ θ : ℝ, 0 < θ →
      ∑ z, ∑ j ∈ {j ∈ range M | A j z ∧ t j z ^ 3 < 4096 * x j ^ 2 * p j z} with
        Nat.log 8 (D j) = l, (1 / D j : ℝ) ≤
          (3 * M * θ + 262144 * m ^ 2 * 64 ^ l * P / θ ^ 2) / 8 ^ l := by
  have key : ∀ q : V → ℕ, (∀ j z, j < M → Nat.log 8 (D j) = l → 0 < x j → p j z ≤ q z) →
      ∀ θ : ℝ, 0 < θ →
      ∑ z, ∑ j ∈ {j ∈ range M | A j z ∧ t j z ^ 3 < 4096 * x j ^ 2 * p j z} with
        Nat.log 8 (D j) = l, (1 / D j : ℝ) ≤
          (3 * M * θ + 262144 * m ^ 2 * 64 ^ l * (∑ z, q z : ℝ) / θ ^ 2) / 8 ^ l := by
    intro q hq θ hθ
    refine (sum_le_sum fun z _ => inner h (z := z) (q := q z) (l := l) (fun j hj => ?_) hθ).trans ?_
    · rw [mem_filter, mem_filter, mem_range] at hj
      obtain ⟨⟨j1, j2, j3⟩, j4⟩ := hj
      refine ⟨⟨j1, j2⟩, j4, j3, hq j z j1 j4 (Nat.pos_of_ne_zero fun k => ?_)⟩
      rw [k] at j3
      simp at j3
    · rw [← sum_div, sum_add_distrib, sum_const, ← sum_div, ← mul_sum, nsmul_eq_mul, card_univ]
      have := mul_le_mul_of_nonneg_right h.hV hθ.le
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  by_cases c : ∃ j, j < M ∧ Nat.log 8 (D j) = l ∧ 0 < x j
  · obtain ⟨c1, c2, c3⟩ := Nat.find_spec c
    refine ⟨∑ z, p (Nat.find c) z, h.s1 _ c1, (h.s2 _ c1).trans ?_, key (p (Nat.find c)) ?_⟩
    · have h1 := h.hx _ c1
      have h2 := Dsq c2
      have h3 : (1 : ℝ) ≤ x (Nat.find c) := by exact_mod_cast c3
      generalize (x (Nat.find c) : ℝ) = X at *
      have h0 : (0 : ℝ) ≤ D (Nat.find c) := by positivity
      generalize (D (Nat.find c) : ℝ) = E at *
      have h4 : E * (1 + X) ≤ 2 * m * (64 * 64 ^ l) := by
        have h5 := mul_le_mul_of_nonneg_left h2 hm.le
        have h6 := mul_le_mul_of_nonneg_left (show 1 + X ≤ 2 * (m * E) by linarith) h0
        nlinarith
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 36 * M)
      linarith
    · exact fun j z j1 j2 j3 => h.hp _ j z (Nat.find_min' c ⟨j1, j2, j3⟩) j1
  · refine ⟨0, by positivity, by positivity, fun θ hθ => (key (fun _ => 0) (fun j z j1 j2 j3 =>
      absurd ⟨j, j1, j2, j3⟩ c) θ hθ).trans_eq (by simp)⟩

theorem alg1 {M m a P : ℝ} (hM : 0 ≤ M) (hm : 0 < m) (ha : 0 < a) (hP : P ≤ 4608 * M * m * a ^ 6) :
    (3 * M * (1024 * m * a ^ 4) + 262144 * m ^ 2 * a ^ 6 * P / (1024 * m * a ^ 4) ^ 2) / a ^ 3 ≤
      5000 * (M * m) * a := by
  have h1 : 262144 * m ^ 2 * a ^ 6 * P / (1024 * m * a ^ 4) ^ 2 = P / (4 * a ^ 2) := by
    field_simp
    ring
  have h2 : P / (4 * a ^ 2) ≤ 1152 * (M * m) * a ^ 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h3 : 0 ≤ M * m * a ^ 4 := by positivity
  rw [h1, div_le_iff₀ (by positivity)]
  linarith

theorem alg2 {M m a b P : ℝ} (hM : 0 ≤ M) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hP : P ≤ 18 * M ^ 2) (h : M ≤ 64 * m * b ^ 6) :
    (3 * M * (1024 * m * b ^ 2 * a ^ 2) +
      262144 * m ^ 2 * a ^ 6 * P / (1024 * m * b ^ 2 * a ^ 2) ^ 2) / a ^ 3 ≤
      5000 * (M * m) * (b ^ 2 / a) := by
  have h1 : 262144 * m ^ 2 * a ^ 6 * P / (1024 * m * b ^ 2 * a ^ 2) ^ 2 =
      P * a ^ 2 / (4 * b ^ 4) := by
    field_simp
    ring
  have h0 := mul_le_mul_of_nonneg_left h hM
  have h2 : P * a ^ 2 / (4 * b ^ 4) ≤ 288 * (M * m) * b ^ 2 * a ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (show P ≤ 1152 * (M * m) * b ^ 6 by linarith) (sq_nonneg a)
    linarith
  have h3 : 0 ≤ M * m * b ^ 2 * a ^ 2 := by positivity
  rw [h1, div_le_iff₀ (by positivity), show 5000 * (M * m) * (b ^ 2 / a) * a ^ 3 =
    5000 * (M * m * b ^ 2 * a ^ 2) by field_simp]
  linarith

theorem wsum (k n : ℕ) :
    ∑ l ∈ range n, (if l < k then 2 ^ l else (2 ^ k) ^ 2 / 2 ^ l : ℝ) ≤ 3 * 2 ^ k := by
  have h : ∑ l ∈ range n, (if l < k then 2 ^ l else (2 ^ k) ^ 2 / 2 ^ l : ℝ) ≤
      if n ≤ k then 2 ^ n else 3 * 2 ^ k - 2 * ((2 ^ k) ^ 2 / 2 ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      refine (add_le_add_left ih _).trans ?_
      obtain c | c | c := lt_trichotomy n k
      · rw [ite_eq_left c.le, ite_eq_left c, ite_eq_left (show n + 1 ≤ k from c), pow_succ]
        linarith
      · subst c
        rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl _), ite_eq_right (by omega), pow_succ (2 : ℝ) n]
        have : (0 : ℝ) < 2 ^ n := by positivity
        generalize (2 : ℝ) ^ n = y at *
        rw [show y ^ 2 / y = y by field_simp, show y ^ 2 / (y * 2) = y / 2 by field_simp]
        linarith
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), pow_succ (2 : ℝ) n,
          ← div_div]
        linarith
  refine h.trans ?_
  split_ifs with c
  · have h1 : (2 : ℝ) ^ n ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) c
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    linarith
  · have : (0 : ℝ) ≤ (2 ^ k) ^ 2 / 2 ^ n := by positivity
    linarith

theorem clsum [Fintype V] {M : ℕ} {m : ℝ} {D x : ℕ → ℕ} {p t : ℕ → V → ℕ} {A : ℕ → V → Prop}
    (h : Cla M m D x p t A) (hm : 0 < m) (hM : m ≤ M) (hs : 10 ^ 36 * (m ^ 5 * M) ≤ 1) :
    ∑ z, ∑ j ∈ range M with A j z ∧ t j z ^ 3 < 4096 * x j ^ 2 * p j z, (1 / D j : ℝ) ≤ M / 64 := by
  have hM' : (0 : ℝ) < M := hm.trans_le hM
  obtain ⟨k, k1, k2⟩ := exists_nat_pow_near ((one_le_div hm).2 hM) (show (1 : ℝ) < 64 by norm_num)
  have e2 : ∀ l : ℕ, (64 : ℝ) ^ l = (2 ^ l) ^ 6 := fun l => by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e3 : ∀ l : ℕ, (8 : ℝ) ^ l = (2 ^ l) ^ 3 := fun l => by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [le_div_iff₀ hm] at k1
  rw [pow_succ, div_lt_iff₀ hm] at k2
  rw [e2] at k1 k2
  have hb : (0 : ℝ) < 2 ^ k := by positivity
  have w := wsum k
  generalize (2 : ℝ) ^ k = b at *
  have hmb : 10 ^ 6 * (m * b) ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg (by positivity) (show 6 ≠ 0 by norm_num)).1 ?_
    have h1 := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ 10 ^ 36 * m ^ 5)
    refine le_trans (le_of_eq_of_le ?_ h1) (le_of_eq_of_le ?_ hs) <;> ring
  have h1 : ∀ l : ℕ, ∑ z, ∑ j ∈ {j ∈ range M | A j z ∧ t j z ^ 3 < 4096 * x j ^ 2 * p j z} with
        Nat.log 8 (D j) = l, (1 / D j : ℝ) ≤
          5000 * (M * m) * if l < k then 2 ^ l else b ^ 2 / 2 ^ l := fun l => by
    obtain ⟨P, P1, P2, hP⟩ := clas h hm l
    rw [e2] at P2
    simp only [e2, e3] at hP
    have ha : (0 : ℝ) < 2 ^ l := by positivity
    generalize (2 : ℝ) ^ l = a at *
    split_ifs
    · exact (hP _ (by positivity)).trans (alg1 hM'.le hm ha P2)
    · exact (hP _ (by positivity)).trans (alg2 hM'.le hm ha hb P1 (by linarith))
  obtain ⟨n, hn⟩ : ∃ n, ∀ j ∈ range M, Nat.log 8 (D j) < n :=
    ⟨(range M).sup (fun j => Nat.log 8 (D j)) + 1, fun j hj =>
      Nat.lt_succ_of_le (le_sup (f := fun j => Nat.log 8 (D j)) hj)⟩
  calc
    _ = ∑ z, ∑ l ∈ range n, ∑ j ∈ {j ∈ range M | A j z ∧ t j z ^ 3 < 4096 * x j ^ 2 * p j z} with
        Nat.log 8 (D j) = l, (1 / D j : ℝ) := sum_congr rfl fun z _ =>
      (sum_fiberwise_of_maps_to (fun j hj => mem_range.2 (hn j (mem_filter.1 hj).1)) _).symm
    _ = _ := sum_comm
    _ ≤ ∑ l ∈ range n, 5000 * (M * m) * (if l < k then 2 ^ l else b ^ 2 / 2 ^ l : ℝ) :=
      sum_le_sum fun l _ => h1 l
    _ ≤ 5000 * (M * m) * (3 * b) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (w n) (by positivity)
    _ ≤ _ := by nlinarith

noncomputable def ch (G : SimpleGraph V) (X : Finset V) (z : V) : ℕ :=
  ∑ w ∈ nb G z X, #(nb G w (nb G z X)).offDiag

theorem ch_mono {X Y : Finset V} (h : X ⊆ Y) (z : V) : ch G X z ≤ ch G Y z := by
  have h1 : nb G z X ⊆ nb G z Y := filter_subset_filter _ h
  exact (sum_le_sum fun w _ => card_le_card (offDiag_mono (filter_subset_filter _ h1))).trans
    (sum_le_sum_of_subset h1)

def Two [Fintype V] (G : SimpleGraph V) (X : Finset V) (q : V × V) : Prop :=
  (q.1 ∈ X ∧ q.2 ∈ X ∧ q.1 ≠ q.2) ∧ #(nb G q.1 (nb G q.2 univ)) ≤ 2

theorem sum_ch [Fintype V] (hG : NoH G) (X : Finset V) :
    ∑ z, ch G X z ≤ 2 * #{q | Two G X q} := by
  obtain ⟨T, hT⟩ : ∃ T : Finset (V × V), T = ({q | Two G X q} : Finset (V × V)) := ⟨_, rfl⟩
  let r : V × V → V × V → Prop := fun a q => (G.Adj a.1 a.2 ∧ q.1 ≠ q.2) ∧
    (G.Adj a.1 q.1 ∧ G.Adj a.1 q.2) ∧ G.Adj a.2 q.1 ∧ G.Adj a.2 q.2
  have h0 : ∀ z, ch G X z ≤ ∑ w, #{q ∈ T | r (z, w) q} := fun z => by
    refine le_trans (sum_le_sum (g := fun w => #{q ∈ T | r (z, w) q}) fun w hw => ?_)
      (sum_le_sum_of_subset (subset_univ _))
    refine card_le_card fun q hq => ?_
    obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hq
    have h1 := mem_nb.1 h1
    have h2 := mem_nb.1 h2
    have h4 := mem_nb.1 h1.1
    have h5 := mem_nb.1 h2.1
    have hw := (mem_nb.1 hw).2
    refine mem_filter.2 ⟨?_, ⟨hw, h3⟩, ⟨h4.2, h5.2⟩, h1.2, h2.2⟩
    rw [hT, mem_filter]
    refine ⟨mem_univ _, ⟨h4.1, h5.1, h3⟩, (card_le_card (t := {z, w}) fun u hu => ?_).trans
      card_le_two⟩
    obtain ⟨u1, u2⟩ := mem_nb.1 hu
    by_contra k
    rw [mem_insert, mem_singleton, not_or] at k
    exact hG z w q.1 q.2 u h3 k.1 k.2 hw h4.2 h5.2 h1.2 h2.2 u2.symm (mem_nb.1 u1).2.symm
  have h9 : ∀ q : V × V, #{a | r a q} ≤ 2 := fun q => by
    obtain h | ⟨⟨x, w⟩, h⟩ := ({a | r a q} : Finset (V × V)).eq_empty_or_nonempty
    · rw [h]; simp
    · refine (card_le_card (t := {(x, w), (w, x)}) fun ⟨a, b⟩ hb => ?_).trans card_le_two
      obtain ⟨⟨i1, i2⟩, ⟨i3, i4⟩, i5, i6⟩ := (mem_filter.1 h).2
      obtain ⟨⟨h3, -⟩, ⟨i7, i8⟩, i9, i0⟩ := (mem_filter.1 hb).2
      have h1 : a = x ∨ a = w := or_iff_not_imp_left.2 fun k => by_contra fun l =>
        hG x w q.1 q.2 a i2 k l i1 i3 i4 i5 i6 i7 i8
      have h2 : b = x ∨ b = w := or_iff_not_imp_left.2 fun k => by_contra fun l =>
        hG x w q.1 q.2 b i2 k l i1 i3 i4 i5 i6 i9 i0
      replace h3 : a ≠ b := h3.ne
      clear h hb i1 i2 i3 i4 i5 i6 i7 i8 i9 i0
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at h3 ⊢ <;>
        simp at h3 ⊢
  rw [← hT]
  refine (sum_le_sum fun z _ => h0 z).trans ?_
  rw [← Fintype.sum_prod_type' (f := fun z w => #{q ∈ T | r (z, w) q})]
  refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := T) r).trans_le ?_
  exact (sum_le_card_nsmul _ _ 2 fun q _ => h9 q).trans_eq (by rw [smul_eq_mul, mul_comm])

theorem two_card [Fintype V] (X R : Finset V) :
    #{q | Two G X q} ≤ 2 * ∑ z ∈ X, #(pr G R z ∩ X) := by
  obtain ⟨T, hT⟩ : ∃ T : Finset (V × V), T = ({q | Two G X q} : Finset (V × V)) := ⟨_, rfl⟩
  have mT : ∀ q, q ∈ T ↔ Two G X q := fun q => by simp [hT]
  rw [← hT]
  obtain ⟨d, hd⟩ : ∃ d : V → ℕ, ∀ y, d y = #(nb G y R) := ⟨_, fun _ => rfl⟩
  have h1 : #{q ∈ T | ¬ d q.1 ≤ d q.2} ≤ #{q ∈ T | d q.1 ≤ d q.2} :=
    card_le_card_of_injOn Prod.swap (fun q hq => by
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hq)
      obtain ⟨⟨a, b, c⟩, k⟩ := (mT q).1 h1
      refine mem_coe.2 (mem_filter.2 ⟨(mT _).2 ⟨⟨b, a, c.symm⟩, ?_⟩, (not_le.1 h2).le⟩)
      refine le_of_eq_of_le (congrArg card ?_) k
      ext u
      simp only [mem_nb, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap]
      exact and_comm)
      Prod.swap_injective.injOn
  have h2 := card_filter_add_card_filter_not (s := T) (fun q => d q.1 ≤ d q.2)
  have h3 := card_eq_sum_card_fiberwise (s := {q ∈ T | d q.1 ≤ d q.2}) (t := X)
    (f := Prod.snd) fun q hq => ((mT q).1 (mem_filter.1 (mem_coe.1 hq)).1).1.2.1
  have h4 := sum_le_sum fun z (_ : z ∈ X) =>
    card_le_card_of_injOn (s := {q ∈ {q ∈ T | d q.1 ≤ d q.2} | q.2 = z})
      (t := pr G R z ∩ X) Prod.fst (fun q hq => by
        obtain ⟨h5, rfl⟩ := mem_filter.1 (mem_coe.1 hq)
        obtain ⟨h6, k⟩ := mem_filter.1 h5
        obtain ⟨⟨a, b, c⟩, k2⟩ := (mT q).1 h6
        rw [hd, hd] at k
        exact mem_coe.2 (mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, k, k2⟩, a⟩)) fun q hq q' hq' e =>
          Prod.ext e ((mem_filter.1 (mem_coe.1 hq)).2.trans (mem_filter.1 (mem_coe.1 hq')).2.symm)
  omega

theorem seat [Nonempty V] {x K : ℕ} {A : Finset V} (hA : ∀ a ∈ A, #(nb G a A) ≤ K) (n : ℕ) :
    ∀ B : Finset W, #B = n → Dgn F B x → #B + x * K ≤ #A →
      ∃ f, PEmb F G B f ∧ ∀ b ∈ B, f b ∈ A := by
  induction n with
  | zero =>
    intro B hB _ _
    rw [card_eq_zero.1 hB]
    exact ⟨fun _ => Classical.arbitrary V, by simp [PEmb], by simp⟩
  | succ n ih =>
    intro B hB hd hc
    obtain ⟨b, hb, h1⟩ := hd B subset_rfl (card_pos.1 (by omega))
    have hs : B.erase b ⊆ B := erase_subset _ _
    have hn : #(B.erase b) = n := by rw [card_erase_of_mem hb]; omega
    obtain ⟨f, f1, f2⟩ := ih (B.erase b) hn (fun C hC => hd C (hC.trans hs)) (by omega)
    have c1 : #((nb F b (B.erase b)).biUnion fun a => nb G (f a) A) ≤ x * K :=
      (card_biUnion_le_card_mul _ _ K fun a ha => hA _ (f2 a (mem_nb.1 ha).1)).trans
        (Nat.mul_le_mul_right _ ((nb_mono hs).trans h1))
    obtain ⟨y, hy, hn⟩ := exists_mem_notMem_of_card_lt_card
      (s := (B.erase b).image f ∪ (nb F b (B.erase b)).biUnion fun a => nb G (f a) A) (t := A)
      ((card_union_le _ _).trans_lt (by
        have := card_image_le (s := B.erase b) (f := f)
        omega))
    rw [mem_union, not_or, mem_image, mem_biUnion] at hn
    obtain ⟨e, e1, e2, e3⟩ := glue (g := fun _ => y) f1 (B := {b})
      ⟨by simp, by simp⟩ (by simp) (fun a ha c hc => by
        rw [mem_singleton] at hc
        subst hc
        exact ⟨fun h => hn.1 ⟨a, ha, h⟩,
          fun h k => hn.2 ⟨a, mem_nb.2 ⟨ha, h.symm⟩, mem_nb.2 ⟨hy, k⟩⟩⟩)
    refine ⟨e, e1.mono fun a ha => ?_, fun a ha => ?_⟩
    · by_cases k : a = b
      · exact mem_union_right _ (mem_singleton.2 k)
      · exact mem_union_left _ (mem_erase.2 ⟨k, ha⟩)
    · by_cases k : a = b
      · rw [e3 a (mem_singleton.2 k)]; exact hy
      · have := mem_erase.2 ⟨k, ha⟩
        rw [e2 a this]; exact f2 a this

theorem thin {A Y : Finset V} (h : ∀ y ∈ Y, #(nb G y A) ≤ 2) : ∃ B ⊆ A, #B = #A / 8 ∧
    ∃ Y' ⊆ Y, #Y ≤ 2 * #Y' ∧ ∀ x ∈ B, ∀ y ∈ Y', ¬ G.Adj x y := by
  have e1 : ∑ x ∈ A, #(nb G x Y) ≤ #Y * 2 := by
    rw [nb_comm]
    exact sum_le_card_nsmul _ _ 2 h
  obtain ⟨T, hT, t1, t2⟩ := top (fun x => #(nb G x Y)) (#A / 2) A
  obtain ⟨B, hB, cB⟩ := exists_subset_card_eq (s := A \ T) (n := #A / 8)
    (by rw [card_sdiff_of_subset hT]; omega)
  have e2 : 2 * ∑ x ∈ B, #(nb G x Y) ≤ #Y := by
    have := sum_le_card_nsmul B (fun x => #(nb G x Y) * (#A / 2 + 1)) _ fun x hx =>
      (t2 x (hB hx)).trans e1
    rw [← sum_mul, cB, smul_eq_mul] at this
    have h4 : 4 * (#A / 8) ≤ #A / 2 + 1 := by omega
    have := Nat.mul_le_mul_right #Y h4
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos (#A / 2))
    nlinarith
  refine ⟨B, hB.trans sdiff_subset, cB, {y ∈ Y | ∀ x ∈ B, ¬ G.Adj x y}, filter_subset _ _, ?_,
    fun x hx y hy => (mem_filter.1 hy).2 x hx⟩
  have e3 : #Y ≤ #{y ∈ Y | ∀ x ∈ B, ¬ G.Adj x y} + ∑ x ∈ B, #(nb G x Y) := by
    refine (card_le_card fun y hy => ?_).trans
      ((card_union_le {y ∈ Y | ∀ x ∈ B, ¬ G.Adj x y} (B.biUnion fun x => nb G x Y)).trans
        (Nat.add_le_add_left card_biUnion_le _))
    by_cases hx : ∀ x ∈ B, ¬ G.Adj x y
    · exact mem_union_left _ (mem_filter.2 ⟨hy, hx⟩)
    · push Not at hx
      obtain ⟨x, hx, k⟩ := hx
      exact mem_union_right _ (mem_biUnion.2 ⟨x, hx, mem_nb.2 ⟨hy, k⟩⟩)
  omega

theorem low {A : Finset V} {x p t : ℕ} (hA : t ≤ 2 * #A) (h1 : 64 * x ≤ t)
    (h2 : 4096 * x ^ 2 * p ≤ t ^ 3) (hp : ∑ w ∈ A, #(nb G w A).offDiag ≤ p) :
    ∃ K, 16 * (x * K) ≤ t ∧ 4 * #{u ∈ A | K < #(nb G u A)} ≤ #A := by
  obtain rfl | hx := Nat.eq_zero_or_pos x
  · refine ⟨#A, by simp, ?_⟩
    have : ({u ∈ A | #A < #(nb G u A)} : Finset V) = ∅ :=
      filter_eq_empty_iff.2 fun u _ => not_lt.2 (card_le_card (filter_subset _ _))
    rw [this]
    simp
  obtain ⟨K, hK⟩ : ∃ K, K = t / (16 * x) := ⟨_, rfl⟩
  have k1 : 16 * x * K ≤ t := hK ▸ Nat.mul_div_le _ _
  have k2 : t < 16 * x * (K + 1) := hK ▸ Nat.lt_mul_div_succ _ (by omega)
  have k3 : 4 ≤ K := hK ▸ (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  refine ⟨K, by linarith, ?_⟩
  have m1 := markov A (fun w => #(nb G w A).offDiag) (K * (K + 1)) p hp
  have m2 : #{u ∈ A | K < #(nb G u A)} ≤ #{u ∈ A | K * (K + 1) ≤ #(nb G u A).offDiag} :=
    card_le_card fun u hu => by
      simp only [mem_filter, offDiag_card] at hu ⊢
      exact ⟨hu.1, Nat.le_sub_of_add_le (by nlinarith)⟩
  have m3 : 8 * p ≤ K * (K + 1) * t := by
    have s1 : t ^ 2 ≤ (16 * x * (K + 1)) ^ 2 := Nat.pow_le_pow_left k2.le 2
    have s2 : t ^ 2 ≤ 320 * x ^ 2 * (K * (K + 1)) := by nlinarith
    have s3 := Nat.mul_le_mul_right t s2
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 512 * x ^ 2 by positivity)
    nlinarith
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < K * (K + 1) by positivity)
  have m4 := Nat.mul_le_mul_right (K * (K + 1)) m2
  have m5 := Nat.mul_le_mul_left (K * (K + 1)) hA
  nlinarith

structure Stp [Fintype W] (G : SimpleGraph V) (F : SimpleGraph W) (X R Z : Finset V)
    (D M E x : ℕ) (T L : Finset W) : Prop where
  RX : R ⊆ X
  deg : ∀ u ∈ X, #(nb G u X) ≤ D
  D0 : 0 < D
  room : M ≤ 2 * #(R \ Z)
  ind : ∀ a ∉ T, ∀ b ∉ T, ¬ F.Adj a b
  dg : Dgn F (T \ L) x
  LT : L ⊆ T
  hE : ∑ b, #(nb F b univ) ≤ E
  hM : 1000 * (E + Fintype.card W) ≤ M

theorem Dgn.mono {B C : Finset W} {x : ℕ} (h : Dgn F C x) (hs : B ⊆ C) : Dgn F B x :=
  fun A hA => h A (hA.trans hs)

theorem mode2 [Fintype V] [Fintype W] {X R Z : Finset V} {D M E x : ℕ} {T L : Finset W}
    (h : Stp G F X R Z D M E x T L) {z : V} (hz : z ∈ cl G X R Z)
    (hY : 3 * (D * (1 + x)) ≤ #(pr G R z ∩ cl G X R Z)) :
    ∃ f, PEmb F G Lᶜ f ∧ ∀ b ∈ Lᶜ, f b ∉ Z := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨zX, -, z2⟩ := mem_filter.1 hz
  have sR : R \ Z ⊆ R := sdiff_subset
  have dR : ∀ u ∈ X, #(nb G u (R \ Z)) ≤ D := fun u hu =>
    (nb_mono (sR.trans h.RX)).trans (h.deg u hu)
  obtain ⟨A, hA⟩ : ∃ A, A = nb G z (R \ Z) := ⟨_, rfl⟩
  rw [← hA] at z2
  have A1 : ∀ u ∈ A, u ∈ X ∧ u ∉ Z := fun u hu => by
    rw [hA, mem_nb, mem_sdiff] at hu
    exact ⟨h.RX hu.1.1, hu.1.2⟩
  have A2 : #A ≤ D := hA ▸ dR z zX
  obtain ⟨Y, hY'⟩ : ∃ Y, Y = (pr G R z ∩ cl G X R Z) \ A := ⟨_, rfl⟩
  have Y1 : ∀ y ∈ Y, (y ∈ X ∧ y ∉ Z) ∧ y ∉ A ∧ #(nb G y (R \ Z)) ≤ #(nb G z R) ∧
      #(nb G y A) ≤ 2 := fun y hy => by
    rw [hY', mem_sdiff, mem_inter] at hy
    obtain ⟨⟨y1, y2⟩, y3⟩ := hy
    obtain ⟨-, y4, y5⟩ := mem_filter.1 y1
    obtain ⟨y6, y7, -⟩ := mem_filter.1 y2
    refine ⟨⟨y6, y7⟩, y3, (nb_mono sR).trans y4, (nb_mono ?_).trans y5⟩
    rw [hA]
    exact filter_subset_filter _ (subset_univ _)
  have Y2 : 2 * (D * (1 + x)) ≤ #Y := by
    have := le_card_sdiff A (pr G R z ∩ cl G X R Z)
    rw [← hY'] at this
    have : D ≤ D * (1 + x) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨B, hB, cB, Y', hYs, cY, hn⟩ := thin fun y hy => (Y1 y hy).2.2.2
  have hs : ∀ T : Finset W, ∑ b ∈ T, #(nb F b univ) ≤ E := fun T =>
    (sum_le_sum_of_subset (subset_univ T)).trans h.hE
  obtain ⟨P₁, p1, p2, p3⟩ := top (fun b => #(nb F b univ)) #B Tᶜ
  obtain ⟨Q₁, q1, q2, q3⟩ := top (fun b => #(nb F b univ)) D (T \ L)
  obtain ⟨fp, p4, p5⟩ := inj p2
  obtain ⟨fq, q4, q5⟩ := seat (G := G) (K := D) (A := Y')
    (fun a ha => (nb_mono fun u hu => (Y1 u (hYs hu)).1.1).trans (h.deg a (Y1 a (hYs ha)).1.1))
    _ Q₁ rfl (h.dg.mono q1) (by nlinarith)
  have hP : ∀ a ∈ P₁, a ∉ T := fun a ha => mem_compl.1 (p1 ha)
  have hQ : ∀ a ∈ Q₁, a ∈ T ∧ a ∉ L := fun a ha => mem_sdiff.1 (q1 ha)
  obtain ⟨e, he, i1, i2⟩ := glue (A := P₁) (B := Q₁) (F := F) (G := G) (f := fp) (g := fq)
    ⟨p4, fun a ha b hb k => absurd k (h.ind a (hP a ha) b (hP b hb))⟩ q4
    (Finset.disjoint_left.2 fun a ha hb => hP a ha (hQ a hb).1)
    (fun a ha b hb => ⟨fun k => (Y1 _ (hYs (q5 b hb))).2.1 (k ▸ hB (p5 a ha)),
      fun _ => hn _ (p5 a ha) _ (q5 b hb)⟩)
  obtain ⟨u, hu, u1, u2⟩ := greedy (B := Tᶜ \ P₁) (R := R \ Z) (K := #(nb G z R)) he
    (Finset.disjoint_left.2 fun a ha hb => by
      rw [mem_sdiff, mem_compl] at hb
      exact (mem_union.1 ha).elim hb.2 fun k => hb.1 (hQ a k).1)
    (fun b hb a ha k => by
      have hb := mem_compl.1 (sdiff_subset hb)
      obtain ha | ha := mem_union.1 ha
      · exact absurd k (h.ind b hb a (hP a ha))
      · rw [i2 a ha]
        exact (Y1 _ (hYs (q5 a ha))).2.2.1)
    (fun b hb a ha k => absurd k (h.ind b (mem_compl.1 (sdiff_subset hb)) a
      (mem_compl.1 (sdiff_subset ha))))
    (fun b hb => by
      have := (p3 b hb).trans (hs _)
      have h3 : #(nb G z R) ≤ 16 * (#B + 1) := by omega
      have := Nat.mul_le_mul_left #(nb F b univ) h3
      have := h.room
      have := h.hM
      nlinarith)
  obtain ⟨w, hw, w1, w2⟩ := greedy (B := (T \ L) \ Q₁) (R := R \ Z) (K := D) hu
    (Finset.disjoint_left.2 fun a ha hb => by
      rw [mem_sdiff, mem_sdiff] at hb
      rw [mem_union, mem_union, mem_sdiff, mem_compl] at ha
      exact ha.elim (fun k => k.elim (fun k => hP a k hb.1.1) hb.2) fun k => k.1 hb.1.1)
    (fun b hb a ha k => by
      refine dR _ ?_
      obtain ha | ha := mem_union.1 ha
      · rw [u1 a ha]
        obtain ha | ha := mem_union.1 ha
        · rw [i1 a ha]; exact (A1 _ (hB (p5 a ha))).1
        · rw [i2 a ha]; exact (Y1 _ (hYs (q5 a ha))).1.1
      · exact h.RX (sR (u2 a ha)))
    (fun b hb a ha k x hx => dR x (h.RX (sR hx)))
    (fun b hb => by
      have := (q3 b hb).trans (hs _)
      have := h.room
      have := h.hM
      nlinarith)
  refine ⟨w, hw.mono fun a ha => ?_, fun a ha => ?_⟩
  · have ha := mem_compl.1 ha
    simp only [mem_union, mem_sdiff, mem_compl]
    tauto
  · have ha := mem_compl.1 ha
    by_cases c1 : a ∈ Q₁
    · rw [w1 a (mem_union_left _ (mem_union_right _ c1)), u1 a (mem_union_right _ c1), i2 a c1]
      exact (Y1 _ (hYs (q5 a c1))).1.2
    by_cases c2 : a ∈ T
    · exact (mem_sdiff.1 (w2 a (mem_sdiff.2 ⟨mem_sdiff.2 ⟨c2, ha⟩, c1⟩))).2
    by_cases c3 : a ∈ P₁
    · rw [w1 a (mem_union_left _ (mem_union_left _ c3)), u1 a (mem_union_left _ c3), i1 a c3]
      exact (A1 _ (hB (p5 a c3))).2
    · have c4 : a ∈ Tᶜ \ P₁ := mem_sdiff.2 ⟨mem_compl.2 c2, c3⟩
      rw [w1 a (mem_union_right _ c4)]
      exact (mem_sdiff.1 (u2 a c4)).2

theorem mode1 [Fintype V] [Fintype W] {X R Z : Finset V} {D M E x : ℕ} {T L : Finset W}
    (h : Stp G F X R Z D M E x T L) {z : V} (zX : z ∈ X) (hc : Cln G X R Z z)
    (hb : 4 * D ≤ #(pr G R z)) (t0 : 0 < #(nb G z X)) (h1 : 64 * x ≤ #(nb G z X))
    (h2 : 4096 * x ^ 2 * ch G (cl G X R Z) z ≤ #(nb G z X) ^ 3)
    (h3 : #{w | M < 8 * (#(nb F w univ) * D)} ≤ #(nb G z X) / 64) :
    ∃ f, PEmb F G Lᶜ f ∧ ∀ b ∈ Lᶜ, f b ∉ Z := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨c1, c2⟩ := hc
  have sR : R \ Z ⊆ R := sdiff_subset
  have dR : ∀ u ∈ X, #(nb G u (R \ Z)) ≤ D := fun u hu =>
    (nb_mono (sR.trans h.RX)).trans (h.deg u hu)
  obtain ⟨K, K1, K2⟩ := low c1 h1 h2 le_rfl
  have dz := h.deg z zX
  have A1 : ∀ u ∈ nb G z (cl G X R Z), (u ∈ X ∧ u ∉ Z) ∧ u ∈ nb G z X := fun u hu => by
    obtain ⟨u1, u2⟩ := mem_nb.1 hu
    obtain ⟨u3, u4, -⟩ := mem_filter.1 u1
    exact ⟨⟨u3, u4⟩, mem_nb.2 ⟨u3, u2⟩⟩
  clear h2
  generalize nb G z (cl G X R Z) = A at *
  obtain ⟨Y, hY'⟩ : ∃ Y, Y = (pr G R z \ Z) \ nb G z X := ⟨_, rfl⟩
  have Y1 : ∀ y ∈ Y, y ∉ Z ∧ y ∉ nb G z X ∧ #(nb G y (R \ Z)) ≤ D ∧
      #(nb G y (nb G z X)) ≤ 2 := fun y hy => by
    rw [hY', mem_sdiff, mem_sdiff] at hy
    obtain ⟨⟨y1, y2⟩, y3⟩ := hy
    obtain ⟨-, y4, y5⟩ := mem_filter.1 y1
    exact ⟨y2, y3, ((nb_mono sR).trans y4).trans ((nb_mono h.RX).trans dz),
      (nb_mono (filter_subset_filter _ (subset_univ _))).trans y5⟩
  have Y2 : D ≤ #Y := by
    have := le_card_sdiff (nb G z X) (pr G R z \ Z)
    rw [← hY'] at this
    omega
  generalize nb G z X = N at *
  have sA : A ⊆ N := fun u hu => (A1 u hu).2
  have m2 := markov A (fun u => #(nb G u Y) * #A) (8 * #Y + 1) (#Y * 2 * #A) (by
    rw [← sum_mul, nb_comm]
    exact Nat.mul_le_mul_right _
      (sum_le_card_nsmul _ _ 2 fun y hy => (nb_mono sA).trans (Y1 y hy).2.2.2))
  have m4 : 4 * #{u ∈ A | 8 * #Y + 1 ≤ #(nb G u Y) * #A} ≤ #A := by
    by_contra! hn
    nlinarith
  obtain ⟨A', hA'⟩ : ∃ A' : Finset V, A' =
    {u ∈ A | #(nb G u A) ≤ K ∧ #(nb G u Y) * #A ≤ 8 * #Y} := ⟨_, rfl⟩
  have m5 : #A ≤ #A' + #{u ∈ A | K < #(nb G u A)} + #{u ∈ A | 8 * #Y + 1 ≤ #(nb G u Y) * #A} := by
    refine (card_le_card fun u hu => ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    simp only [mem_union, hA', mem_filter, hu, true_and]
    omega
  have A2 : ∀ u ∈ A', u ∈ A ∧ #(nb G u A) ≤ K ∧ #(nb G u Y) * #A ≤ 8 * #Y := fun u hu => by
    rwa [hA', mem_filter] at hu
  have sA' : A' ⊆ A := fun u hu => (A2 u hu).1
  obtain ⟨H, hH⟩ : ∃ H : Finset W, H = {w ∈ T \ L | M < 8 * (#(nb F w univ) * D)} := ⟨_, rfl⟩
  have H1 : ∀ w, w ∈ H ↔ (w ∈ T ∧ w ∉ L) ∧ M < 8 * (#(nb F w univ) * D) := fun w => by
    rw [hH, mem_filter, mem_sdiff]
  have cH : 64 * #H ≤ #N := by
    have : #H ≤ #{w | M < 8 * (#(nb F w univ) * D)} := card_le_card fun w hw =>
      mem_filter.2 ⟨mem_univ _, ((H1 w).1 hw).2⟩
    omega
  obtain ⟨f, f1, f2⟩ := seat (G := G) (K := K) (A := A')
    (fun a ha => (nb_mono sA').trans (A2 a ha).2.1) _ H rfl
    (h.dg.mono (hH ▸ filter_subset _ _)) (by omega)
  obtain ⟨Y', hYs⟩ : ∃ Y' : Finset V, Y' = {y ∈ Y | ∀ a ∈ H, ¬ G.Adj (f a) y} := ⟨_, rfl⟩
  have Y3 : ∀ y ∈ Y', y ∈ Y ∧ ∀ a ∈ H, ¬ G.Adj (f a) y := fun y hy => by
    rwa [hYs, mem_filter] at hy
  have e3 : #Y ≤ #Y' + ∑ a ∈ H, #(nb G (f a) Y) := by
    refine (card_le_card fun y hy => ?_).trans
      ((card_union_le Y' (H.biUnion fun a => nb G (f a) Y)).trans
        (Nat.add_le_add_left card_biUnion_le _))
    by_cases hx : ∀ a ∈ H, ¬ G.Adj (f a) y
    · exact mem_union_left _ (hYs ▸ mem_filter.2 ⟨hy, hx⟩)
    · push Not at hx
      obtain ⟨x, hx, k⟩ := hx
      exact mem_union_right _ (mem_biUnion.2 ⟨x, hx, mem_nb.2 ⟨hy, k⟩⟩)
  have e4 : 4 * ∑ a ∈ H, #(nb G (f a) Y) ≤ #Y := by
    have h7 := sum_le_card_nsmul H (fun a => #(nb G (f a) Y) * #A) _ fun a ha => (A2 _ (f2 a ha)).2.2
    rw [← sum_mul, smul_eq_mul] at h7
    have h9 := Nat.mul_le_mul_right #Y (show 32 * #H ≤ #A by omega)
    exact Nat.le_of_mul_le_mul_right (by nlinarith) (show 0 < #A by omega)
  obtain ⟨P₁, p1, p2, p3⟩ := top (fun b => #(nb F b univ)) #Y' Tᶜ
  obtain ⟨fp, p4, p5⟩ := inj p2
  have hs : ∀ T : Finset W, ∑ b ∈ T, #(nb F b univ) ≤ E := fun T =>
    (sum_le_sum_of_subset (subset_univ T)).trans h.hE
  have hP : ∀ a ∈ P₁, a ∉ T := fun a ha => mem_compl.1 (p1 ha)
  obtain ⟨e, he, i1, i2⟩ := glue (A := H) (B := P₁) (F := F) (G := G) (g := fp) f1
    ⟨p4, fun a ha b hb k => absurd k (h.ind a (hP a ha) b (hP b hb))⟩
    (Finset.disjoint_left.2 fun a ha hb => hP a hb ((H1 a).1 ha).1.1)
    (fun a ha b hb => ⟨fun k => (Y1 _ (Y3 _ (p5 b hb)).1).2.1 (k ▸ sA (sA' (f2 a ha))),
      fun _ => (Y3 _ (p5 b hb)).2 a ha⟩)
  have e5 : ∀ a ∈ H ∪ P₁, #(nb G (e a) (R \ Z)) ≤ D := fun a ha => by
    obtain ha | ha := mem_union.1 ha
    · rw [i1 a ha]; exact dR _ (A1 _ (sA' (f2 a ha))).1.1
    · rw [i2 a ha]; exact (Y1 _ (Y3 _ (p5 a ha)).1).2.2.1
  have d5 : ∀ x ∈ R \ Z, #(nb G x (R \ Z)) ≤ D := fun x hx => dR x (h.RX (sR hx))
  have r1 := h.room
  have r2 := h.hM
  obtain ⟨u, hu, u1, u2⟩ := greedy (B := (T \ L) \ H) (R := R \ Z) (K := D) he
    (Finset.disjoint_left.2 fun a ha hb => by
      rw [mem_sdiff, mem_sdiff] at hb
      exact (mem_union.1 ha).elim hb.2 fun k => hP a k hb.1.1)
    (fun b hb a ha k => e5 a ha) (fun b hb a ha k => d5)
    (fun b hb => by
      rw [mem_sdiff, mem_sdiff, H1] at hb
      have : ¬ M < 8 * (#(nb F b univ) * D) := fun k => hb.2 ⟨hb.1, k⟩
      omega)
  obtain ⟨w, hw, w1, w2⟩ := greedy (B := Tᶜ \ P₁) (R := R \ Z) (K := D) hu
    (Finset.disjoint_left.2 fun a ha hb => by
      rw [mem_sdiff, mem_compl] at hb
      rw [mem_union, mem_union, H1, mem_sdiff, mem_sdiff] at ha
      exact ha.elim (fun k => k.elim (fun k => hb.1 k.1.1) hb.2) fun k => hb.1 k.1.1)
    (fun b hb a ha k => by
      obtain ha | ha := mem_union.1 ha
      · rw [u1 a ha]; exact e5 a ha
      · exact d5 _ (u2 a ha))
    (fun b hb a ha k => d5)
    (fun b hb => by
      have := (p3 b hb).trans (hs _)
      have h5 : D ≤ 2 * (#Y' + 1) := by omega
      have := Nat.mul_le_mul_left #(nb F b univ) h5
      nlinarith)
  refine ⟨w, hw.mono fun a ha => ?_, fun a ha => ?_⟩
  · have ha := mem_compl.1 ha
    simp only [mem_union, mem_sdiff, mem_compl]
    tauto
  · have ha := mem_compl.1 ha
    by_cases c1 : a ∈ H
    · rw [w1 a (mem_union_left _ (mem_union_left _ c1)), u1 a (mem_union_left _ c1), i1 a c1]
      exact (A1 _ (sA' (f2 a c1))).1.2
    by_cases c2 : a ∈ T
    · have c4 : a ∈ (T \ L) \ H := mem_sdiff.2 ⟨mem_sdiff.2 ⟨c2, ha⟩, c1⟩
      rw [w1 a (mem_union_right _ c4)]
      exact (mem_sdiff.1 (u2 a c4)).2
    by_cases c3 : a ∈ P₁
    · rw [w1 a (mem_union_left _ (mem_union_right _ c3)), u1 a (mem_union_right _ c3), i2 a c3]
      exact (Y1 _ (Y3 _ (p5 a c3)).1).1
    · exact (mem_sdiff.1 (w2 a (mem_sdiff.2 ⟨mem_compl.2 c2, c3⟩))).2

theorem cnt [Fintype V] {M : ℕ} {U : ℕ → Finset V} {v : ℕ → V} (h : Del G M U v) {z : V}
    {J : Finset ℕ} (hJ : J.Nonempty) (h1 : ∀ j ∈ J, j < M ∧ G.Adj z (v j)) :
    ∃ i ∈ J, #J ≤ #(nb G z (U i)) := by
  refine ⟨J.min' hJ, J.min'_mem hJ, card_le_card_of_injOn v (fun j hj => mem_nb.2
    ⟨h.anti (J.min'_le j hj) (h.mem j (h1 j hj).1), (h1 j hj).2⟩) fun i hi j hj e => ?_⟩
  obtain k | k | k := lt_trichotomy i j
  · exact absurd (e ▸ h.mem j (h1 j hj).1) (h.out i j k)
  · exact k
  · exact absurd (e ▸ h.mem i (h1 i hi).1) (h.out j i k)

theorem tinj [Fintype V] {M : ℕ} {U : ℕ → Finset V} {v : ℕ → V} (h : Del G M U v) {z : V}
    {J : Finset ℕ} (h1 : ∀ j ∈ J, j < M ∧ G.Adj z (v j)) :
    Set.InjOn (fun j => #(nb G z (U j))) J := by
  have k : ∀ i ∈ J, ∀ j, i < j → #(nb G z (U j)) < #(nb G z (U i)) := fun i hi j hij =>
    card_lt_card (_root_.ssubset_iff_subset_ne.2 ⟨filter_subset_filter _ (h.anti hij.le), fun e =>
      h.out i j hij (mem_nb.1 (e ▸ mem_nb.2 ⟨h.mem i (h1 i hi).1, (h1 i hi).2⟩ :
        v i ∈ nb G z (U j))).1⟩)
  intro i hi j hj e
  obtain c | c | c := lt_trichotomy i j
  · exact absurd e (k i hi j c).ne'
  · exact c
  · exact absurd e (k j hj i c).ne

theorem cl_mono {X X' R Z Z' : Finset V} (h : X' ⊆ X) (hZ : Z ⊆ Z') :
    cl G X' R Z' ⊆ cl G X R Z := fun u hu => by
  obtain ⟨u1, u2, u3⟩ := mem_filter.1 hu
  refine mem_filter.2 ⟨h u1, fun k => u2 (hZ k), u3.trans (Nat.mul_le_mul_left 2 (nb_mono ?_))⟩
  exact sdiff_subset_sdiff subset_rfl hZ

theorem u4 {A B C D E : Finset V} (h : A ⊆ B ∪ C ∪ D ∪ E) : (#A : ℝ) ≤ #B + #C + #D + #E := by
  have h1 := card_le_card h
  have h2 := card_union_le (B ∪ C ∪ D) E
  have h3 := card_union_le (B ∪ C) D
  have h4 := card_union_le B C
  exact_mod_cast show #A ≤ #B + #C + #D + #E by omega

structure Glo [Fintype V] [Fintype W] (G : SimpleGraph V) (F : SimpleGraph W) (M E d : ℕ)
    (U : ℕ → Finset V) (v : ℕ → V) (T Q : Finset W) (L : ℕ → Finset W) (x D : ℕ → ℕ)
    (Z : ℕ → Finset V) : Prop where
  h : Del G M U v
  hG : NoH G
  hV : Fintype.card V ≤ 2 * M + 1
  hd : 0 < d
  hD : ∀ j, D j = #(nb G (v j) (U j))
  D0 : ∀ j < M, 0 < D j
  lis : Lis F T Q d L x
  hE : ∑ b, #(nb F b univ) ≤ E
  hM : 100000 * (E + Fintype.card W) ≤ M
  h5 : 10 ^ 28 * d ^ 5 ≤ M ^ 2
  hZ : ∀ i j, i ≤ j → j < M → Z i ⊆ Z j
  dirt : ∑ j ∈ range M, (#{z ∈ nb G (v j) (U j) | ¬ Cln G (U j) (U M) (Z j) z} / D j : ℝ) ≤ M / 32
  low : ∀ j < M, ∀ z ∈ cl G (U j) (U M) (Z j), #(pr G (U M) z ∩ cl G (U j) (U M) (Z j)) ≤
    3 * (D j * (1 + x (M / (1024 * D j))))

def Ok [Fintype V] [Fintype W] (G : SimpleGraph V) (F : SimpleGraph W) (M : ℕ) (X R Z : Finset V)
    (D x : ℕ) (z : V) : Prop :=
  Cln G X R Z z ∧ #{w | M < 8 * (#(nb F w univ) * D)} ≤ #(nb G z X) / 64 ∧
    64 * x ≤ #(nb G z X) ∧ 4096 * x ^ 2 * ch G (cl G X R Z) z ≤ #(nb G z X) ^ 3

section
variable [Fintype V] [Fintype W] {M E d : ℕ} {U : ℕ → Finset V} {v : ℕ → V} {T Q : Finset W}
  {L : ℕ → Finset W} {x D : ℕ → ℕ} {Z : ℕ → Finset V}

theorem Glo.pos (g : Glo G F M E d U v T Q L x D Z) : 0 < M ∧ 10 ^ 14 * d ^ 2 ≤ M := by
  have hd := g.hd
  have h1 : 10 ^ 14 * d ^ 2 ≤ M := by
    refine (Nat.pow_le_pow_iff_left two_ne_zero).1 (le_trans ?_ g.h5)
    have := Nat.pow_le_pow_right hd (show 4 ≤ 5 by norm_num)
    nlinarith
  have : 0 < d ^ 2 := by positivity
  exact ⟨by omega, h1⟩

theorem Glo.cla (g : Glo G F M E d U v T Q L x D Z) :
    Cla M (8192 * d ^ 2 / M) D (fun j => x (M / (1024 * D j)))
      (fun j z => ch G (cl G (U j) (U M) (Z j)) z) (fun j z => #(nb G z (U j)))
      fun j z => G.Adj z (v j) := by
  obtain ⟨hM, -⟩ := g.pos
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hV : (Fintype.card V : ℝ) ≤ 2 * M + 1 := by exact_mod_cast g.hV
  refine ⟨g.D0, fun j hj => ?_, fun i j z hij hj => ch_mono
    (cl_mono (g.h.anti hij) (g.hZ i j hij hj)) z, fun z J hJ h1 => cnt g.h hJ h1, fun j _ => ?_,
    fun j hj => ?_, by linarith⟩
  · have h1 : M < 1024 * D j * (M / (1024 * D j) + 1) :=
      Nat.lt_mul_div_succ _ (by have := g.D0 j hj; omega)
    have h2 := g.lis.prod (M / (1024 * D j))
    generalize M / (1024 * D j) = K at *
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have h3 := Nat.mul_le_mul_left (x K) h1.le
    have h4 := Nat.mul_le_mul_left (1024 * D j) h2
    have : x K * M ≤ 8192 * d ^ 2 * D j := by nlinarith
    exact_mod_cast this
  · have h1 := sum_ch g.hG (cl G (U j) (U M) (Z j))
    have h2 := h1.trans (Nat.mul_le_mul_left 2 (card_le_univ _))
    rw [Fintype.card_prod] at h2
    have h3 : (∑ z, ch G (cl G (U j) (U M) (Z j)) z : ℝ) ≤
        2 * (Fintype.card V * Fintype.card V) := by exact_mod_cast h2
    have h4 : (0 : ℝ) ≤ Fintype.card V := by positivity
    nlinarith
  · have h1 := (sum_ch g.hG (cl G (U j) (U M) (Z j))).trans
      (Nat.mul_le_mul_left 2 (two_card _ (U M)))
    have h2 := sum_le_card_nsmul _ _ _ (g.low j hj)
    have h3 := Nat.mul_le_mul_right (3 * (D j * (1 + x (M / (1024 * D j)))))
      (card_le_univ (cl G (U j) (U M) (Z j)))
    rw [smul_eq_mul] at h2
    generalize x (M / (1024 * D j)) = X at *
    have h4 : ∑ z, ch G (cl G (U j) (U M) (Z j)) z ≤ 12 * (Fintype.card V * (D j * (1 + X))) := by
      linarith
    have h5 : (∑ z, ch G (cl G (U j) (U M) (Z j)) z : ℝ) ≤
      12 * (Fintype.card V * (D j * (1 + X))) := by exact_mod_cast h4
    have h6 : (0 : ℝ) ≤ D j * (1 + X) := by positivity
    have h7 := mul_le_mul_of_nonneg_right (show (Fintype.card V : ℝ) ≤ 3 * M by linarith) h6
    linarith

theorem swp (D : ℕ → ℕ) (P : ℕ → V → Prop) [∀ j z, Decidable (P j z)] :
    ∑ j ∈ range M, (#{z ∈ nb G (v j) (U j) | P j z} / D j : ℝ) ≤
      ∑ z, ∑ j ∈ range M with G.Adj z (v j) ∧ P j z, (1 / D j : ℝ) := calc
  _ = ∑ j ∈ range M, ∑ z ∈ nb G (v j) (U j) with P j z, (1 / D j : ℝ) :=
    sum_congr rfl fun j _ => by rw [sum_const, nsmul_eq_mul, mul_one_div]
  _ = ∑ z, ∑ j ∈ range M with z ∈ ({z ∈ nb G (v j) (U j) | P j z} : Finset V), (1 / D j : ℝ) :=
    sum_comm' fun j z => by
      rw [mem_filter (s := range M)]
      exact (and_iff_left (mem_univ z)).symm
  _ ≤ _ := sum_le_sum fun z _ => sum_le_sum_of_subset_of_nonneg (fun j hj => by
      obtain ⟨j1, j2⟩ := mem_filter.1 hj
      obtain ⟨j2, j3⟩ := mem_filter.1 j2
      exact mem_filter.2 ⟨j1, (mem_nb.1 j2).2.symm, j3⟩) fun j _ _ => by positivity

theorem Glo.cs (g : Glo G F M E d U v T Q L x D Z) {c : ℝ} (hc : 0 ≤ c) {f : V → ℝ}
    (hf : ∀ z, f z ≤ c / M) : ∑ z, f z ≤ 3 * c := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast g.pos.1
  refine (sum_le_card_nsmul _ _ _ fun z _ => hf z).trans ?_
  rw [nsmul_eq_mul, card_univ]
  refine (mul_le_mul_of_nonneg_right g.cla.hV (by positivity)).trans_eq ?_
  field_simp

theorem Glo.b1 (g : Glo G F M E d U v T Q L x D Z) :
    ∑ j ∈ range M, (#{z ∈ nb G (v j) (U j) | #(nb G z (U j)) / 64 <
      #{w | M < 8 * (#(nb F w univ) * D j)}} / D j : ℝ) ≤ 3 * (512 * E) := by
  refine (swp D fun j z => #(nb G z (U j)) / 64 < #{w | M < 8 * (#(nb F w univ) * D j)}).trans
    (g.cs (by positivity) fun z => ?_)
  refine (sumb g.pos.1 (t := fun j => #(nb G z (U j))) (fun w => #(nb F w univ)) (fun j hj => ?_)
    (tinj g.h (z := z) fun j hj => ?_) (fun j hj => (mem_filter.1 hj).2.2)).trans ?_
  · exact g.D0 j (mem_range.1 (mem_filter.1 hj).1)
  · exact ⟨mem_range.1 (mem_filter.1 hj).1, (mem_filter.1 hj).2.1⟩
  · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
    exact_mod_cast g.hE

theorem Glo.b2 (g : Glo G F M E d U v T Q L x D Z) :
    ∑ j ∈ range M, (#{z ∈ nb G (v j) (U j) | #(nb G z (U j)) <
      64 * x (M / (1024 * D j))} / D j : ℝ) ≤ 3 * (1000000 * d ^ 2) :=
  (swp D fun j z => #(nb G z (U j)) < 64 * x (M / (1024 * D j))).trans
    (g.cs (by positivity) fun z => sumx g.pos.1 g.hd g.lis (t := fun j => #(nb G z (U j)))
      (fun j hj => g.D0 j (mem_range.1 (mem_filter.1 hj).1))
      (tinj g.h (z := z) fun j hj => ⟨mem_range.1 (mem_filter.1 hj).1, (mem_filter.1 hj).2.1⟩)
      fun j hj => (mem_filter.1 hj).2.2)

theorem Glo.b3 (g : Glo G F M E d U v T Q L x D Z) :
    ∑ j ∈ range M, (#{z ∈ nb G (v j) (U j) | #(nb G z (U j)) ^ 3 <
      4096 * x (M / (1024 * D j)) ^ 2 * ch G (cl G (U j) (U M) (Z j)) z} / D j : ℝ) ≤ M / 64 := by
  obtain ⟨hM, h2⟩ := g.pos
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h2' : (10 ^ 14 * d ^ 2 : ℝ) ≤ M := by exact_mod_cast h2
  have h5' : (10 ^ 28 * d ^ 5 : ℝ) ≤ M ^ 2 := by exact_mod_cast g.h5
  have hd : (0 : ℝ) < d := by exact_mod_cast g.hd
  refine (swp D fun j z => #(nb G z (U j)) ^ 3 <
    4096 * x (M / (1024 * D j)) ^ 2 * ch G (cl G (U j) (U M) (Z j)) z).trans
      (clsum g.cla (by positivity) ?_ ?_)
  · rw [div_le_iff₀ (by linarith)]
    nlinarith
  · rw [div_pow, div_mul_eq_mul_div, mul_div_assoc', div_le_one (by positivity)]
    have := pow_le_pow_left₀ (by positivity) h5' 2
    have h6 : (10 ^ 56 * d ^ 10 : ℝ) ≤ M ^ 4 := by linarith
    have h7 := mul_le_mul_of_nonneg_right h6 (by linarith : (0 : ℝ) ≤ M)
    have h8 : (0 : ℝ) ≤ d ^ 10 * M := by positivity
    linarith

theorem Glo.bad (g : Glo G F M E d U v T Q L x D Z) :
    ∑ j ∈ range M, (#{z ∈ nb G (v j) (U j) | ¬ Ok G F M (U j) (U M) (Z j) (D j)
      (x (M / (1024 * D j))) z} / D j : ℝ) ≤ M / 8 := by
  have h2 : (10 ^ 14 * d ^ 2 : ℝ) ≤ M := by exact_mod_cast g.pos.2
  have hE : (100000 * E : ℝ) ≤ M := by exact_mod_cast (show 100000 * E ≤ M by have := g.hM; omega)
  have tot : ∀ j ∈ range M, (#{z ∈ nb G (v j) (U j) | ¬ Ok G F M (U j) (U M) (Z j) (D j)
      (x (M / (1024 * D j))) z} / D j : ℝ) ≤
      #{z ∈ nb G (v j) (U j) | ¬ Cln G (U j) (U M) (Z j) z} / D j +
      #{z ∈ nb G (v j) (U j) | #(nb G z (U j)) / 64 < #{w | M < 8 * (#(nb F w univ) * D j)}} / D j +
      #{z ∈ nb G (v j) (U j) | #(nb G z (U j)) < 64 * x (M / (1024 * D j))} / D j +
      #{z ∈ nb G (v j) (U j) | #(nb G z (U j)) ^ 3 <
        4096 * x (M / (1024 * D j)) ^ 2 * ch G (cl G (U j) (U M) (Z j)) z} / D j := fun j _ => by
    rw [← add_div, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right (u4 fun z hz => ?_) (by positivity)
    obtain ⟨z1, z2⟩ := mem_filter.1 hz
    rw [Ok, not_and_or, not_and_or, not_and_or, not_le, not_le, not_le] at z2
    simp only [mem_union, mem_filter, z1, true_and]
    tauto
  refine (sum_le_sum tot).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
  have b0 := g.dirt
  have b1 := g.b1
  have b2 := g.b2
  have b3 := g.b3
  linarith

end

theorem setup [Fintype V] [Fintype W] {M E d : ℕ} (hG : NoH G) (hN : 2 * M ≤ Fintype.card V)
    (hN' : Fintype.card V ≤ 2 * M + 1) {S Q : Finset W} (hd : 0 < d) (hS : #S ≤ d)
    (hs : ∑ q ∈ Q, #(nb F q Q) ≤ 2 * d ^ 2) (hi : ∀ a ∉ S ∪ Q, ∀ b ∉ S ∪ Q, ¬ F.Adj a b)
    (hE : ∑ b, #(nb F b univ) ≤ E) (hM : 100000 * (E + Fintype.card W) ≤ M)
    (h5 : 10 ^ 28 * d ^ 5 ≤ M ^ 2) (hn : ¬ ∃ f, PEmb F G univ f) :
    ∃ U v L x D Z, Glo G F M E d U v (S ∪ Q) Q L x D Z ∧ ∀ j < M,
      Stp G F (U j) (U M) (Z j) (D j) M E (x (M / (1024 * D j))) (S ∪ Q) (L (M / (1024 * D j))) ∧
      ¬ ∃ f, PEmb F G (L (M / (1024 * D j)))ᶜ f ∧ ∀ b ∈ (L (M / (1024 * D j)))ᶜ, f b ∉ Z j := by
  have hM0 : 0 < M := Nat.pos_of_ne_zero fun k => by
    have : 0 < d ^ 5 := by positivity
    rw [k] at h5
    simp at h5
    omega
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨U, v, h⟩ := exists_del G (M := M) (by omega)
  have cM := h.card M le_rfl
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℕ, ∀ j, D j = #(nb G (v j) (U j)) := ⟨_, fun _ => rfl⟩
  have hU : ∀ j < M, M ≤ #(U j) := fun j hj =>
    le_trans (by omega) (card_le_card (h.anti hj.le))
  have D0 : ∀ j < M, 0 < D j := fun j hj => by
    refine Nat.pos_of_ne_zero fun k => hn ?_
    rw [hD] at k
    obtain ⟨f, hf, -⟩ := greedy (A := ∅) (B := univ) (F := F) (G := G) (R := U j) (K := 0)
      (f := fun _ => v 0) ⟨by simp, by simp⟩ (disjoint_empty_left _) (by simp)
      (fun _ _ _ _ _ x hx => k ▸ h.max j hj x hx) (fun b _ => by have := hU j hj; omega)
    exact ⟨f, hf.mono fun x _ => by simp⟩
  have Dle : ∀ i j, i ≤ j → j < M → D j ≤ D i := fun i j hij hj => by
    rw [hD, hD]
    exact h.le hij hj
  obtain ⟨L, x, hL⟩ := exists_lis (F := F) hd hS hs
  have Lm : ∀ i j, i ≤ j → j < M → L (M / (1024 * D i)) ⊆ L (M / (1024 * D j)) :=
    fun i j hij hj => hL.mono (Nat.div_le_div_left (Nat.mul_le_mul_left _ (Dle i j hij hj))
      (by have := D0 j hj; omega))
  have Lc : ∀ j, 1024 * (#(L (M / (1024 * D j))) * D j) ≤ M := fun j => by
    have h1 := Nat.mul_le_mul_right (D j) (hL.card (M / (1024 * D j)))
    have h2 := Nat.div_mul_le_self M (1024 * D j)
    linarith
  obtain ⟨a, a1, a2, a3⟩ := seats (F := F) (L := fun j => L (M / (1024 * D j))) h hM0 (by omega)
    (fun j hj => by rw [← hD]; exact D0 j hj) Lm (fun j _ => by rw [← hD]; exact Lc j)
  simp only [← hD] at a3
  have stp : ∀ j < M, Stp G F (U j) (U M) (zz G a (L (M / (1024 * D j)))) (D j) M E
      (x (M / (1024 * D j))) (S ∪ Q) (L (M / (1024 * D j))) := fun j hj => by
    have dg : ∀ u ∈ U j, #(nb G u (U j)) ≤ D j := fun u hu => hD j ▸ h.max j hj u hu
    refine ⟨h.anti hj.le, dg, D0 j hj, ?_, hi, hL.dg _, hL.sub _, hE, by omega⟩
    have c1 := Lc j
    have c2 := Lm j (M - 1) (by omega) (by omega)
    generalize L (M / (1024 * D j)) = B at *
    have c3 : U M ∩ zz G a B ⊆ B.biUnion fun i => insert (a i) (nb G (a i) (U M)) := fun u hu => by
      obtain ⟨u1, u2⟩ := mem_inter.1 hu
      obtain ⟨i, i1, i2⟩ := mem_biUnion.1 u2
      exact mem_biUnion.2 ⟨i, i1, mem_insert.2 ((mem_insert.1 i2).imp_right fun k =>
        mem_nb.2 ⟨u1, (mem_nb.1 k).2⟩)⟩
    have c4 := (card_le_card c3).trans (card_biUnion_le_card_mul B _ (D j + 1) fun i i1 =>
      (card_insert_le _ _).trans (Nat.succ_le_succ ((nb_mono (h.anti hj.le)).trans
        (dg _ (h.anti hj.le (a2 i (c2 i1)))))))
    have c5 := card_sdiff_add_card_inter (U M) (zz G a B)
    have c6 := Nat.mul_le_mul_left #B (show D j + 1 ≤ 2 * D j by have := D0 j hj; omega)
    have c7 : #B * (2 * D j) = 2 * (#B * D j) := by ring
    omega
  have out : ∀ j < M, ¬ ∃ f, PEmb F G (L (M / (1024 * D j)))ᶜ f ∧
      ∀ b ∈ (L (M / (1024 * D j)))ᶜ, f b ∉ zz G a (L (M / (1024 * D j))) := fun j hj => by
    rintro ⟨f, f1, f2⟩
    have k : ∀ i ∈ L (M / (1024 * D j)), ∀ u, u ∈ insert (a i) (nb G (a i) univ) →
      u ∈ zz G a (L (M / (1024 * D j))) := fun i hi u hu => mem_biUnion.2 ⟨i, hi, hu⟩
    obtain ⟨e, he, -⟩ := glue (a1.mono (Lm j (M - 1) (by omega) (by omega))) f1 disjoint_compl_right
      fun i hi b hb => ⟨fun q => f2 b hb (k i hi _ (mem_insert.2 (Or.inl q.symm))),
        fun _ q => f2 b hb (k i hi _ (mem_insert_of_mem (mem_nb.2 ⟨mem_univ _, q⟩)))⟩
    exact hn ⟨e, he.mono fun b _ => by simp⟩
  refine ⟨U, v, L, x, D, fun j => zz G a (L (M / (1024 * D j))), ⟨h, hG, hN', hd, hD, D0, hL, hE,
    hM, h5, fun i j hij hj => biUnion_subset_biUnion_of_subset_left _ (Lm i j hij hj), a3,
    fun j hj z hz => ?_⟩, fun j hj => ⟨stp j hj, out j hj⟩⟩
  by_contra! k
  exact out j hj (mode2 (stp j hj) hz k.le)

theorem core [Fintype V] [Fintype W] {M E d : ℕ} (hG : NoH G) (hN : 2 * M ≤ Fintype.card V)
    (hN' : Fintype.card V ≤ 2 * M + 1) {S Q : Finset W} (hd : 0 < d) (hS : #S ≤ d)
    (hs : ∑ q ∈ Q, #(nb F q Q) ≤ 2 * d ^ 2) (hi : ∀ a ∉ S ∪ Q, ∀ b ∉ S ∪ Q, ¬ F.Adj a b)
    (hE : ∑ b, #(nb F b univ) ≤ E) (hM : 100000 * (E + Fintype.card W) ≤ M)
    (h5 : 10 ^ 28 * d ^ 5 ≤ M ^ 2) : ∃ f, PEmb F G univ f := by
  by_contra hn
  obtain ⟨U, v, L, x, D, Z, g, hk⟩ := setup hG hN hN' hd hS hs hi hE hM h5 hn
  obtain ⟨M0, M1⟩ := g.pos
  have hD := g.hD
  obtain ⟨X, hX⟩ : ∃ X : ℕ → Finset V, ∀ j, X j = {z ∈ nb G (v j) (U j) |
    Ok G F M (U j) (U M) (Z j) (D j) (x (M / (1024 * D j))) z} := ⟨_, fun _ => rfl⟩
  have Xs : ∀ j, X j ⊆ nb G (v j) (U j) := fun j => hX j ▸ filter_subset _ _
  have pz : ∀ j < M, ∀ z ∈ X j, #(pr G (U M) z) ≤ 4 * #(nb G (v j) (U j)) := fun j hj z hz => by
    rw [hX, mem_filter] at hz
    obtain ⟨hz, o1, o2, o3, o4⟩ := hz
    obtain ⟨z1, z2⟩ := mem_nb.1 hz
    by_contra! k
    rw [← hD] at k
    exact (hk j hj).2 (mode1 (hk j hj).1 z1 o1 k.le
      (card_pos.2 ⟨v j, mem_nb.2 ⟨g.h.mem j hj, z2.symm⟩⟩) o3 o4 o2)
  have c1 := card_filter_add_card_filter_not (s := range M) (fun j => D j ≤ 2 * #(X j))
  rw [card_range] at c1
  have h4 := half (filter_subset (fun j => ¬ D j ≤ 2 * #(X j)) (range M))
    (fun j _ => by positivity) (fun j hj => by
      obtain ⟨j1, j2⟩ := mem_filter.1 hj
      have c2 := card_filter_add_card_filter_not (s := nb G (v j) (U j))
        (fun z => Ok G F M (U j) (U M) (Z j) (D j) (x (M / (1024 * D j))) z)
      rw [← hX, ← hD] at c2
      have d0 := g.D0 j (mem_range.1 j1)
      rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast d0)]
      have : 1 * D j ≤ #{z ∈ nb G (v j) (U j) |
        ¬ Ok G F M (U j) (U M) (Z j) (D j) (x (M / (1024 * D j))) z} * 2 := by omega
      exact_mod_cast this) g.bad
  have cJ : 3 * M ≤ 4 * #{j ∈ range M | D j ≤ 2 * #(X j)} := by
    generalize #{j ∈ range M | ¬ D j ≤ 2 * #(X j)} = a at c1 h4
    have h5 : 4 * a ≤ M := by
      have : (4 * a : ℝ) ≤ M := by linarith
      exact_mod_cast this
    omega
  obtain ⟨J, hJ⟩ : ∃ J : Finset ℕ, J = {j ∈ range M | D j ≤ 2 * #(X j)} := ⟨_, rfl⟩
  have Jm : ∀ j ∈ J, j < M ∧ #(nb G (v j) (U j)) ≤ 2 * #(X j) := fun j hj => by
    rw [hJ, mem_filter, mem_range, hD] at hj
    exact hj
  rw [← hJ] at cJ
  have D0 : ∀ j ∈ J, 0 < #(nb G (v j) (U j)) := fun j hj => hD j ▸ g.D0 j (Jm j hj).1
  have cL : ∀ j ∈ J, 12 * #(nb G (v j) (U j)) ≤ ∑ z, #{y | Lk G (X j) y z ∧
      #(nb G y (U M)) ≤ #(nb G z (U M))} := fun j hj => by
    obtain ⟨j1, j2⟩ := Jm j hj
    have := lk_card hG (fun y hy => (mem_nb.1 (Xs j hy)).2) fun y => #(nb G y (U M))
    by_contra! k
    exact hn (few (F := F) g.h j1 (Xs j) j2 (by omega) hE (by have := g.h.card j j1.le; omega))
  have fin : ∑ j ∈ J, (12 : ℝ) ≤ ∑ z : V, 4 := calc
    _ ≤ ∑ j ∈ J, ∑ z, (#{y | Lk G (X j) y z ∧ #(nb G y (U M)) ≤ #(nb G z (U M))} /
        #(nb G (v j) (U j)) : ℝ) := sum_le_sum fun j hj => by
        rw [← sum_div, le_div_iff₀ (by exact_mod_cast D0 j hj)]
        exact_mod_cast cL j hj
    _ = _ := sum_comm
    _ ≤ _ := sum_le_sum fun z _ => up g.h hG (fun j hj => (Jm j hj).1) D0 Xs
      (fun j hj z hz => pz j (Jm j hj).1 z hz) z
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ] at fin
  have : #J * 12 ≤ Fintype.card V * 4 := by exact_mod_cast fin
  have : 0 < d ^ 2 := by positivity
  omega

theorem edges [Fintype W] (Q : Finset W) (s : Set W) (hs : ∀ a, a ∈ Q ↔ a ∈ s) :
    ∑ q ∈ Q, #(nb F q Q) = 2 * (F.induce s).edgeSet.ncard := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ← sum_degrees_eq_twice_card_edges,
    Finset.sum_subtype Q hs]
  refine sum_congr rfl fun q _ => ?_
  rw [← card_neighborFinset_eq_degree, ← card_map (Function.Embedding.subtype _)]
  congr 1
  ext b
  simp [mem_nb, hs, and_comm]

end

theorem few_edges_outside :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (F : SimpleGraph (Fin n)) (S I : Finset (Fin n)),
      (∀ v, ∃ w, F.Adj v w) → F.IsIndepSet (I : Set (Fin n)) →
        ∀ N : ℕ, C * ((F.edgeSet.ncard : ℝ) + (#S : ℝ) ^ (5 / 2 : ℝ) +
            ((F.induce (((S ∪ I : Finset (Fin n)) : Set (Fin n))ᶜ)).edgeSet.ncard : ℝ) ^
              (5 / 4 : ℝ)) ≤ N →
          ∀ G : SimpleGraph (Fin N), H5 ⊑ G ∨ F ⊑ Gᶜ := by
  classical
  refine ⟨10 ^ 16, by norm_num, fun n F S I hF hI N hN G => or_iff_not_imp_left.2 fun hH => ?_⟩
  have hm : ∑ b, #(nb F b univ) = 2 * F.edgeSet.ncard := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, ← sum_degrees_eq_twice_card_edges]
    refine sum_congr rfl fun b _ => congrArg _ ?_
    ext
    simp [mem_nb]
  have hn : n ≤ ∑ b, #(nb F b univ) := by
    simpa using card_nsmul_le_sum univ (fun b => #(nb F b univ)) 1 fun b _ =>
      card_pos.2 ((hF b).imp fun w k => mem_nb.2 ⟨mem_univ _, k⟩)
  obtain rfl | hn0 := n.eq_zero_or_pos
  · exact ⟨⟨⟨fun a => a.elim0, fun {a} => a.elim0⟩, fun a => a.elim0⟩⟩
  have he := edges (F := F) (S ∪ I)ᶜ (((S ∪ I : Finset (Fin n)) : Set (Fin n))ᶜ) (by simp)
  generalize (F.induce (((S ∪ I : Finset (Fin n)) : Set (Fin n))ᶜ)).edgeSet.ncard = e at *
  have hx : ((#S : ℝ) ^ (5 / 2 : ℝ)) ^ 2 = (#S : ℝ) ^ 5 := by
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast]
    norm_num
  have hy : (((e : ℝ) ^ (5 / 4 : ℝ)) ^ 2) ^ 2 = (e : ℝ) ^ 5 := by
    rw [← pow_mul, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast]
    norm_num
  have hx0 : (0 : ℝ) ≤ (#S : ℝ) ^ (5 / 2 : ℝ) := by positivity
  have hy0 : (0 : ℝ) ≤ (e : ℝ) ^ (5 / 4 : ℝ) := by positivity
  generalize (#S : ℝ) ^ (5 / 2 : ℝ) = x at *
  generalize (e : ℝ) ^ (5 / 4 : ℝ) = y at *
  have hq : ((Nat.sqrt e : ℝ)) ^ 5 ≤ y ^ 2 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    have h1 : (Nat.sqrt e : ℝ) ^ 2 ≤ e := by exact_mod_cast Nat.sqrt_le' e
    rw [hy]
    exact (by ring : ((Nat.sqrt e : ℝ) ^ 5) ^ 2 = ((Nat.sqrt e : ℝ) ^ 2) ^ 5).trans_le
      (pow_le_pow_left₀ (by positivity) h1 5)
  have hq2 : e < (Nat.sqrt e + 1) ^ 2 := Nat.lt_succ_sqrt' e
  generalize Nat.sqrt e = q at *
  have m0 : (0 : ℝ) ≤ F.edgeSet.ncard := by positivity
  have m1 : 1 ≤ F.edgeSet.ncard := by omega
  have h1 : 10 ^ 16 * F.edgeSet.ncard ≤ N := by
    have : (10 ^ 16 * F.edgeSet.ncard : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have h2 : 10 ^ 32 * (#S ^ 5 + q ^ 5 + 1) ≤ N ^ 2 := by
    have m1' : (1 : ℝ) ≤ F.edgeSet.ncard := by exact_mod_cast m1
    have h3 : (10 ^ 16 * (1 + x + y)) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity)
      (by linarith) 2
    have h4 : (10 ^ 32 * (#S ^ 5 + q ^ 5 + 1) : ℝ) ≤ N ^ 2 := by
      rw [← hx]
      nlinarith [mul_nonneg hx0 hy0]
    exact_mod_cast h4
  have h3 : (#S + q + 1) ^ 5 ≤ 243 * (#S ^ 5 + q ^ 5 + 1) := by
    have k : ∀ w, #S + q + 1 ≤ 3 * w → w ^ 5 ≤ #S ^ 5 + q ^ 5 + 1 →
        (#S + q + 1) ^ 5 ≤ 243 * (#S ^ 5 + q ^ 5 + 1) := fun w w1 w2 =>
      (Nat.pow_le_pow_left w1 5).trans (by rw [mul_pow]; omega)
    by_cases k1 : q ≤ #S ∧ 1 ≤ #S
    · exact k #S (by omega) (by omega)
    by_cases k2 : #S ≤ q ∧ 1 ≤ q
    · exact k q (by omega) (by omega)
    · exact k 1 (by omega) (by omega)
  have h4 : N ^ 2 ≤ (3 * (N / 2)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hI' : ∀ a ∉ S ∪ (S ∪ I)ᶜ, a ∈ I := fun a ha => by
    simp only [mem_union, mem_compl] at ha
    tauto
  obtain ⟨f, hf⟩ := core (F := F) (M := N / 2) (S := S) (Q := (S ∪ I)ᶜ) (d := #S + q + 1)
    (E := 2 * F.edgeSet.ncard) (noH hH) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by omega) (by omega) (he.trans_le
      (Nat.mul_le_mul_left 2 (hq2.le.trans (Nat.pow_le_pow_left (by omega) 2))))
    (fun a ha b hb k => hI (mem_coe.2 (hI' a (by simp only [mem_union, mem_compl] at ha ⊢; exact ha)))
      (mem_coe.2 (hI' b (by simp only [mem_union, mem_compl] at hb ⊢; exact hb))) k.ne k)
    hm.le (by rw [Fintype.card_fin]; omega) (by rw [mul_pow] at h4; omega)
  exact ⟨⟨⟨f, fun {a b} k => (compl_adj _ _ _).2 ⟨fun e => k.ne (hf.1 (by simp) (by simp) e),
    hf.2 a (mem_univ a) b (mem_univ b) k⟩⟩, fun a b e => hf.1 (by simp) (by simp) e⟩⟩

end Erdos567.FewEdgesOutside
