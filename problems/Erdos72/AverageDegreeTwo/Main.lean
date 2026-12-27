import Mathlib

namespace Erdos72.AverageDegreeTwo

open SimpleGraph Filter

universe u

noncomputable def avgDegree {V : Type u} [Fintype V] (G : SimpleGraph V) : ℝ :=
  2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ)

def DensityZero (A : Set ℕ) : Prop :=
  Tendsto (fun x : ℕ => ((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ)) atTop (nhds 0)

def HasCycleIn {V : Type u} (A : Set ℕ) (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length ∈ A

def lengths : Set ℕ := {m | ∃ k : ℕ, 4 ^ k ≤ m ∧ m ≤ 4 ^ k + 2 ^ k}

section Links

variable {V : Type u} {G : SimpleGraph V}

def Link (G : SimpleGraph V) (S : Finset V) (d : ℕ) (x y : V) : Prop :=
  ∃ p : G.Walk x y, p.length ≤ d ∧ ∀ w ∈ p.support, w ∈ S

theorem Link.symm {S : Finset V} {d : ℕ} {x y : V} (h : Link G S d x y) : Link G S d y x := by
  obtain ⟨p, hp, hs⟩ := h
  exact ⟨p.reverse, by simpa using hp, by simpa using hs⟩

theorem Link.trans {S : Finset V} {d e : ℕ} {x y z : V} (h : Link G S d x y)
    (h' : Link G S e y z) : Link G S (d + e) x z := by
  obtain ⟨p, hp, hs⟩ := h
  obtain ⟨q, hq, ht⟩ := h'
  refine ⟨p.append q, by rw [Walk.length_append]; omega, fun w hw => ?_⟩
  rcases (Walk.mem_support_append_iff p q).1 hw with h | h
  · exact hs w h
  · exact ht w h

theorem Link.mono {S T : Finset V} {d e : ℕ} {x y : V} (h : Link G S d x y) (hST : S ⊆ T)
    (hde : d ≤ e) : Link G T e x y := by
  obtain ⟨p, hp, hs⟩ := h
  exact ⟨p, hp.trans hde, fun w hw => hST (hs w hw)⟩

theorem Link.right_mem {S : Finset V} {d : ℕ} {x y : V} (h : Link G S d x y) : y ∈ S := by
  obtain ⟨p, hp, hs⟩ := h
  exact hs y p.end_mem_support

noncomputable def ball (G : SimpleGraph V) (S X : Finset V) (d : ℕ) : Finset V := by
  classical exact S.filter (fun v => ∃ x ∈ X, Link G S d x v)

theorem mem_ball {S X : Finset V} {d : ℕ} {v : V} :
    v ∈ ball G S X d ↔ ∃ x ∈ X, Link G S d x v := by
  classical
  unfold ball
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.choose_spec.2.right_mem, h⟩⟩

theorem ball_subset {S X : Finset V} {d : ℕ} : ball G S X d ⊆ S := fun v hv => by
  obtain ⟨x, _, h⟩ := mem_ball.1 hv
  exact h.right_mem

theorem ball_mono {S X : Finset V} {d e : ℕ} (hde : d ≤ e) :
    ball G S X d ⊆ ball G S X e := fun v hv => by
  obtain ⟨x, hx, h⟩ := mem_ball.1 hv
  exact mem_ball.2 ⟨x, hx, h.mono (Finset.Subset.refl _) hde⟩

theorem subset_ball {S X : Finset V} (hX : X ⊆ S) (d : ℕ) : X ⊆ ball G S X d := fun v hv =>
  mem_ball.2 ⟨v, hv, Walk.nil, by simp, by simpa using hX hv⟩

theorem ball_step {S X : Finset V} {d : ℕ} {v w : V} (hv : v ∈ ball G S X d)
    (h : G.Adj v w) (hw : w ∈ S) : w ∈ ball G S X (d + 1) := by
  obtain ⟨x, hx, hl⟩ := mem_ball.1 hv
  exact mem_ball.2 ⟨x, hx, hl.trans ⟨h.toWalk, by simp, by simp [hl.right_mem, hw]⟩⟩

def Expands (G : SimpleGraph V) (U : Finset V) (R : ℕ) : Prop :=
  ∀ X ⊆ U, 2 * X.card ≤ U.card → ∀ N : Finset V,
    (∀ x ∈ X, ∀ y ∈ U, G.Adj x y → y ∈ X ∨ y ∈ N) → X.card ≤ R * N.card

variable [DecidableEq V]

theorem ball_growth {U S X : Finset V} {R d : ℕ} (hE : Expands G U R) (hS : S ⊆ U) (hX : X ⊆ S)
    (hZ : 2 * R * (U \ S).card ≤ X.card) (hd : 2 * (ball G S X d).card ≤ U.card) :
    (2 * R + 1) * (ball G S X d).card ≤ 2 * R * (ball G S X (d + 1)).card := by
  have h1 := hE (ball G S X d) (ball_subset.trans hS) hd
    ((ball G S X (d + 1) \ ball G S X d) ∪ (U \ S)) (by
      intro x hx y hy hxy
      by_cases hyS : y ∈ S
      · have := ball_step hx hxy hyS
        by_cases hyB : y ∈ ball G S X d <;> simp [hyB, this]
      · right
        simp [hy, hyS])
  have h2 := Finset.card_union_le (ball G S X (d + 1) \ ball G S X d) (U \ S)
  have h3 := Finset.card_sdiff_add_card_eq_card (ball_mono (G := G) (S := S) (X := X) d.le_succ)
  have h4 := Finset.card_le_card (subset_ball (G := G) hX d)
  have h5 := Nat.mul_le_mul_left R h2
  simp only [Nat.succ_eq_add_one] at h3
  nlinarith

theorem bernoulli (r q : ℕ) (hr : 0 < r) : r ^ (r * q) * (q + 1) ≤ (r + 1) ^ (r * q) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h0 : 0 ≤ (1 / r : ℝ) := by positivity
  have h := one_add_mul_le_pow (a := (1 / r : ℝ)) (by linarith) (r * q)
  have h1 : (r : ℝ) ^ (r * q) * (1 + 1 / r) ^ (r * q) = (r + 1) ^ (r * q) := by
    rw [← mul_pow]
    congr 1
    field_simp
  have h2 : 1 + ((r * q : ℕ) : ℝ) * (1 / r) = q + 1 := by
    push_cast
    field_simp
    ring
  rw [h2] at h
  have h3 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ (r * q))
  rw [h1] at h3
  exact_mod_cast h3

theorem ball_big {U S X : Finset V} {R Q : ℕ} (hE : Expands G U R) (hS : S ⊆ U) (hX : X ⊆ S)
    (hZ : 2 * R * (U \ S).card ≤ X.card) (hR : 0 < R) (hX0 : X.Nonempty) (hU : U.card ≤ Q ^ 20) :
    U.card < 2 * (ball G S X (40 * R * Q)).card := by
  by_contra hcon
  push Not at hcon
  have key : ∀ i ≤ 40 * R * Q, (2 * R + 1) ^ i * X.card ≤ (2 * R) ^ i * (ball G S X i).card := by
    intro i
    induction i with
    | zero => intro _; simpa using Finset.card_le_card (subset_ball (G := G) hX 0)
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := ball_growth hE hS hX hZ (d := i)
        (le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card (ball_mono (by omega)))) hcon)
      calc (2 * R + 1) ^ (i + 1) * X.card = (2 * R + 1) * ((2 * R + 1) ^ i * X.card) := by ring
        _ ≤ (2 * R + 1) * ((2 * R) ^ i * (ball G S X i).card) := Nat.mul_le_mul_left _ h1
        _ = (2 * R) ^ i * ((2 * R + 1) * (ball G S X i).card) := by ring
        _ ≤ (2 * R) ^ i * (2 * R * (ball G S X (i + 1)).card) := Nat.mul_le_mul_left _ h2
        _ = _ := by ring
  have h1 := key _ le_rfl
  have h2 := Nat.pow_le_pow_left (bernoulli (2 * R) Q (by omega)) 20
  rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * R * Q * 20 = 40 * R * Q by ring] at h2
  have h3 : 1 ≤ X.card := hX0.card_pos
  have h4 : (2 * R) ^ (40 * R * Q) * (Q + 1) ^ 20 ≤
      (2 * R) ^ (40 * R * Q) * (ball G S X (40 * R * Q)).card :=
    h2.trans ((Nat.le_mul_of_pos_right _ h3).trans h1)
  have h5 := Nat.le_of_mul_le_mul_left h4 (by positivity)
  have h6 : Q ^ 20 < (Q + 1) ^ 20 := Nat.pow_lt_pow_left (by omega) (by norm_num)
  omega

theorem exists_center {U S : Finset V} {R Q w : ℕ} (hE : Expands G U R) (hS : S ⊆ U)
    (hZ : 2 * R * (U \ S).card ≤ w) (hR : 0 < R) (hU : U.card ≤ Q ^ 20) (hw : 0 < w)
    (hwS : w ≤ S.card) : ∃ x ∈ S, U.card < 2 * w * (ball G S {x} (40 * R * Q)).card := by
  obtain ⟨X, hXS, rfl⟩ := Finset.exists_subset_card_eq hwS
  by_contra hcon
  push Not at hcon
  have h1 := ball_big hE hS hXS hZ hR (Finset.card_pos.1 hw) hU
  have h2 : ball G S X (40 * R * Q) ⊆ X.biUnion (fun x => ball G S {x} (40 * R * Q)) := by
    intro v hv
    obtain ⟨x, hx, h⟩ := mem_ball.1 hv
    exact Finset.mem_biUnion.2 ⟨x, hx, mem_ball.2 ⟨x, by simp, h⟩⟩
  have h3 := (Finset.card_le_card h2).trans Finset.card_biUnion_le
  have h4 : ∑ x ∈ X, 2 * X.card * (ball G S {x} (40 * R * Q)).card ≤ X.card * U.card := by
    rw [← smul_eq_mul (a := X.card) (b := U.card)]
    exact Finset.sum_le_card_nsmul _ _ _ (fun x hx => hcon x (hXS hx))
  rw [← Finset.mul_sum] at h4
  have h5 : 2 * ∑ x ∈ X, (ball G S {x} (40 * R * Q)).card ≤ U.card :=
    Nat.le_of_mul_le_mul_left (by linarith) hw
  omega

theorem ball_split {S : Finset V} {x : V} {s D : ℕ}
    (h : s ≤ (ball G S {x} D).card) : ∃ Y ⊆ S, Y.card = s ∧ ∀ y ∈ Y, Link G Y D x y := by
  classical
  have hex : ∃ i, s ≤ (ball G S {x} i).card := ⟨D, h⟩
  have hiD := Nat.find_min' hex h
  have hi := Nat.find_spec hex
  have hlt : ∀ j < Nat.find hex, (ball G S {x} j).card < s := fun j hj => by
    simpa using Nat.find_min hex hj
  generalize Nat.find hex = i at hiD hi hlt
  have hI : ∃ I ⊆ ball G S {x} i, I.card ≤ s ∧ ∀ y ∈ ball G S {x} i,
      ∃ p : G.Walk x y, p.length ≤ i ∧ ∀ w ∈ p.support, w = y ∨ w ∈ I := by
    have hpre : ∀ y ∈ ball G S {x} i, ∃ p : G.Walk x y, p.length ≤ i ∧
        ∀ w ∈ p.support, w = y ∨ ∃ j < i, w ∈ ball G S {x} j := by
      intro y hy
      obtain ⟨x', hx', p, hp, hps⟩ := mem_ball.1 hy
      obtain rfl := Finset.mem_singleton.1 hx'
      refine ⟨p, hp, fun w hw => or_iff_not_imp_left.2 fun hwy => ?_⟩
      exact ⟨_, (Walk.length_takeUntil_lt_length hw hwy).trans_le hp, mem_ball.2 ⟨x', hx',
        p.takeUntil w hw, le_rfl, fun v hv => hps v (p.support_takeUntil_subset_support hw hv)⟩⟩
    cases i with
    | zero =>
      refine ⟨∅, by simp, by simp, fun y hy => ?_⟩
      obtain ⟨p, hp, h⟩ := hpre y hy
      exact ⟨p, hp, fun w hw => (h w hw).imp_right (by simp)⟩
    | succ i =>
      refine ⟨ball G S {x} i, ball_mono i.le_succ, (hlt i (by omega)).le, fun y hy => ?_⟩
      obtain ⟨p, hp, h⟩ := hpre y hy
      exact ⟨p, hp, fun w hw => (h w hw).imp_right
        fun ⟨j, hj, hwj⟩ => ball_mono (by omega) hwj⟩
  obtain ⟨I, hIB, hIs, hIp⟩ := hI
  obtain ⟨Y, hIY, hYB, hY⟩ := Finset.exists_subsuperset_card_eq hIB hIs hi
  refine ⟨Y, hYB.trans ball_subset, hY, fun y hy => ?_⟩
  obtain ⟨p, hp, h⟩ := hIp y (hYB hy)
  refine ⟨p, hp.trans hiD, fun w hw => ?_⟩
  rcases h w hw with rfl | h
  · exact hy
  · exact hIY h

theorem exists_group {U S : Finset V} {R Q w s : ℕ} (hE : Expands G U R) (hS : S ⊆ U)
    (hZ : 2 * R * (U \ S).card ≤ w) (hR : 0 < R) (hU : U.card ≤ Q ^ 20) (hw : 0 < w)
    (hwS : w ≤ S.card) (hn : 2 * w * s ≤ U.card) :
    ∃ Y ⊆ S, Y.card = s ∧ ∀ y ∈ Y, ∀ z ∈ Y, Link G Y (80 * R * Q) y z := by
  obtain ⟨x, _, h⟩ := exists_center hE hS hZ hR hU hw hwS
  obtain ⟨Y, hYS, hY, hl⟩ := ball_split
    (Nat.le_of_mul_le_mul_left (hn.trans h.le) (by omega : 0 < 2 * w))
  exact ⟨Y, hYS, hY, fun y hy z hz =>
    ((hl y hy).symm.trans (hl z hz)).mono (Finset.Subset.refl _) (by linarith)⟩

theorem exists_meet {U S X Y : Finset V} {R Q : ℕ} (hE : Expands G U R) (hS : S ⊆ U)
    (hR : 0 < R) (hU : U.card ≤ Q ^ 20) (hX : X ⊆ S) (hY : Y ⊆ S)
    (hZX : 2 * R * (U \ S).card ≤ X.card) (hZY : 2 * R * (U \ S).card ≤ Y.card)
    (hX0 : X.Nonempty) (hY0 : Y.Nonempty) :
    ∃ x ∈ X, ∃ y ∈ Y, Link G S (80 * R * Q) x y := by
  have h1 := ball_big hE hS hX hZX hR hX0 hU
  have h2 := ball_big hE hS hY hZY hR hY0 hU
  have h3 : ¬ Disjoint (ball G S X (40 * R * Q)) (ball G S Y (40 * R * Q)) := by
    intro hd
    have h4 := Finset.card_union_of_disjoint hd
    have h5 := Finset.card_le_card (Finset.union_subset (ball_subset (G := G) (S := S) (X := X)
      (d := 40 * R * Q)) (ball_subset (G := G) (S := S) (X := Y) (d := 40 * R * Q)))
    have h6 := Finset.card_le_card hS
    omega
  obtain ⟨v, hvX, hvY⟩ := Finset.not_disjoint_iff.1 h3
  obtain ⟨x, hx, hxv⟩ := mem_ball.1 hvX
  obtain ⟨y, hy, hyv⟩ := mem_ball.1 hvY
  exact ⟨x, hx, y, hy, (hxv.trans hyv.symm).mono (Finset.Subset.refl _) (by linarith)⟩

theorem exists_cut {S X Y : Finset V} {m : ℕ} (h : ∃ x ∈ X, ∃ y ∈ Y, Link G S m x y) :
    ∃ x ∈ X, ∃ y ∈ Y, ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ m ∧ (∀ w ∈ p.support, w ∈ S) ∧
      (∀ w ∈ p.support, w ∈ X → w = x) ∧ (∀ w ∈ p.support, w ∈ Y → w = y) := by
  classical
  have hex : ∃ k, ∃ x ∈ X, ∃ y ∈ Y, Link G S k x y := ⟨m, h⟩
  have hm := Nat.find_min' hex h
  obtain ⟨x, hx, y, hy, p, hp, hpS⟩ := Nat.find_spec hex
  have hq := p.length_bypass_le_length
  have hqS : ∀ w ∈ p.bypass.support, w ∈ S := fun w hw =>
    hpS w (p.support_bypass_subset_support hw)
  refine ⟨x, hx, y, hy, p.bypass, p.bypass_isPath, by omega, hqS, fun w hw hwX => ?_,
    fun w hw hwY => ?_⟩
  · by_contra hne
    have h1 := Walk.length_dropUntil_lt_length hw hne
    exact Nat.find_min hex (lt_of_lt_of_le h1 (hq.trans hp)) ⟨w, hwX, y, hy, _, le_rfl,
      fun v hv => hqS v (p.bypass.support_dropUntil_subset_support hw hv)⟩
  · by_contra hne
    have h1 := Walk.length_takeUntil_lt_length hw hne
    exact Nat.find_min hex (lt_of_lt_of_le h1 (hq.trans hp)) ⟨x, hx, w, hwY, _, le_rfl,
      fun v hv => hqS v (p.bypass.support_takeUntil_subset_support hw hv)⟩

def State (G : SimpleGraph V) (U A : Finset V) (s e t : ℕ) : Prop :=
  ∃ a ∈ A, ∃ (B : Finset V), ∃ b ∈ B, ∃ p : G.Walk a b, p.IsPath ∧ t ≤ p.length ∧
    p.length ≤ t + 2 * e ∧ (∀ w ∈ p.support, w ∈ U) ∧ (∀ w ∈ p.support, w ∈ A → w = a) ∧
    (∀ w ∈ p.support, w ∈ B → w = b) ∧ B ⊆ U ∧ Disjoint A B ∧ B.card = s ∧
    ∀ y ∈ B, ∀ z ∈ B, Link G B e y z

theorem state_start {U A : Finset V} {R Q s z : ℕ} (hE : Expands G U R) (hR : 0 < R)
    (hU : U.card ≤ Q ^ 20) (hA : A ⊆ U) (hA0 : A.Nonempty) (hAz : A.card ≤ z)
    (hs : 2 * R * z ≤ s) (hs0 : 0 < s) (hn : 2 * s * s ≤ U.card) (hzn : z + s ≤ U.card) :
    State G U A s (80 * R * Q) 0 := by
  have hc := Finset.card_sdiff_add_card_eq_card hA
  have hd : U \ (U \ A) = A := Finset.sdiff_sdiff_eq_self hA
  obtain ⟨B, hBS, hB, hBl⟩ := exists_group hE (S := U \ A) Finset.sdiff_subset (w := s) (s := s)
    (by rw [hd]; exact (Nat.mul_le_mul_left _ hAz).trans hs) hR hU hs0 (by omega) hn
  have hBU := hBS.trans Finset.sdiff_subset
  obtain ⟨a, ha, b, hb, p, hp, hpl, hpU, hpA, hpB⟩ := exists_cut
    (exists_meet hE (Finset.Subset.refl U) hR hU hA hBU (by simp) (by simp) hA0
      (Finset.card_pos.1 (by omega)))
  exact ⟨a, ha, B, b, hb, p, hp, Nat.zero_le _, by omega, hpU, hpA, hpB, hBU,
    (Finset.disjoint_sdiff.mono_right hBS), hB, hBl⟩

theorem state_grow {U A : Finset V} {R Q s z t : ℕ} (hE : Expands G U R) (hR : 0 < R)
    (hU : U.card ≤ Q ^ 20) (hA : A ⊆ U) (hAz : A.card + t + 1 ≤ z)
    (hs : 2 * R * z ≤ s) (hs0 : 0 < s) (hn : 2 * s * s ≤ U.card) (hzn : z + s ≤ U.card)
    (h : State G U A s (80 * R * Q) t) : State G U A s (80 * R * Q) (t + 1) := by
  obtain ⟨a, ha, B, b, hb, p, hp, htp, hpt, hpU, hpA, hpB, hBU, hAB, hB, hBl⟩ := h
  by_cases hlt : t + 1 ≤ p.length
  · exact ⟨a, ha, B, b, hb, p, hp, hlt, by omega, hpU, hpA, hpB, hBU, hAB, hB, hBl⟩
  have hpl : p.length = t := by omega
  set Z : Finset V := A ∪ p.support.toFinset with hZ
  have hZU : Z ⊆ U := Finset.union_subset hA (fun w hw => hpU w (by simpa using hw))
  have hZc : Z.card ≤ z := by
    have h1 : Z.card ≤ _ := Finset.card_union_le A p.support.toFinset
    have h2 := p.support.toFinset_card_le
    rw [Walk.length_support] at h2
    omega
  have hc := Finset.card_sdiff_add_card_eq_card hZU
  have hd : U \ (U \ Z) = Z := Finset.sdiff_sdiff_eq_self hZU
  obtain ⟨C, hCS, hC, hCl⟩ := exists_group hE (S := U \ Z) Finset.sdiff_subset (w := s) (s := s)
    (by rw [hd]; exact (Nat.mul_le_mul_left _ hZc).trans hs) hR hU hs0 (by omega) hn
  have hbA : b ∉ A := fun h => Finset.disjoint_left.1 hAB h hb
  have hbZ : b ∈ Z := by simp [hZ]
  set S : Finset V := U \ (Z.erase b) with hSdef
  have hSU : S ⊆ U := Finset.sdiff_subset
  have hdS : U \ S = Z.erase b := Finset.sdiff_sdiff_eq_self ((Finset.erase_subset _ _).trans hZU)
  have hSc : 2 * R * (U \ S).card ≤ s := by
    rw [hdS]
    exact (Nat.mul_le_mul_left _ ((Finset.card_le_card (Finset.erase_subset _ _)).trans hZc)).trans
      hs
  have hBS : B ⊆ S := by
    intro w hw
    refine Finset.mem_sdiff.2 ⟨hBU hw, fun h => ?_⟩
    obtain ⟨hwb, hwZ⟩ := Finset.mem_erase.1 h
    rcases Finset.mem_union.1 hwZ with h | h
    · exact Finset.disjoint_left.1 hAB h hw
    · exact hwb (hpB w (by simpa using h) hw)
  have hCS' : C ⊆ S := hCS.trans (Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
    (Finset.erase_subset _ _))
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_meet hE hSU hR hU hBS hCS' (hB ▸ hSc) (hC ▸ hSc)
    ⟨b, hb⟩ (Finset.card_pos.1 (by omega))
  obtain ⟨b', hb', c, hc', q, hq, hql, hqS, -, hqC⟩ := exists_cut (X := {b}) (Y := C)
    ⟨b, by simp, y, hy, ((hBl b hb x hx).mono hBS le_rfl).trans hxy⟩
  obtain rfl := Finset.mem_singleton.1 hb'
  have hCZ : ∀ w ∈ C, w ∉ Z := fun w hw => (Finset.mem_sdiff.1 (hCS hw)).2
  have hqZ : ∀ w ∈ q.support, w ∈ Z → w = b' := by
    intro w hw hwZ
    by_contra hne
    exact (Finset.mem_sdiff.1 (hqS w hw)).2 (Finset.mem_erase.2 ⟨hne, hwZ⟩)
  have hbc : b' ≠ c := fun h => hCZ c hc' (h ▸ hbZ)
  have hq0 : 0 < q.length := Nat.pos_of_ne_zero fun h => hbc (Walk.eq_of_length_eq_zero h)
  have hqt : ∀ w ∈ q.support.tail, w ∉ Z := by
    intro w hw hwZ
    have hw' := hqZ w (List.mem_of_mem_tail hw) hwZ
    have hnd := hq.support_nodup
    rw [← Walk.cons_tail_support, List.nodup_cons] at hnd
    exact hnd.1 (hw' ▸ hw)
  refine ⟨a, ha, C, c, hc', p.append q, ?_, ?_, ?_, ?_, ?_, ?_, hCS.trans Finset.sdiff_subset,
    ?_, hC, hCl⟩
  · refine Walk.IsPath.mk' ?_
    rw [Walk.support_append]
    refine List.Nodup.append hp.support_nodup hq.support_nodup.tail (fun w hw hw' => ?_)
    exact hqt w hw' (by simp [hZ, hw])
  · rw [Walk.length_append]; omega
  · rw [Walk.length_append]; omega
  · intro w hw
    rcases (Walk.mem_support_append_iff p q).1 hw with h | h
    · exact hpU w h
    · exact hSU (hqS w h)
  · intro w hw hwA
    rcases (Walk.mem_support_append_iff p q).1 hw with h | h
    · exact hpA w h hwA
    · exact absurd (hqZ w h (by simp [hZ, hwA]) ▸ hwA) hbA
  · intro w hw hwC
    rcases (Walk.mem_support_append_iff p q).1 hw with h | h
    · exact absurd (by simp [hZ, h]) (hCZ w hwC)
    · exact hqC w h hwC
  · exact Finset.disjoint_left.2 fun w hw hw' => hCZ w hw' (by simp [hZ, hw])

theorem state_close {U A : Finset V} {R Q s t e : ℕ} (hE : Expands G U R) (hR : 0 < R)
    (hU : U.card ≤ Q ^ 20) (hA : A ⊆ U) (he : e = 80 * R * Q)
    (hAl : ∀ y ∈ A, ∀ z ∈ A, Link G A e y z) (ht : 2 ≤ t)
    (hAs : 2 * R * (t + 2 * e + 1) ≤ A.card) (hs : A.card ≤ s)
    (h : State G U A s e t) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ t ≤ c.length ∧ c.length ≤ t + 5 * e := by
  obtain ⟨a, ha, B, b, hb, p, hp, htp, hpt, hpU, hpA, hpB, hBU, hAB, hB, hBl⟩ := h
  set Z : Finset V := (p.support.toFinset.erase a).erase b with hZ
  have hZp : Z ⊆ p.support.toFinset := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hZU : Z ⊆ U := hZp.trans (fun w hw => hpU w (by simpa using hw))
  have hZc : Z.card ≤ t + 2 * e + 1 := by
    have h1 := Finset.card_le_card hZp
    have h2 := p.support.toFinset_card_le
    rw [Walk.length_support] at h2
    omega
  have hdS : U \ (U \ Z) = Z := Finset.sdiff_sdiff_eq_self hZU
  have hSc : 2 * R * (U \ (U \ Z)).card ≤ A.card := by
    rw [hdS]
    exact (Nat.mul_le_mul_left _ hZc).trans hAs
  have hAS : A ⊆ U \ Z := by
    intro w hw
    refine Finset.mem_sdiff.2 ⟨hA hw, fun h => ?_⟩
    have h1 := Finset.mem_erase.1 (Finset.mem_erase.1 h).2
    exact h1.1 (hpA w (by simpa using h1.2) hw)
  have hBS : B ⊆ U \ Z := by
    intro w hw
    refine Finset.mem_sdiff.2 ⟨hBU hw, fun h => ?_⟩
    exact (Finset.mem_erase.1 h).1 (hpB w (by simpa using hZp h) hw)
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_meet hE Finset.sdiff_subset hR hU hAS hBS hSc
    (hSc.trans (hB ▸ hs)) ⟨a, ha⟩ ⟨b, hb⟩
  rw [← he] at hxy
  obtain ⟨b', hb', a', ha', q, hq, hql, hqS, -, -⟩ := exists_cut (X := {b}) (Y := {a})
    ⟨b, by simp, a, by simp, (((hAl a ha x hx).mono hAS le_rfl).trans hxy |>.trans
      ((hBl y hy b hb).mono hBS le_rfl)).symm⟩
  obtain rfl := Finset.mem_singleton.1 hb'
  obtain rfl := Finset.mem_singleton.1 ha'
  refine ⟨a', p.append q, hp.isCycle_append hq (fun w hw hw' => ?_) (Or.inl (by omega)), ?_, ?_⟩
  · have hnp := hp.support_nodup
    have hnq := hq.support_nodup
    rw [← Walk.cons_tail_support, List.nodup_cons] at hnp hnq
    have h1 : w ≠ a' := fun h => hnp.1 (h ▸ hw)
    have h2 : w ≠ b' := fun h => hnq.1 (h ▸ hw')
    refine (Finset.mem_sdiff.1 (hqS w (List.mem_of_mem_tail hw'))).2 ?_
    simp [hZ, h1, h2, List.mem_of_mem_tail hw]
  · rw [Walk.length_append]; omega
  · rw [Walk.length_append]; omega

theorem cycle_of_expands {U : Finset V} {R Q t e a s : ℕ} (hE : Expands G U R) (hR : 0 < R)
    (hU : U.card ≤ Q ^ 20) (ht : 2 ≤ t) (he : e = 80 * R * Q)
    (ha : a = 2 * R * (t + 2 * e + 1)) (hs : s = 2 * R * (a + t + 2 * e + 1))
    (hn : 2 * s * s ≤ U.card) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ t ≤ c.length ∧ c.length ≤ t + 5 * e := by
  have ha0 : 0 < a := by rw [ha]; positivity
  have hz : 2 * (a + t + 2 * e + 1) ≤ s := by
    rw [hs]
    exact Nat.mul_le_mul_right _ (by omega)
  have hsn : 2 * s ≤ U.card := by nlinarith
  obtain ⟨A, hA, hAc, hAl⟩ := exists_group hE (Finset.Subset.refl U) (w := s) (s := a) (Q := Q)
    (by simp) hR hU (by omega) (by omega) (by nlinarith)
  rw [← he] at hAl
  have hst : ∀ i ≤ t, State G U A s e i := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [he]
      exact state_start hE hR hU hA (Finset.card_pos.1 (by omega)) (z := a + t + 2 * e + 1)
        (by omega) hs.ge (by omega) hn (by omega)
    | succ i ih =>
      intro hi
      have := ih (by omega)
      rw [he] at this ⊢
      exact state_grow hE hR hU hA (z := a + t + 2 * e + 1) (by omega) hs.ge (by omega) hn
        (by omega) this
  exact state_close hE hR hU hA he hAl ht (by rw [hAc, ha]) (by omega) (hst t le_rfl)

end Links

section Expander

variable {V : Type u}

def inside (G : SimpleGraph V) (U : Finset V) : Set (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ U}

theorem inside_split [Finite V] [DecidableEq V] (G : SimpleGraph V) {U X N : Finset V}
    (h : ∀ x ∈ X, ∀ y ∈ U, G.Adj x y → y ∈ X ∨ y ∈ N) :
    (inside G U).ncard ≤ (inside G (X ∪ N)).ncard + (inside G (U \ X)).ncard := by
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    rintro ⟨hxy, hU⟩
    rw [mem_edgeSet] at hxy
    have hx := hU x (by simp)
    have hy := hU y (by simp)
    have h1 := fun hX => h x hX y hy hxy
    have h2 := fun hX => h y hX x hx hxy.symm
    simp only [inside, Set.mem_union, Set.mem_ofPred_eq, mem_edgeSet, hxy, true_and, Sym2.mem_iff,
      forall_eq_or_imp, forall_eq, Finset.mem_union, Finset.mem_sdiff, hx, hy]
    tauto

theorem cycle_of_inside [Finite V] (G : SimpleGraph V) {U : Finset V} (hU : U.Nonempty)
    (h : U.card ≤ (inside G U).ncard) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length ≤ U.card := by
  classical
  have hne : Nonempty U := hU.to_subtype
  have h1 : inside G U = Sym2.map (Subtype.val : U → V) '' (G.induce (U : Set V)).edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · rintro ⟨hxy, hU⟩
        exact ⟨s(⟨x, hU x (by simp)⟩, ⟨y, hU y (by simp)⟩), by simpa using hxy, by simp⟩
      · rintro ⟨e, he, hxy⟩
        induction e using Sym2.ind with
        | _ a b =>
          rw [← hxy]
          refine ⟨by simpa using he, ?_⟩
          simp
  rw [h1, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)] at h
  by_cases hac : (G.induce (U : Set V)).IsAcyclic
  · exfalso
    obtain ⟨F, hF, -, hFa, hFr⟩ :=
      (⊤ : SimpleGraph U).exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic le_top hac
    have hFc : F.Connected := by
      refine ⟨fun x y => ?_⟩
      rw [hFr]
      exact connected_top.preconnected x y
    have h2 := (IsTree.mk hFc hFa).card_edgeFinset
    have h3 := Set.ncard_le_ncard (edgeSet_mono hF) (Set.toFinite _)
    have h4 : Fintype.card U = U.card := Fintype.card_coe U
    rw [← Set.ncard_coe_finset, coe_edgeFinset] at h2
    omega
  · simp only [IsAcyclic, not_forall, not_not] at hac
    obtain ⟨v, c, hc⟩ := hac
    refine ⟨_, c.map (Embedding.induce (U : Set V)).toHom,
      hc.map (Embedding.induce (G := G) (U : Set V)).injective, ?_⟩
    rw [Walk.length_map]
    have h2 := hc.support_nodup.length_le_card
    rw [List.length_tail, Walk.length_support] at h2
    simpa using h2

theorem rpow_gain {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (x + y) ^ (19 / 20 : ℝ) + x ^ (19 / 20 : ℝ) / 20 ≤ x ^ (19 / 20 : ℝ) + y ^ (19 / 20 : ℝ) := by
  have hy : 0 < y := hx.trans_le hxy
  have h0 : 0 ≤ x / y := by positivity
  have h1 : (1 + x / y) ^ (19 / 20 : ℝ) ≤ 1 + 19 / 20 * (x / y) :=
    rpow_one_add_le_one_add_mul_self (by linarith) (by norm_num) (by norm_num)
  have h2 : x + y = y * (1 + x / y) := by field_simp; ring
  have h3 : y ^ (19 / 20 : ℝ) * (x / y) ≤ x ^ (19 / 20 : ℝ) := by
    have h4 : y ^ (-(1 / 20) : ℝ) ≤ x ^ (-(1 / 20) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num)
    have h5 : ∀ z : ℝ, 0 < z → z ^ (19 / 20 : ℝ) = z * z ^ (-(1 / 20) : ℝ) := fun z hz => by
      rw [show (19 / 20 : ℝ) = 1 + -(1 / 20) by norm_num, Real.rpow_add hz, Real.rpow_one]
    rw [h5 y hy, h5 x hx]
    calc y * y ^ (-(1 / 20) : ℝ) * (x / y) = x * y ^ (-(1 / 20) : ℝ) := by field_simp
      _ ≤ _ := by gcongr
  rw [h2, Real.mul_rpow hy.le (by positivity)]
  have h6 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hy.le (19 / 20 : ℝ))
  linarith

theorem rpow_large {x Q : ℕ} (hx : 0 < x) (h : x ≤ Q ^ 20) :
    (x : ℝ) ≤ Q * (x : ℝ) ^ (19 / 20 : ℝ) := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have h1 : (x : ℝ) ^ (1 / 20 : ℝ) ≤ Q := by
    have h2 : (x : ℝ) ≤ (Q : ℝ) ^ (20 : ℕ) := by exact_mod_cast h
    calc (x : ℝ) ^ (1 / 20 : ℝ) ≤ ((Q : ℝ) ^ (20 : ℕ)) ^ (1 / 20 : ℝ) := by gcongr
      _ = Q := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
  calc (x : ℝ) = (x : ℝ) ^ (1 / 20 : ℝ) * (x : ℝ) ^ (19 / 20 : ℝ) := by
        rw [← Real.rpow_add hx']; norm_num
    _ ≤ _ := by gcongr

theorem exists_expander [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V) {ε : ℝ}
    (hε : 0 < ε) (h : (1 + ε) * Fintype.card V ≤ G.edgeSet.ncard) :
    ∃ U : Finset V, U.Nonempty ∧ U.card ≤ (inside G U).ncard ∧ ∀ K Q : ℕ,
      20 * (1 + ε) ≤ ε * K → U.card ≤ Q ^ 20 → Expands G U (K * Q) := by
  set f : ℕ → ℝ := fun m => (1 + ε) * m - ε * (m : ℝ) ^ (19 / 20 : ℝ) with hf
  have hex : ∃ m, ∃ U : Finset V, U.card = m ∧ U.Nonempty ∧ f m ≤ (inside G U).ncard := by
    refine ⟨_, Finset.univ, rfl, Finset.univ_nonempty, ?_⟩
    have h1 : inside G Finset.univ = G.edgeSet := by ext e; simp [inside]
    have h2 : 0 ≤ ε * ((Finset.univ : Finset V).card : ℝ) ^ (19 / 20 : ℝ) := by positivity
    rw [h1, hf]
    simp only [Finset.card_univ] at h2 ⊢
    linarith
  obtain ⟨U, hUc, hU0, hUf⟩ := Nat.find_spec hex
  have hmin : ∀ W : Finset V, W.Nonempty → W.card < U.card →
      ((inside G W).ncard : ℝ) < f W.card := by
    intro W hW hlt
    by_contra hcon
    exact Nat.find_min hex (hUc ▸ hlt) ⟨W, rfl, hW, not_lt.1 hcon⟩
  rw [← hUc] at hUf
  refine ⟨U, hU0, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ U.card := by exact_mod_cast hU0.card_pos
    have h2 : (U.card : ℝ) ^ (19 / 20 : ℝ) ≤ U.card := by
      calc (U.card : ℝ) ^ (19 / 20 : ℝ) ≤ (U.card : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        _ = _ := Real.rpow_one _
    have h3 : (U.card : ℝ) ≤ (inside G U).ncard := by
      refine le_trans ?_ hUf
      simp only [hf]
      nlinarith
    exact_mod_cast h3
  · intro K Q hK hQ X hXU hX N hN
    rcases X.eq_empty_or_nonempty with rfl | hX0
    · simp
    have hx0 := hX0.card_pos
    have hK0 : 1 ≤ K := by
      rcases Nat.eq_zero_or_pos K with rfl | h
      · push_cast at hK
        nlinarith
      · exact h
    have hQ0 : 1 ≤ Q := by
      rcases Nat.eq_zero_or_pos Q with rfl | h
      · have := hU0.card_pos
        rw [zero_pow (by norm_num)] at hQ
        omega
      · exact h
    have hKQ : 1 ≤ K * Q := Nat.mul_pos hK0 hQ0
    have hun := Finset.card_union_le X (N ∩ U)
    have hNU : (N ∩ U).card ≤ N.card := Finset.card_le_card Finset.inter_subset_left
    have hWU : X ∪ N ∩ U ⊆ U := Finset.union_subset hXU Finset.inter_subset_right
    by_cases hW : (X ∪ N ∩ U).card < U.card
    · have h1 := hmin _ (hX0.mono Finset.subset_union_left) hW
      have hd := Finset.card_sdiff_add_card_eq_card hXU
      have h2 := hmin (U \ X) (Finset.card_pos.1 (by omega)) (by omega)
      have h3 := inside_split G (U := U) (X := X) (N := N ∩ U) (fun x hx y hy hxy =>
        (hN x hx y hy hxy).imp_right fun h => Finset.mem_inter.2 ⟨h, hy⟩)
      have h3' : ((inside G U).ncard : ℝ) ≤ (inside G (X ∪ N ∩ U)).ncard +
          (inside G (U \ X)).ncard := by exact_mod_cast h3
      have hun' : ((X ∪ N ∩ U).card : ℝ) ≤ X.card + N.card := by exact_mod_cast hun.trans (by omega)
      have hd' : ((U \ X).card : ℝ) + X.card = U.card := by exact_mod_cast hd
      have hx0' : (0 : ℝ) < X.card := by exact_mod_cast hx0
      have hxd : (X.card : ℝ) ≤ (U \ X).card := by
        have : X.card ≤ (U \ X).card := by omega
        exact_mod_cast this
      have h4 := rpow_gain hx0' hxd
      rw [add_comm (X.card : ℝ), hd'] at h4
      have h5 : (X.card : ℝ) ^ (19 / 20 : ℝ) ≤ ((X ∪ N ∩ U).card : ℝ) ^ (19 / 20 : ℝ) := by
        have : X.card ≤ (X ∪ N ∩ U).card := Finset.card_le_card Finset.subset_union_left
        gcongr
      have h6 := rpow_large hx0 ((by omega : X.card ≤ U.card).trans hQ)
      simp only [hf] at h1 h2 hUf
      have h7 : ε * ((X.card : ℝ) ^ (19 / 20 : ℝ) / 20) ≤ (1 + ε) * N.card := by nlinarith
      have h8 : ε * X.card ≤ ε * (K * Q * N.card) := by
        calc ε * X.card ≤ ε * (Q * (X.card : ℝ) ^ (19 / 20 : ℝ)) := by gcongr
          _ = 20 * Q * (ε * ((X.card : ℝ) ^ (19 / 20 : ℝ) / 20)) := by ring
          _ ≤ 20 * Q * ((1 + ε) * N.card) := by gcongr
          _ = (20 * (1 + ε)) * (Q * N.card) := by ring
          _ ≤ (ε * K) * (Q * N.card) := by gcongr
          _ = _ := by ring
      have h9 := le_of_mul_le_mul_left h8 hε
      exact_mod_cast h9
    · have : X.card ≤ N.card := by omega
      exact this.trans (Nat.le_mul_of_pos_left _ hKQ)

end Expander

theorem sizes {K n : ℕ} (hK : 1 ≤ K) (hn : (400 * K) ^ 20 < n) :
    ∃ Q k : ℕ, 0 < Q ∧ n ≤ Q ^ 20 ∧ 5 * (80 * (K * Q) * Q) ≤ 2 ^ k ∧ 2 ≤ 4 ^ k ∧
      2 * (2 * (K * Q) * (2 * (K * Q) * (4 ^ k + 2 * (80 * (K * Q) * Q) + 1) + 4 ^ k +
        2 * (80 * (K * Q) * Q) + 1)) * (2 * (K * Q) * (2 * (K * Q) *
        (4 ^ k + 2 * (80 * (K * Q) * Q) + 1) + 4 ^ k + 2 * (80 * (K * Q) * Q) + 1)) ≤ n := by
  have hex : ∃ q, n ≤ q ^ 20 := ⟨n, Nat.le_self_pow (by norm_num) n⟩
  have hQ := Nat.find_spec hex
  have hlt : ∀ q < Nat.find hex, q ^ 20 < n := fun q hq => not_le.1 (Nat.find_min hex hq)
  generalize Nat.find hex = Q at hQ hlt
  have hKQ : 400 * K < Q := lt_of_pow_lt_pow_left₀ 20 (Nat.zero_le _) (hn.trans_le hQ)
  obtain ⟨P, rfl⟩ : ∃ P, Q = P + 1 := ⟨Q - 1, by omega⟩
  have hP := hlt P (by omega)
  set Q := P + 1 with hQP
  have hk1 := Nat.pow_log_le_self 2 (show Q ^ 3 ≠ 0 by positivity)
  have hk2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (Q ^ 3)
  set k := Nat.log 2 (Q ^ 3) + 1 with hk
  have hk3 : 2 ^ k ≤ 2 * Q ^ 3 := by rw [hk, pow_succ]; omega
  have h4 : (4 : ℕ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have h4k : 4 ^ k ≤ 4 * Q ^ 6 := by
    rw [h4]
    calc 2 ^ k * 2 ^ k ≤ (2 * Q ^ 3) * (2 * Q ^ 3) := Nat.mul_le_mul hk3 hk3
      _ = _ := by ring
  have he : 5 * (80 * (K * Q) * Q) ≤ Q ^ 3 := by
    calc 5 * (80 * (K * Q) * Q) = (400 * K) * Q ^ 2 := by ring
      _ ≤ Q * Q ^ 2 := Nat.mul_le_mul_right _ hKQ.le
      _ = _ := by ring
  have hQ1 : 1 ≤ Q := by omega
  have hz : 4 ^ k + 2 * (80 * (K * Q) * Q) + 1 ≤ 5 * Q ^ 6 := by
    have h1 : Q ^ 3 * 2 ≤ Q ^ 3 * Q ^ 3 := Nat.mul_le_mul_left _ (by nlinarith [Nat.one_le_pow 2 Q hQ1])
    have h2 : 1 ≤ Q ^ 3 := Nat.one_le_pow _ _ hQ1
    have h3 : Q ^ 3 * Q ^ 3 = Q ^ 6 := by ring
    omega
  refine ⟨Q, k, hQ1, hQ, he.trans hk2.le, ?_, ?_⟩
  · calc 2 ≤ 4 ^ 1 := by norm_num
      _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  · generalize 80 * (K * Q) * Q = e at hz
    have ha : 2 * (K * Q) * (4 ^ k + 2 * e + 1) ≤ 10 * K * Q ^ 7 := by
      calc 2 * (K * Q) * (4 ^ k + 2 * e + 1) ≤ 2 * (K * Q) * (5 * Q ^ 6) :=
            Nat.mul_le_mul_left _ hz
        _ = _ := by ring
    have hb : 5 * Q ^ 6 ≤ 5 * K * Q ^ 7 := by
      calc 5 * Q ^ 6 = 5 * 1 * (Q ^ 6 * 1) := by ring
        _ ≤ 5 * K * (Q ^ 6 * Q) := by gcongr
        _ = _ := by ring
    have hs : 2 * (K * Q) * (2 * (K * Q) * (4 ^ k + 2 * e + 1) + 4 ^ k + 2 * e + 1) ≤
        30 * K ^ 2 * Q ^ 8 := by
      calc _ ≤ 2 * (K * Q) * (15 * K * Q ^ 7) := Nat.mul_le_mul_left _ (by linarith)
        _ = _ := by ring
    have hQP2 : Q ≤ 2 * P := by omega
    have h1 : 2 ^ 20 * (2 * (30 * K ^ 2 * Q ^ 8) * (30 * K ^ 2 * Q ^ 8)) ≤ 2 ^ 20 * P ^ 20 := by
      calc 2 ^ 20 * (2 * (30 * K ^ 2 * Q ^ 8) * (30 * K ^ 2 * Q ^ 8))
          = (2 ^ 20 * 1800) * K ^ 4 * Q ^ 16 := by ring
        _ ≤ 400 ^ 4 * K ^ 4 * Q ^ 16 := by gcongr; norm_num
        _ = (400 * K) ^ 4 * Q ^ 16 := by ring
        _ ≤ Q ^ 4 * Q ^ 16 := by gcongr
        _ = Q ^ 20 := by ring
        _ ≤ (2 * P) ^ 20 := by gcongr
        _ = _ := by ring
    have h2 := Nat.le_of_mul_le_mul_left h1 (by norm_num)
    calc _ ≤ 2 * (30 * K ^ 2 * Q ^ 8) * (30 * K ^ 2 * Q ^ 8) := by gcongr
      _ ≤ P ^ 20 := h2
      _ ≤ n := hP.le

theorem lengths_count {x : ℕ} (hx : 1 ≤ x) :
    ((lengths ∩ Set.Icc 1 x).ncard : ℝ) ≤ 3 * √x := by
  classical
  have h1 : lengths ∩ Set.Icc 1 x ⊆ ((Finset.range (Nat.log 4 x + 1)).biUnion
      (fun k => Finset.Icc (4 ^ k) (4 ^ k + 2 ^ k)) : Finset ℕ) := by
    rintro m ⟨⟨k, hk1, hk2⟩, hm⟩
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_Icc]
    exact ⟨k, by simpa using Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num)
      (hk1.trans hm.2)), hk1, hk2⟩
  have h2 := (Set.ncard_le_ncard h1 (Finset.finite_toSet _))
  rw [Set.ncard_coe_finset] at h2
  have h3 : ∀ j : ℕ, ∑ k ∈ Finset.range (j + 1), (2 ^ k + 1) + 1 ≤ 2 * 2 ^ j + (j + 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have h4 := h3 (Nat.log 4 x)
  have h5 := (Finset.card_biUnion_le (s := Finset.range (Nat.log 4 x + 1))
    (t := fun k => Finset.Icc (4 ^ k) (4 ^ k + 2 ^ k)))
  have h6 : ∀ k, (Finset.Icc (4 ^ k) (4 ^ k + 2 ^ k)).card = 2 ^ k + 1 := fun k => by
    rw [Nat.card_Icc, Nat.add_assoc, Nat.add_sub_cancel_left]
  simp only [h6] at h5
  have h7 : Nat.log 4 x < 2 ^ Nat.log 4 x := Nat.lt_two_pow_self
  have h8 : (lengths ∩ Set.Icc 1 x).ncard ≤ 3 * 2 ^ Nat.log 4 x := by omega
  have h9 : ((2 : ℝ) ^ Nat.log 4 x) ≤ √x := by
    refine Real.le_sqrt_of_sq_le ?_
    have h10 := Nat.pow_log_le_self 4 (show x ≠ 0 by omega)
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
    exact_mod_cast h10
  calc ((lengths ∩ Set.Icc 1 x).ncard : ℝ) ≤ 3 * 2 ^ Nat.log 4 x := by exact_mod_cast h8
    _ ≤ _ := by gcongr

theorem lengths_works {c : ℝ} (hc : 2 < c) : ∃ M : ℕ, ∀ (V : Type u) [Fintype V] [Nonempty V]
    (G : SimpleGraph V), c ≤ avgDegree G → HasCycleIn (lengths ∪ Set.Iic M) G := by
  obtain ⟨K, hK⟩ := exists_nat_ge (20 * (1 + (c - 2) / 2) / ((c - 2) / 2))
  have hε : 0 < (c - 2) / 2 := by linarith
  rw [div_le_iff₀ hε, mul_comm (K : ℝ)] at hK
  have hK1 : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with rfl | h
    · push_cast at hK
      linarith
    · exact h
  refine ⟨(400 * K) ^ 20, fun V _ _ G hG => ?_⟩
  classical
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold avgDegree at hG
  rw [le_div_iff₀ hV] at hG
  obtain ⟨U, hU0, hUe, hUx⟩ := exists_expander G hε (by linarith)
  by_cases hn : U.card ≤ (400 * K) ^ 20
  · obtain ⟨v, p, hp, hl⟩ := cycle_of_inside G hU0 hUe
    exact ⟨v, p, hp, Or.inr (hl.trans hn)⟩
  · obtain ⟨Q, k, hQ0, hQ, hk, hk2, hs⟩ := sizes hK1 (not_le.1 hn)
    obtain ⟨v, p, hp, h1, h2⟩ := cycle_of_expands (hUx K Q hK hQ) (Nat.mul_pos hK1 hQ0) hQ hk2
      rfl rfl rfl hs
    exact ⟨v, p, hp, Or.inl ⟨k, h1, h2.trans (Nat.add_le_add_left hk _)⟩⟩

theorem lengths_density (M : ℕ) : DensityZero (lengths ∪ Set.Iic M) := by
  have h1 : Tendsto (fun x : ℕ => 3 * (√(x : ℝ))⁻¹ + (M : ℝ) / x) atTop (nhds 0) := by
    have h2 : Tendsto (fun x : ℕ => (√(x : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using (h2.const_mul 3).add (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun x => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have h3 : (lengths ∪ Set.Iic M) ∩ Set.Icc 1 x ⊆ (lengths ∩ Set.Icc 1 x) ∪ Set.Icc 1 M := by
    rintro m ⟨h | h, hm⟩
    · exact Or.inl ⟨h, hm⟩
    · exact Or.inr ⟨hm.1, h⟩
  have h4 := (Set.ncard_le_ncard h3 ((Set.finite_Icc 1 x).inter_of_right _ |>.union
    (Set.finite_Icc 1 M))).trans (Set.ncard_union_le _ _)
  have h5 : (Set.Icc 1 M).ncard = M := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
  rw [h5] at h4
  have h6 : (((lengths ∪ Set.Iic M) ∩ Set.Icc 1 x).ncard : ℝ) ≤ 3 * √x + M := by
    have : (((lengths ∪ Set.Iic M) ∩ Set.Icc 1 x).ncard : ℝ) ≤
      (lengths ∩ Set.Icc 1 x).ncard + M := by exact_mod_cast h4
    linarith [lengths_count hx]
  rw [div_le_iff₀ hx']
  refine h6.trans (le_of_eq ?_)
  have h7 : √(x : ℝ) * √x = x := Real.mul_self_sqrt hx'.le
  have h8 : (√(x : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hx').ne'
  field_simp
  nlinarith

theorem exists_not_mem {A : Set ℕ} (hA : DensityZero A) (N : ℕ) : ∃ n, N ≤ n ∧ n ∉ A := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx, hxN⟩ := ((hA.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    (eventually_ge_atTop (2 * N + 2))).exists
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  rw [div_lt_iff₀ hx0] at hx
  have h1 : Set.Icc (N + 1) x ⊆ A ∩ Set.Icc 1 x := fun m hm =>
    ⟨hcon m (by have := hm.1; omega), by have := hm.1; omega, hm.2⟩
  have h2 := Set.ncard_le_ncard h1 ((Set.finite_Icc 1 x).inter_of_right _)
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at h2
  have h3 : x ≤ 2 * (A ∩ Set.Icc 1 x).ncard := by omega
  have h4 : (x : ℝ) ≤ 2 * (A ∩ Set.Icc 1 x).ncard := by exact_mod_cast h3
  linarith

theorem cycleGraph_length {n : ℕ} {v : Fin (n + 3)} {p : (cycleGraph (n + 3)).Walk v v}
    (hp : p.IsCycle) : p.length = n + 3 := by
  classical
  have h1 := hp.support_nodup.length_le_card
  rw [List.length_tail, Walk.length_support, Fintype.card_fin] at h1
  have hstep : ∀ w ∈ p.support, w + 1 ∈ p.support := by
    intro w hw
    have h2 := hp.ncard_neighborSet_toSubgraph_eq_two hw
    have h3 : p.toSubgraph.neighborSet w ⊆ {w - 1, w + 1} := by
      rw [← cycleGraph_neighborSet]
      exact p.toSubgraph.neighborSet_subset w
    have h4 : p.toSubgraph.neighborSet w = {w - 1, w + 1} :=
      Set.eq_of_subset_of_ncard_le h3 (by rw [h2]; exact (Set.ncard_insert_le _ _).trans (by simp)) (Set.toFinite _)
    have h5 : w + 1 ∈ p.toSubgraph.neighborSet w := by rw [h4]; simp
    exact p.mem_verts_toSubgraph.1 (p.toSubgraph.edge_vert h5.symm)
  have hall : ∀ d : Fin (n + 3), v + d ∈ p.support := by
    intro d
    induction d using Fin.induction with
    | zero => simp
    | succ i ih =>
      have := hstep _ ih
      rwa [add_assoc, Fin.coeSucc_eq_succ] at this
  have huniv : p.support.toFinset = Finset.univ := by
    refine Finset.eq_univ_of_forall fun w => ?_
    have := hall (w - v)
    rw [add_sub_cancel] at this
    simpa using this
  have h6 : p.support.tail.toFinset = p.support.toFinset := by
    ext w
    simp only [List.mem_toFinset]
    refine ⟨List.mem_of_mem_tail, fun hw => ?_⟩
    rcases (Walk.mem_support_iff p).1 hw with rfl | h
    · exact Walk.end_mem_tail_support hp.not_nil
    · exact h
  have h7 := p.support.tail.toFinset_card_le
  rw [h6, huniv, Finset.card_univ, Fintype.card_fin, List.length_tail, Walk.length_support] at h7
  omega

theorem avgDegree_cycleGraph (n : ℕ) : avgDegree (cycleGraph (n + 3)) = 2 := by
  classical
  have h1 := (cycleGraph (n + 3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h1
  have h2 : (cycleGraph (n + 3)).edgeSet.ncard = n + 3 := by
    rw [Set.ncard_eq_toFinset_card']
    change (cycleGraph (n + 3)).edgeFinset.card = _
    omega
  unfold avgDegree
  rw [h2, Fintype.card_fin]
  field_simp

theorem no_cycle_at_two {A : Set ℕ} (hA : DensityZero A) (N : ℕ) :
    ∃ n, N ≤ n ∧ ∃ G : SimpleGraph (Fin n), avgDegree G = 2 ∧ ¬ HasCycleIn A G := by
  obtain ⟨n, hn, hnA⟩ := exists_not_mem hA (N + 3)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  refine ⟨m + 3, by omega, cycleGraph (m + 3), avgDegree_cycleGraph m, ?_⟩
  rintro ⟨v, p, hp, hpA⟩
  exact hnA (cycleGraph_length hp ▸ hpA)

theorem lift_graph {n : ℕ} (G : SimpleGraph (Fin n)) (A : Set ℕ) :
    ∃ H : SimpleGraph (ULift.{u} (Fin n)), avgDegree H = avgDegree G ∧
      (HasCycleIn A H → HasCycleIn A G) := by
  let e : G.comap (Equiv.ulift.{u} : ULift.{u} (Fin n) ≃ Fin n) ≃g G := Iso.comap Equiv.ulift G
  refine ⟨G.comap (Equiv.ulift.{u} : ULift.{u} (Fin n) ≃ Fin n), ?_, ?_⟩
  · have h1 := Nat.card_congr e.mapEdgeSet
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h1
    unfold avgDegree
    rw [h1, Fintype.card_ulift]
  · rintro ⟨v, p, hp, hpA⟩
    exact ⟨_, p.map e.toHom, hp.map e.injective, by simpa using hpA⟩

theorem average_degree_two :
    ((∀ x : ℕ, 1 ≤ x → ((lengths ∩ Set.Icc 1 x).ncard : ℝ) ≤ 3 * √x) ∧
      ∀ c : ℝ, 2 < c → ∃ M : ℕ, ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
        c ≤ avgDegree G → HasCycleIn (lengths ∪ Set.Iic M) G) ∧
    (∀ c : ℝ, (∃ A : Set ℕ, DensityZero A ∧
      ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
        c ≤ avgDegree G → HasCycleIn A G) ↔ 2 < c) ∧
    (∀ c : ℝ, c ≤ 2 → ∀ A : Set ℕ, DensityZero A → ∀ N : ℕ, ∃ n, N ≤ n ∧
      ∃ G : SimpleGraph (Fin n), c ≤ avgDegree G ∧ ¬ HasCycleIn A G) := by
  refine ⟨⟨fun x hx => lengths_count hx, fun c hc => lengths_works hc⟩,
    fun c => ⟨?_, fun hc => ?_⟩, fun c hc A hA N => ?_⟩
  · rintro ⟨A, hA, h⟩
    by_contra hc
    obtain ⟨n, hn, G, hG, hGA⟩ := no_cycle_at_two hA 1
    obtain ⟨H, hH, hHA⟩ := lift_graph.{u} G A
    have : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0, by omega⟩⟩⟩
    exact hGA (hHA (h _ H (by rw [hH, hG]; linarith)))
  · obtain ⟨M, hM⟩ := lengths_works.{u} hc
    exact ⟨_, lengths_density M, hM⟩
  · obtain ⟨n, hn, G, hG, hGA⟩ := no_cycle_at_two hA N
    exact ⟨n, hn, G, by rw [hG]; exact hc, hGA⟩

end Erdos72.AverageDegreeTwo
