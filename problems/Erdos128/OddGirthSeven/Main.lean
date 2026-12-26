import Mathlib

universe u

namespace Erdos128.OddGirthSeven

open Finset

section Form

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def form (f g : V → ℝ) : ℝ :=
  ∑ x, ∑ y, if G.Adj x y then f x * g y else 0

def ind (A : Finset V) : V → ℝ := fun x => if x ∈ A then 1 else 0

lemma form_comm (f g : V → ℝ) : form G f g = form G g f := by
  unfold form
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [G.adj_comm y x, mul_comm]

lemma form_add_left (f g h : V → ℝ) : form G (f + g) h = form G f h + form G g h := by
  simp only [form, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp [add_mul]

lemma form_smul_left (c : ℝ) (f h : V → ℝ) : form G (c • f) h = c * form G f h := by
  simp only [form, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp [mul_assoc]

lemma form_sub_left (f g h : V → ℝ) : form G (f - g) h = form G f h - form G g h := by
  have : f - g = f + (-1 : ℝ) • g := by
    ext x
    simp [sub_eq_add_neg]
  rw [this, form_add_left, form_smul_left]
  ring

lemma form_add_right (f g h : V → ℝ) : form G h (f + g) = form G h f + form G h g := by
  rw [form_comm, form_add_left, form_comm G f, form_comm G g]

lemma form_smul_right (c : ℝ) (f h : V → ℝ) : form G h (c • f) = c * form G h f := by
  rw [form_comm, form_smul_left, form_comm G f]

lemma form_sub_right (f g h : V → ℝ) : form G h (f - g) = form G h f - form G h g := by
  rw [form_comm, form_sub_left, form_comm G f, form_comm G g]

lemma form_nonneg {f g : V → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) : 0 ≤ form G f g := by
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact mul_nonneg (hf x) (hg y)
  · exact le_rfl

lemma form_mono {f g : V → ℝ} (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) :
    form G f f ≤ form G g g := by
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  split_ifs
  · exact mul_le_mul (hfg x) (hfg y) (hf y) ((hf x).trans (hfg x))
  · exact le_rfl

lemma form_eq_zero {f g : V → ℝ} (h : ∀ x y, G.Adj x y → f x = 0 ∨ g y = 0) :
    form G f g = 0 := by
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  split_ifs with hxy
  · rcases h x y hxy with h | h <;> simp [h]
  · rfl

lemma ind_nonneg (A : Finset V) (x : V) : 0 ≤ ind A x := by
  unfold ind
  split_ifs <;> norm_num

lemma ind_le_one (A : Finset V) (x : V) : ind A x ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

lemma sum_ind (A : Finset V) : ∑ x, ind A x = (#A : ℝ) := by
  simp [ind]

lemma form_ind_right (f : V → ℝ) (U : Finset V) :
    form G f (ind U) = ∑ x, f x * (#(U.filter (G.Adj x)) : ℝ) := by
  unfold form
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (#(U.filter (G.Adj x)) : ℝ) = ∑ y, if y ∈ U ∧ G.Adj x y then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
    congr 2
    ext y
    simp
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h1 : G.Adj x y <;> by_cases h2 : y ∈ U <;> simp [ind, h1, h2]

lemma form_ind_zero {A B : Finset V} (h : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
    form G (ind A) (ind B) = 0 := by
  refine form_eq_zero G fun x y hxy => ?_
  by_cases hx : x ∈ A
  · right
    have : y ∉ B := fun hy => h x hx y hy hxy
    simp [ind, this]
  · left
    simp [ind, hx]

lemma form_single (i j : V) :
    form G (ind {i}) (ind {j}) = if G.Adj i j then 1 else 0 := by
  rw [form_ind_right, Finset.sum_eq_single i]
  · by_cases h : G.Adj i j <;> simp [ind, Finset.filter_singleton, h]
  · intro b _ hb
    simp [ind, hb]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma sum_deg (C : Finset V) :
    ∑ w ∈ C, (#(C.filter (G.Adj w)) : ℝ) = form G (ind C) (ind C) := by
  rw [form_ind_right]
  simp [ind]

lemma sum_nbr (C : Finset V) :
    ∑ w ∈ C, form G (ind (C.filter (G.Adj w))) (ind C)
      = ∑ w ∈ C, (#(C.filter (G.Adj w)) : ℝ) ^ 2 := by
  simp only [form_ind_right]
  rw [Finset.sum_comm]
  have h : ∀ x, ∑ w ∈ C, ind (C.filter (G.Adj w)) x * (#(C.filter (G.Adj x)) : ℝ)
      = if x ∈ C then (#(C.filter (G.Adj x)) : ℝ) ^ 2 else 0 := by
    intro x
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ C
    · have : ∑ w ∈ C, ind (C.filter (G.Adj w)) x = (#(C.filter (G.Adj x)) : ℝ) := by
        simp only [ind, Finset.mem_filter, hx, true_and]
        rw [Finset.sum_boole]
        simp only [G.adj_comm]
      simp only [this, hx, if_true]
      ring
    · simp [ind, hx]
  rw [Finset.sum_congr rfl fun x _ => h x]
  simp

lemma round (z : V → ℝ) (h0 : ∀ x, 0 ≤ z x) (h1 : ∀ x, z x ≤ 1)
    (hs : ∑ x, z x = (Fintype.card V : ℝ) / 2) :
    ∃ S : Finset V, #S = Fintype.card V / 2 ∧ form G (ind S) (ind S) ≤ form G z z := by
  induction hk : #(univ.filter fun x => 0 < z x ∧ z x < 1) using Nat.strong_induction_on
    generalizing z with
  | _ k ih =>
  by_cases hF : ∃ i j, i ≠ j ∧ (0 < z i ∧ z i < 1) ∧ (0 < z j ∧ z j < 1) ∧
      form G z (ind {i} - ind {j}) ≤ 0
  · obtain ⟨i, j, hij, ⟨hi0, hi1⟩, ⟨hj0, hj1⟩, hneg⟩ := hF
    obtain ⟨t, ht⟩ : ∃ t, t = min (1 - z i) (z j) := ⟨_, rfl⟩
    have ht0 : 0 < t := by
      rw [ht]
      exact lt_min (by linarith) hj0
    have hti : t ≤ 1 - z i := ht ▸ min_le_left _ _
    have htj : t ≤ z j := ht ▸ min_le_right _ _
    have hji : j ≠ i := hij.symm
    obtain ⟨y, hy⟩ : ∃ y : V → ℝ, y = z + t • (ind {i} - ind {j}) := ⟨_, rfl⟩
    have yi : y i = z i + t := by simp [hy, ind, hij]
    have yj : y j = z j - t := by simp [hy, ind, hji, sub_eq_add_neg]
    have yx : ∀ x, x ≠ i → x ≠ j → y x = z x := by
      intro x hxi hxj
      simp [hy, ind, hxi, hxj]
    have hform : form G y y ≤ form G z z := by
      have hw : form G (ind {i} - ind {j}) (ind {i} - ind {j}) ≤ 0 := by
        have e1 : ¬ G.Adj i i := G.irrefl
        have e2 : ¬ G.Adj j j := G.irrefl
        simp only [form_sub_left, form_sub_right, form_single, G.adj_comm j i, e1, e2]
        by_cases e3 : G.Adj i j <;> simp [e3]
      have : form G y y = form G z z + 2 * t * form G z (ind {i} - ind {j})
          + t ^ 2 * form G (ind {i} - ind {j}) (ind {i} - ind {j}) := by
        rw [hy]
        simp only [form_add_left, form_add_right, form_smul_left, form_smul_right]
        rw [form_comm G (ind {i} - ind {j}) z]
        ring
      nlinarith [mul_nonneg ht0.le (neg_nonneg.2 hneg), mul_nonneg (sq_nonneg t) (neg_nonneg.2 hw)]
    have hy0 : ∀ x, 0 ≤ y x := by
      intro x
      by_cases hxi : x = i
      · rw [hxi, yi]; linarith
      · by_cases hxj : x = j
        · rw [hxj, yj]; linarith
        · rw [yx x hxi hxj]; exact h0 x
    have hy1 : ∀ x, y x ≤ 1 := by
      intro x
      by_cases hxi : x = i
      · rw [hxi, yi]; linarith
      · by_cases hxj : x = j
        · rw [hxj, yj]; linarith
        · rw [yx x hxi hxj]; exact h1 x
    have hys : ∑ x, y x = (Fintype.card V : ℝ) / 2 := by
      have : ∑ x, y x = ∑ x, z x + t * (∑ x, ind {i} x - ∑ x, ind {j} x) := by
        rw [hy, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        rfl
      rw [this, sum_ind, sum_ind, hs]
      simp
    have hlt : #(univ.filter fun x => 0 < y x ∧ y x < 1) < k := by
      rw [← hk]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        by_cases hxi : x = i
        · rw [hxi]; exact ⟨hi0, hi1⟩
        · by_cases hxj : x = j
          · rw [hxj]; exact ⟨hj0, hj1⟩
          · rwa [yx x hxi hxj] at hx
      · intro heq
        have mi : i ∈ univ.filter fun x => 0 < y x ∧ y x < 1 := by
          rw [heq]; simp [hi0, hi1]
        have mj : j ∈ univ.filter fun x => 0 < y x ∧ y x < 1 := by
          rw [heq]; simp [hj0, hj1]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, yi, yj] at mi mj
        rcases min_choice (1 - z i) (z j) with h | h
        · rw [h] at ht; linarith [mi.2]
        · rw [h] at ht; linarith [mj.1]
    obtain ⟨S, hS, hle⟩ := ih _ hlt y hy0 hy1 hys rfl
    exact ⟨S, hS, hle.trans hform⟩
  · have huniq : ∀ i j, (0 < z i ∧ z i < 1) → (0 < z j ∧ z j < 1) → i = j := by
      intro i j hi hj
      by_contra hij
      apply hF
      by_cases hs : form G z (ind {i} - ind {j}) ≤ 0
      · exact ⟨i, j, hij, hi, hj, hs⟩
      · refine ⟨j, i, Ne.symm hij, hj, hi, ?_⟩
        rw [form_sub_right] at hs ⊢
        linarith
    refine ⟨univ.filter fun x => z x = 1, ?_, ?_⟩
    · have hbound : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
          ∑ x, z x = (#(univ.filter fun x => z x = 1) : ℝ) + r := by
        by_cases hex : ∃ i, 0 < z i ∧ z i < 1
        · obtain ⟨i, hi⟩ := hex
          refine ⟨z i, hi.1.le, hi.2, ?_⟩
          have hx : ∀ x, z x = ind (univ.filter fun x => z x = 1) x + z i * ind {i} x := by
            intro x
            by_cases hxi : x = i
            · simp [ind, hxi, hi.2.ne]
            · by_cases hx1 : z x = 1
              · simp [ind, hxi, hx1]
              · have : z x = 0 := by
                  by_contra hx0
                  exact hxi (huniq x i ⟨lt_of_le_of_ne (h0 x) (Ne.symm hx0),
                    lt_of_le_of_ne (h1 x) hx1⟩ hi)
                simp [ind, hxi, this]
          rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, ← Finset.mul_sum,
            sum_ind, sum_ind]
          simp
        · refine ⟨0, le_rfl, by norm_num, ?_⟩
          have hx : ∀ x, z x = ind (univ.filter fun x => z x = 1) x := by
            intro x
            by_cases hx1 : z x = 1
            · simp [ind, hx1]
            · have : z x = 0 := by
                by_contra hx0
                exact hex ⟨x, lt_of_le_of_ne (h0 x) (Ne.symm hx0), lt_of_le_of_ne (h1 x) hx1⟩
              simp [ind, this]
          rw [Finset.sum_congr rfl fun x _ => hx x, sum_ind]
          simp
      obtain ⟨r, hr0, hr1, hr⟩ := hbound
      rw [hs] at hr
      have a1 : 2 * #(univ.filter fun x => z x = 1) ≤ Fintype.card V := by
        have : (2 * #(univ.filter fun x => z x = 1) : ℝ) ≤ Fintype.card V := by linarith
        exact_mod_cast this
      have a2 : Fintype.card V < 2 * #(univ.filter fun x => z x = 1) + 2 := by
        have : (Fintype.card V : ℝ) < 2 * #(univ.filter fun x => z x = 1) + 2 := by linarith
        exact_mod_cast this
      omega
    · refine form_mono G (ind_nonneg _) fun x => ?_
      by_cases hx1 : z x = 1
      · simp [ind, hx1]
      · simpa [ind, hx1] using h0 x

structure Good (U : Finset V) (r : ℝ) (z : V → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ z x
  le_one : ∀ x, z x ≤ 1
  supp : ∀ x, x ∉ U → z x = 0
  total : ∑ x, z x = r

omit [DecidableEq V] in
lemma Good.smul {U : Finset V} {r t : ℝ} {z : V → ℝ} (h : Good U r z) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Good U (t * r) (t • z) where
  nonneg x := mul_nonneg h0 (h.nonneg x)
  le_one x := by
    have := mul_le_mul h1 (h.le_one x) (h.nonneg x) zero_le_one
    simpa using this
  supp x hx := by simp [h.supp x hx]
  total := by
    rw [← h.total, Finset.mul_sum]
    rfl

lemma good_ind (U : Finset V) : Good U (#U) (ind U) where
  nonneg := ind_nonneg U
  le_one := ind_le_one U
  supp x hx := by simp [ind, hx]
  total := sum_ind U

lemma indep_half {U A : Finset V} (hAU : A ⊆ U) (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hU : 0 < (#U : ℝ)) (h : (#U : ℝ) / 2 ≤ #A) :
    ∃ z, Good U ((#U : ℝ) / 2) z ∧ form G z z = 0 := by
  have hA0 : 0 < (#A : ℝ) := by linarith
  have hg := (good_ind A).smul (t := (#U : ℝ) / 2 / #A) (by positivity)
    ((div_le_one hA0).2 h)
  refine ⟨_, ⟨hg.nonneg, hg.le_one, fun x hx => hg.supp x fun hx' => hx (hAU hx'), ?_⟩, ?_⟩
  · rw [hg.total]
    field_simp
  · rw [form_smul_left, form_smul_right, form_ind_zero G hA]
    simp

lemma no_pentagon (h5 : (SimpleGraph.cycleGraph 5).Free G) {v a x y b : V}
    (h1 : G.Adj v a) (h2 : G.Adj a x) (h3 : G.Adj x y) (h4 : G.Adj y b) (h6 : G.Adj b v)
    (hvx : v ≠ x) (hvy : v ≠ y) (hay : a ≠ y) (hab : a ≠ b) (hxb : x ≠ b) : False := by
  apply h5
  refine ⟨⟨⟨![v, a, x, y, b], ?_⟩, ?_⟩⟩
  · intro i j hij
    rw [SimpleGraph.cycleGraph_adj'] at hij
    fin_cases i <;> fin_cases j <;>
      first
      | (exfalso; revert hij; decide)
      | exact h1
      | exact h1.symm
      | exact h2
      | exact h2.symm
      | exact h3
      | exact h3.symm
      | exact h4
      | exact h4.symm
      | exact h6
      | exact h6.symm
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (exfalso; revert hij; simp [h1.ne, h1.ne.symm, h2.ne, h2.ne.symm, h3.ne, h3.ne.symm,
          h4.ne, h4.ne.symm, h6.ne, h6.ne.symm, hvx, hvx.symm, hvy, hvy.symm, hay, hay.symm,
          hab, hab.symm, hxb, hxb.symm])

lemma no_triangle (h3 : G.CliqueFree 3) {a x y : V} (h1 : G.Adj a x) (h2 : G.Adj a y)
    (h4 : G.Adj x y) : False :=
  h3 {a, x, y} (SimpleGraph.is3Clique_triple_iff.2 ⟨h1, h2, h4⟩)

lemma halves (h3 : G.CliqueFree 3) (h5 : (SimpleGraph.cycleGraph 5).Free G) (U : Finset V)
    (v : V) (hv : v ∈ U) (n D : ℝ) (hn : n = #U) (hD : D = #(U.filter (G.Adj v)))
    (hmax : ∀ x ∈ U, #(U.filter (G.Adj x)) ≤ #(U.filter (G.Adj v))) :
    ∃ C ⊆ U, v ∉ C ∧
      ((∃ z, Good U (n / 2) z ∧ form G z z = 0) ∨
        (D < n / 2 ∧ n / 2 - D < #C ∧ ∀ ξ, Good C (n / 2 - D) ξ →
          (∃ z, Good U (n / 2) z ∧ form G z z = form G ξ ξ) ∧
          ∃ z, Good U (n / 2) z ∧ form G z z ≤
            2 * D * (#C - (n / 2 - D)) - form G (ind C) (ind C) + form G ξ ξ)) := by
  obtain ⟨A, hA⟩ : ∃ A, A = U.filter (G.Adj v) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = U.filter
    (fun x => ¬ G.Adj v x ∧ (x = v ∨ ∃ a ∈ A, G.Adj a x)) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = U.filter
    (fun x => ¬ G.Adj v x ∧ ¬ (x = v ∨ ∃ a ∈ A, G.Adj a x)) := ⟨_, rfl⟩
  have mA : ∀ x, x ∈ A ↔ x ∈ U ∧ G.Adj v x := fun x => by rw [hA]; simp
  have mB : ∀ x, x ∈ B ↔ x ∈ U ∧ ¬ G.Adj v x ∧ (x = v ∨ ∃ a ∈ A, G.Adj a x) :=
    fun x => by rw [hB]; simp only [Finset.mem_filter]
  have mC : ∀ x, x ∈ C ↔ x ∈ U ∧ ¬ G.Adj v x ∧ ¬ (x = v ∨ ∃ a ∈ A, G.Adj a x) :=
    fun x => by rw [hC]; simp only [Finset.mem_filter]
  have hsplit : ind U = ind A + ind B + ind C := by
    ext x
    have a1 := mA x
    have b1 := mB x
    have c1 := mC x
    by_cases hU : x ∈ U <;> by_cases h1 : G.Adj v x <;>
      by_cases h2 : (x = v ∨ ∃ a ∈ A, G.Adj a x) <;>
      simp only [hU, h1, h2, not_true_eq_false, not_false_eq_true, and_true, true_and, and_false,
        false_and, iff_true, iff_false] at a1 b1 c1 <;>
      simp [ind, hU, a1, b1, c1]
  have iA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy hxy =>
    no_triangle G h3 ((mA x).1 hx).2 ((mA y).1 hy).2 hxy
  have iB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨_, hx1, hx2⟩ := (mB x).1 hx
    obtain ⟨_, hy1, hy2⟩ := (mB y).1 hy
    have hxv : x ≠ v := fun h => hy1 (h ▸ hxy)
    have hyv : y ≠ v := fun h => hx1 (h ▸ hxy.symm)
    obtain ⟨a, ha, hax⟩ := hx2.resolve_left hxv
    obtain ⟨b, hb, hby⟩ := hy2.resolve_left hyv
    have hva := ((mA a).1 ha).2
    have hvb := ((mA b).1 hb).2
    by_cases hab : a = b
    · subst hab
      exact no_triangle G h3 hax hby hxy
    · exact no_pentagon G h5 hva hax hxy hby.symm hvb.symm hxv.symm hyv.symm
        (fun h => hy1 (h ▸ hva)) hab (fun h => hx1 (h ▸ hvb))
  have iCA : ∀ x ∈ C, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy hxy =>
    ((mC x).1 hx).2.2 (Or.inr ⟨y, hy, hxy.symm⟩)
  have hAU : A ⊆ U := fun x hx => ((mA x).1 hx).1
  have hBU : B ⊆ U := fun x hx => ((mB x).1 hx).1
  have hCU : C ⊆ U := fun x hx => ((mC x).1 hx).1
  have hcard : n = D + #B + #C := by
    have := congrArg (fun f => ∑ x, f x) hsplit
    simp only [Pi.add_apply, Finset.sum_add_distrib, sum_ind] at this
    rw [hn, hD, this, hA]
  have hUpos : 0 < (#U : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨v, hv⟩
  have hDA : D = #A := by rw [hD, hA]
  refine ⟨C, hCU, fun h => ((mC v).1 h).2.2 (Or.inl rfl), ?_⟩
  by_cases h1 : n / 2 ≤ D
  · left
    rw [hn] at h1 ⊢
    exact indep_half G hAU iA hUpos (hDA ▸ h1)
  by_cases h2 : n / 2 ≤ #B
  · left
    rw [hn] at h2 ⊢
    exact indep_half G hBU iB hUpos h2
  push Not at h1 h2
  refine Or.inr ⟨h1, by linarith, fun ξ hξ => ⟨⟨ind A + ξ, ?_, ?_⟩, ind B + (ind C - ξ), ?_, ?_⟩⟩
  · have hd : ∀ x, x ∈ A → ξ x = 0 := fun x hx =>
      hξ.supp x fun hx' => ((mC x).1 hx').2.1 ((mA x).1 hx).2
    refine ⟨fun x => add_nonneg (ind_nonneg A x) (hξ.nonneg x), fun x => ?_, fun x hx => ?_, ?_⟩
    · by_cases hx : x ∈ A
      · simp [ind, hx, hd x hx]
      · simpa [ind, hx] using hξ.le_one x
    · have h1 : x ∉ A := fun h => hx (hAU h)
      have h2 : x ∉ C := fun h => hx (hCU h)
      simp [ind, h1, hξ.supp x h2]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, sum_ind, hξ.total]
      linarith
  · have h0 : form G ξ (ind A) = 0 := form_eq_zero G fun x y hxy => by
      by_cases hx : x ∈ C
      · right
        have : y ∉ A := fun hy => iCA x hx y hy hxy
        simp [ind, this]
      · exact Or.inl (hξ.supp x hx)
    rw [form_add_left, form_add_right, form_add_right, form_ind_zero G iA, form_comm G (ind A) ξ,
      h0]
    ring
  · have hd : ∀ x, x ∈ B → x ∉ C := fun x hx hx' => ((mC x).1 hx').2.2 ((mB x).1 hx).2.2
    refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_, ?_⟩
    · by_cases hC' : x ∈ C
      · have := hξ.le_one x
        have := ind_nonneg B x
        simp only [Pi.add_apply, Pi.sub_apply]
        have h3 : ind C x = 1 := by simp [ind, hC']
        linarith
      · have := ind_nonneg B x
        simpa [ind, hC', hξ.supp x hC'] using this
    · by_cases hB' : x ∈ B
      · simp [ind, hB', hd x hB', hξ.supp x (hd x hB')]
      · have := hξ.nonneg x
        have := ind_le_one C x
        simp only [Pi.add_apply, Pi.sub_apply]
        have h3 : ind B x = 0 := by simp [ind, hB']
        linarith
    · have h1 : x ∉ B := fun h => hx (hBU h)
      have h2 : x ∉ C := fun h => hx (hCU h)
      simp [ind, h1, h2, hξ.supp x h2]
    · simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        sum_ind, hξ.total]
      linarith
  · obtain ⟨η, hη⟩ : ∃ η, η = ind C - ξ := ⟨_, rfl⟩
    have hη0 : ∀ x, 0 ≤ η x := by
      intro x
      by_cases hx : x ∈ C
      · have := hξ.le_one x
        simp only [hη, Pi.sub_apply, ind, hx, if_true]
        linarith
      · simp [hη, ind, hx, hξ.supp x hx]
    have hηs : ∀ x, x ∉ C → η x = 0 := by
      intro x hx
      simp [hη, ind, hx, hξ.supp x hx]
    have e1 : form G η (ind U) ≤ D * (#C - (n / 2 - D)) := by
      have ht : ∑ x, η x = #C - (n / 2 - D) := by
        simp only [hη, Pi.sub_apply, Finset.sum_sub_distrib, sum_ind, hξ.total]
      rw [form_ind_right, ← ht, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ C
      · rw [mul_comm D]
        refine mul_le_mul_of_nonneg_left ?_ (hη0 x)
        rw [hD]
        exact_mod_cast hmax x (hCU hx)
      · simp [hηs x hx]
    have e2 : form G η (ind A) = 0 := form_eq_zero G fun x y hxy => by
      by_cases hx : x ∈ C
      · right
        have : y ∉ A := fun hy => iCA x hx y hy hxy
        simp [ind, this]
      · exact Or.inl (hηs x hx)
    have e3 : form G η (ind U) = form G η (ind A) + form G η (ind B) + form G η (ind C) := by
      rw [hsplit, form_add_right, form_add_right]
    have e4 : form G η η - 2 * form G η (ind C) = form G ξ ξ - form G (ind C) (ind C) := by
      rw [hη]
      simp only [form_sub_left, form_sub_right]
      rw [form_comm G ξ (ind C)]
      ring
    rw [← hη, form_add_left, form_add_right, form_add_right, form_ind_zero G iB,
      form_comm G (ind B) η]
    linarith

lemma nbr_indep (h3 : G.CliqueFree 3) (C : Finset V) (w : V) :
    form G (ind (C.filter (G.Adj w))) (ind (C.filter (G.Adj w))) = 0 :=
  form_ind_zero G fun x hx y hy hxy =>
    no_triangle G h3 (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2 hxy

lemma mantel (h3 : G.CliqueFree 3) (C : Finset V) (hC : C.Nonempty) :
    form G (ind C) (ind C) ≤ (#C : ℝ) ^ 2 / 2 := by
  obtain ⟨E, hE⟩ : ∃ E, E = form G (ind C) (ind C) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = E / (#C : ℝ) := ⟨_, rfl⟩
  have hc : 0 < (#C : ℝ) := by exact_mod_cast hC.card_pos
  have hEa : E = a * #C := by rw [ha]; field_simp
  have hE0 : 0 ≤ E := hE ▸ form_nonneg G (ind_nonneg C) (ind_nonneg C)
  obtain ⟨w, _, hw⟩ : ∃ w ∈ C, a ^ 2 ≤ form G (ind (C.filter (G.Adj w))) (ind C) := by
    refine Finset.exists_le_of_sum_le hC ?_
    rw [sum_nbr, Finset.sum_const, nsmul_eq_mul]
    have h1 : 0 ≤ ∑ w ∈ C, ((#(C.filter (G.Adj w)) : ℝ) - a) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : ∑ w ∈ C, ((#(C.filter (G.Adj w)) : ℝ) - a) ^ 2
        = ∑ w ∈ C, (#(C.filter (G.Adj w)) : ℝ) ^ 2 - 2 * a * E + #C * a ^ 2 := by
      rw [hE, ← sum_deg, Finset.mul_sum, ← Finset.sum_sub_distrib, ← nsmul_eq_mul,
        ← Finset.sum_const, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => ?_
      ring
    rw [h2, hEa] at h1
    nlinarith
  have h4 : 0 ≤ form G (ind C - ind (C.filter (G.Adj w))) (ind C - ind (C.filter (G.Adj w))) := by
    have : ∀ x, 0 ≤ (ind C - ind (C.filter (G.Adj w))) x := by
      intro x
      by_cases h : x ∈ C <;> by_cases h' : G.Adj w x <;> simp [ind, h, h']
    exact form_nonneg G this this
  simp only [form_sub_left, form_sub_right, nbr_indep G h3,
    form_comm G (ind C) (ind (C.filter (G.Adj w))), ← hE] at h4
  rw [← hE]
  have h5 : a ^ 2 ≤ E / 2 := by linarith
  rw [hEa] at h5 ⊢
  by_cases ha0 : a = 0
  · rw [ha0]
    linarith [sq_nonneg (#C : ℝ)]
  · have : 0 < a := lt_of_le_of_ne (by rw [ha]; exact div_nonneg hE0 hc.le) (Ne.symm ha0)
    have h6 : a ≤ #C / 2 := by
      have : a * a ≤ a * (#C / 2) := by nlinarith
      exact le_of_mul_le_mul_left this ‹0 < a›
    nlinarith

lemma key (e p t : ℝ) (he : 2 / 9 ≤ e) (hp0 : 0 < p) (hp : p ≤ 1 / 4) (ht : t < p) :
    (1 - p) ^ 2 * (e - (t ^ 2 - 2 * e * t + 4 * e ^ 2)) ≤ (1 - 2 * p) * e * (1 - t) ^ 2 := by
  have h1 : 0 ≤ e * (2 - 3 * p) - p * (1 - p) := by nlinarith
  have h2 : 0 ≤ (1 - p) * (e * (2 - 3 * p) - p * (1 - p)) * (p - t) :=
    mul_nonneg (mul_nonneg (by linarith) h1) (by linarith)
  have h3 : 0 ≤ ((1 - p) ^ 2 + e * (1 - 2 * p)) * (p - t) ^ 2 := by
    have : 0 ≤ e * (1 - 2 * p) := mul_nonneg (by linarith) (by linarith)
    positivity
  have h4 : 0 ≤ (1 - p) ^ 2 * (p - 2 * e) ^ 2 := by positivity
  nlinarith

lemma thin (h3 : G.CliqueFree 3) (C : Finset V) (hC : C.Nonempty) (p : ℝ) (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) (hE : 4 / 9 * (#C : ℝ) ^ 2 ≤ form G (ind C) (ind C)) :
    ∃ ξ, Good C ((1 - p) * #C) ξ ∧ form G ξ ξ ≤ (1 - 2 * p) * form G (ind C) (ind C) := by
  obtain ⟨E, hE'⟩ : ∃ E, E = form G (ind C) (ind C) := ⟨_, rfl⟩
  obtain ⟨c, hc'⟩ : ∃ c : ℝ, c = #C := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = E / c := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hc']; exact_mod_cast hC.card_pos
  have hEa : E = a * c := by rw [ha]; field_simp
  obtain ⟨w, _, hw⟩ : ∃ w ∈ C, (#(C.filter (G.Adj w)) : ℝ) ^ 2 - a * #(C.filter (G.Adj w)) + a ^ 2
      ≤ form G (ind (C.filter (G.Adj w))) (ind C) := by
    refine Finset.exists_le_of_sum_le hC ?_
    rw [sum_nbr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_deg,
      Finset.sum_const, nsmul_eq_mul, ← hE', ← hc', hEa]
    apply le_of_eq
    ring
  have hM := nbr_indep G h3 C w
  obtain ⟨M, hM'⟩ : ∃ M, M = C.filter (G.Adj w) := ⟨_, rfl⟩
  have hMC : M ⊆ C := by rw [hM']; exact Finset.filter_subset _ _
  rw [← hM'] at hw hM
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = #M := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = form G (ind M) (ind C) := ⟨_, rfl⟩
  have hh0 : 0 ≤ h := by rw [hh]; exact Nat.cast_nonneg _
  rw [← hh, ← hS] at hw
  rw [← hE'] at hE ⊢
  rw [← hc'] at hE ⊢
  have hform : ∀ s : ℝ, form G (ind C - s • ind M) (ind C - s • ind M) = E - 2 * s * S := by
    intro s
    simp only [form_sub_left, form_sub_right, form_smul_left, form_smul_right, hM,
      form_comm G (ind C) (ind M), ← hE', ← hS]
    ring
  have hgood : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Good C (c - s * h) (ind C - s • ind M) := by
    intro s hs0 hs1
    refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_, ?_⟩
    · by_cases h1 : x ∈ C
      · by_cases h2 : x ∈ M <;> simp [ind, h1, h2, hs1]
      · have h2 : x ∉ M := fun h => h1 (hMC h)
        simp [ind, h1, h2]
    · have h1 := ind_le_one C x
      have h2 := mul_nonneg hs0 (ind_nonneg M x)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · have h2 : x ∉ M := fun h => hx (hMC h)
      simp [ind, hx, h2]
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, sum_ind, ← hc', ← hh]
  by_cases hcase : p * c ≤ h
  · have hpc : 0 < p * c := mul_pos hp0 hc
    have hh1 : 0 < h := lt_of_lt_of_le hpc hcase
    refine ⟨ind C - (p * c / h) • ind M, ?_, ?_⟩
    · have := hgood (p * c / h) (by positivity) ((div_le_one hh1).2 hcase)
      have e : c - p * c / h * h = (1 - p) * c := by field_simp
      rwa [e] at this
    · rw [hform]
      have h1 : a * h ≤ S := by nlinarith [sq_nonneg (h - a)]
      have h2 : p * c * a ≤ p * c / h * S := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hh1]
        nlinarith
      rw [hEa]
      nlinarith
  · push Not at hcase
    have hch : 0 < c - h := by nlinarith
    have hθ : (1 - p) * c / (c - h) ≤ 1 := (div_le_one hch).2 (by linarith)
    have hg := (hgood 1 (by norm_num) le_rfl).smul (t := (1 - p) * c / (c - h))
      (div_nonneg (mul_nonneg (by linarith) hc.le) hch.le) hθ
    refine ⟨((1 - p) * c / (c - h)) • (ind C - (1 : ℝ) • ind M), ?_, ?_⟩
    · have e : (1 - p) * c / (c - h) * (c - 1 * h) = (1 - p) * c := by
        rw [one_mul]; field_simp
      rwa [e] at hg
    · rw [form_smul_left, form_smul_right, hform]
      have k1 := key (a / (2 * c)) p (h / c)
        (by rw [le_div_iff₀ (by positivity)]; rw [hEa] at hE; nlinarith) hp0 hp
        (by rwa [div_lt_iff₀ hc])
      have k2 : (1 - p) ^ 2 * (a * c - 2 * (h ^ 2 - a * h + a ^ 2)) ≤
          (1 - 2 * p) * (a / c) * (c - h) ^ 2 := by
        have k3 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ 2 * c ^ 2)
        have l1 : 2 * c ^ 2 * ((1 - p) ^ 2 * (a / (2 * c) - ((h / c) ^ 2 - 2 * (a / (2 * c)) * (h / c)
            + 4 * (a / (2 * c)) ^ 2))) = (1 - p) ^ 2 * (a * c - 2 * (h ^ 2 - a * h + a ^ 2)) := by
          field_simp
          ring
        have l2 : 2 * c ^ 2 * ((1 - 2 * p) * (a / (2 * c)) * (1 - h / c) ^ 2)
            = (1 - 2 * p) * (a / c) * (c - h) ^ 2 := by
          field_simp
        rw [l1, l2] at k3
        exact k3
      have k4 : (1 - p) ^ 2 * (a * c - 2 * S) ≤ (1 - 2 * p) * (a / c) * (c - h) ^ 2 := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) k2
        linarith
      have k5 : (1 - p) * c / (c - h) * ((1 - p) * c / (c - h) * (E - 2 * 1 * S))
          = c ^ 2 * ((1 - p) ^ 2 * (a * c - 2 * S)) / (c - h) ^ 2 := by
        rw [hEa]
        field_simp
      rw [k5, div_le_iff₀ (by positivity)]
      calc c ^ 2 * ((1 - p) ^ 2 * (a * c - 2 * S))
          ≤ c ^ 2 * ((1 - 2 * p) * (a / c) * (c - h) ^ 2) :=
            mul_le_mul_of_nonneg_left k4 (sq_nonneg _)
        _ = (1 - 2 * p) * E * (c - h) ^ 2 := by
            rw [hEa]
            field_simp

lemma two_mul_edges (S : Finset V) :
    (2 * ((G.induce (S : Set V)).edgeSet.ncard : ℝ)) = form G (ind S) (ind S) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have h2 := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
  have h3 : ∑ w ∈ S, #(S.filter (G.Adj w))
      = ∑ x : (S : Set V), (G.induce (S : Set V)).degree x := by
    rw [← Finset.sum_coe_sort S (fun w => #(S.filter (G.Adj w)))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, SimpleGraph.mem_neighborFinset,
      SimpleGraph.comap_adj, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨hy, hxy⟩
      exact ⟨⟨y, hy⟩, hxy, rfl⟩
    · rintro ⟨⟨y', hy'⟩, hxy, rfl⟩
      exact ⟨hy', hxy⟩
  rw [← sum_deg, h1]
  have h4 := h3.trans h2
  exact_mod_cast h4.symm

lemma frac_large (h3 : G.CliqueFree 3) (h5 : (SimpleGraph.cycleGraph 5).Free G) (v0 : V)
    (hd : 2 * Fintype.card V ≤ 7 * #(univ.filter (G.Adj v0))) :
    ∃ z, Good univ ((Fintype.card V : ℝ) / 2) z ∧
      form G z z ≤ (Fintype.card V : ℝ) ^ 2 / 49 := by
  obtain ⟨v, _, hmax⟩ := Finset.exists_max_image univ (fun x => #(univ.filter (G.Adj x)))
    ⟨v0, Finset.mem_univ _⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card V := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = #(univ.filter (G.Adj v)) := ⟨_, rfl⟩
  have hDn : 2 * n ≤ 7 * D := by
    have h := hmax v0 (Finset.mem_univ _)
    have h' : 2 * Fintype.card V ≤ 7 * #(univ.filter (G.Adj v)) := by
      omega
    rw [hn, hD]
    exact_mod_cast h'
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  rw [← hn]
  obtain ⟨C, _, _, hz | ⟨hD2, hc, H⟩⟩ := halves G h3 h5 univ v (Finset.mem_univ v) n D
    (by rw [hn, Finset.card_univ]) hD hmax
  · obtain ⟨z, hz, hz0⟩ := hz
    exact ⟨z, hz, by rw [hz0]; positivity⟩
  obtain ⟨c, hc'⟩ : ∃ c : ℝ, c = #C := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = form G (ind C) (ind C) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = n / 2 - D := ⟨_, rfl⟩
  rw [← hc', ← hE, ← hm] at H
  rw [← hc', ← hm] at hc
  have hm0 : 0 < m := by linarith
  have hc0 : 0 < c := by linarith
  have hCne : C.Nonempty := by
    rw [hc'] at hc0
    exact Finset.card_pos.1 (by exact_mod_cast hc0)
  have hm1 : 14 * m ≤ 3 * n := by linarith
  have hbound : 4 / 9 * m ^ 2 ≤ n ^ 2 / 49 := by nlinarith
  have fin : ∀ ξ, Good C m ξ → form G ξ ξ ≤ 4 / 9 * m ^ 2 →
      ∃ z, Good univ (n / 2) z ∧ form G z z ≤ n ^ 2 / 49 := fun ξ hξ h => by
    obtain ⟨⟨z, hz, hz'⟩, _⟩ := H ξ hξ
    exact ⟨z, hz, by rw [hz']; linarith⟩
  by_cases h1 : E ≤ 4 / 9 * c ^ 2
  · refine fin ((m / c) • ind C) ?_ ?_
    · have := (good_ind C).smul (t := m / c) (by positivity) ((div_le_one hc0).2 hc.le)
      rw [← hc', div_mul_cancel₀ _ hc0.ne'] at this
      exact this
    · rw [form_smul_left, form_smul_right, ← hE]
      calc m / c * (m / c * E) ≤ m / c * (m / c * (4 / 9 * c ^ 2)) := by gcongr
        _ = 4 / 9 * m ^ 2 := by field_simp
  push Not at h1
  by_cases h2 : 4 * m ≤ 3 * c
  · obtain ⟨ξ, hξ, hle⟩ := thin G h3 C hCne (1 / 4) (by norm_num) le_rfl
      (by rw [← hc', ← hE]; exact h1.le)
    rw [← hc'] at hξ
    rw [← hE] at hle
    have hEc : E ≤ c ^ 2 / 2 := by rw [hE, hc']; exact mantel G h3 C hCne
    have hle' : form G ξ ξ ≤ c ^ 2 / 4 := by linarith
    refine fin ((m / (3 / 4 * c)) • ξ) ?_ ?_
    · have := hξ.smul (t := m / (3 / 4 * c)) (by positivity)
        ((div_le_one (by positivity)).2 (by linarith))
      have e : m / (3 / 4 * c) * ((1 - 1 / 4) * c) = m := by
        field_simp
        ring
      rwa [e] at this
    · rw [form_smul_left, form_smul_right]
      calc m / (3 / 4 * c) * (m / (3 / 4 * c) * form G ξ ξ)
          ≤ m / (3 / 4 * c) * (m / (3 / 4 * c) * (c ^ 2 / 4)) := by gcongr
        _ = 4 / 9 * m ^ 2 := by
          field_simp
          ring
  push Not at h2
  obtain ⟨p, hp⟩ : ∃ p, p = 1 - m / c := ⟨_, rfl⟩
  have hmc : m = (1 - p) * c := by rw [hp]; field_simp; ring
  have hp0 : 0 < p := by
    have : m / c < 1 := (div_lt_one hc0).2 hc
    linarith
  have hp1 : p ≤ 1 / 4 := by
    have : 3 / 4 ≤ m / c := (le_div_iff₀ hc0).2 (by linarith)
    linarith
  obtain ⟨ξ, hξ, hle⟩ := thin G h3 C hCne p hp0 hp1 (by rw [← hc', ← hE]; exact h1.le)
  rw [← hc', ← hmc] at hξ
  rw [← hE] at hle
  obtain ⟨⟨z1, g1, f1⟩, z2, g2, f2⟩ := H ξ hξ
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * D * (c - m) := ⟨_, rfl⟩
  rw [← hW] at f2
  have hWn : (1 - 2 * p) * W ≤ n ^ 2 / 49 := by
    have a1 : (1 - 2 * p) * (c - m) ≤ m / 6 := by
      have b1 : 0 ≤ (1 - 3 * p) * (1 - 4 * p) * c :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hc0.le
      rw [hmc]
      nlinarith
    have a2 : 0 ≤ (3 / 14 * n - m) * (2 / 7 * n - m) :=
      mul_nonneg (by linarith) (by linarith)
    have a3 : 0 ≤ D := by linarith
    have a4 : D * m ≤ 3 / 49 * n ^ 2 := by
      have : D = n / 2 - m := by linarith
      rw [this]
      nlinarith
    have a5 := mul_le_mul_of_nonneg_left a1 a3
    calc (1 - 2 * p) * W = 2 * (D * ((1 - 2 * p) * (c - m))) := by rw [hW]; ring
      _ ≤ 2 * (D * (m / 6)) := by linarith
      _ ≤ n ^ 2 / 49 := by linarith
  by_cases h6 : form G ξ ξ ≤ (1 - 2 * p) * W
  · exact ⟨z1, g1, by rw [f1]; linarith⟩
  · push Not at h6
    refine ⟨z2, g2, ?_⟩
    have hEW : W < E := by
      have : (1 - 2 * p) * W < (1 - 2 * p) * E := by linarith
      exact lt_of_mul_lt_mul_left this (by linarith)
    have : 0 ≤ p * (E - W) := mul_nonneg hp0.le (by linarith)
    linarith

lemma key_two (s d : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hd : 0 ≤ d) :
    85 * s * (1 - s) * d + 2 * (1 - s) ≤ 2 * (1 + s) ^ 2 + 8 * (1 + s) * d + 8 * d ^ 2 := by
  obtain ⟨L, hL⟩ : ∃ L, L = 8 * (1 + s) - 85 * s * (1 - s) := ⟨_, rfl⟩
  have hk : 0 ≤ 2 * s * (s + 3) := by positivity
  suffices h : 0 ≤ 8 * d ^ 2 + L * d + 2 * s * (s + 3) by
    rw [hL] at h
    linarith
  by_cases h1 : 0 ≤ L
  · have := mul_nonneg h1 hd
    have := sq_nonneg d
    linarith
  · push Not at h1
    have h2 : 2 / 25 < s := by
      by_contra h
      push Not at h
      nlinarith [sq_nonneg s]
    have h3 : 0 ≤ 7225 * s ^ 3 - 5865 * s ^ 2 + 1360 * s - 64 := by
      have h4 : 0 ≤ (s - 373 / 1000) ^ 2 * (7225 * s - 47515 / 100) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    have h5 : L ^ 2 ≤ 64 * s * (s + 3) := by
      have h6 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - s) h3
      rw [hL]
      linarith
    have h7 := sq_nonneg (16 * d + L)
    linarith

lemma frac_all (h3 : G.CliqueFree 3) (h5 : (SimpleGraph.cycleGraph 5).Free G) :
    ∀ k : ℕ, ∀ U : Finset V, #U = k →
      ∃ z, Good U ((k : ℝ) / 2) z ∧ form G z z ≤ 2 / 85 * (k : ℝ) ^ 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro U hU
  rcases U.eq_empty_or_nonempty with he | hne
  · have hk : k = 0 := by rw [← hU, he, Finset.card_empty]
    refine ⟨fun _ => 0, ⟨fun _ => le_rfl, fun _ => zero_le_one, fun _ _ => rfl, ?_⟩, ?_⟩
    · simp [hk]
    · rw [form_eq_zero G fun _ _ _ => Or.inl rfl]
      positivity
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image U (fun x => #(U.filter (G.Adj x))) hne
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = k := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = #(U.filter (G.Adj v)) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; exact Nat.cast_nonneg _
  rw [← hn]
  obtain ⟨C, hCU, hvC, hz | ⟨hD2, hc, H⟩⟩ := halves G h3 h5 U v hv n D
    (by rw [hn, hU]) hD hmax
  · obtain ⟨z, hz, hz0⟩ := hz
    exact ⟨z, hz, by rw [hz0]; positivity⟩
  have hlt : #C < k := by
    rw [← hU]
    exact Finset.card_lt_card ⟨hCU, fun h => hvC (h hv)⟩
  obtain ⟨z0, g0, f0⟩ := ih _ hlt C rfl
  obtain ⟨c, hc'⟩ : ∃ c : ℝ, c = #C := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = form G (ind C) (ind C) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = n / 2 - D := ⟨_, rfl⟩
  rw [← hc', ← hE, ← hm] at H
  rw [← hc', ← hm] at hc
  rw [← hc'] at g0 f0
  have hm0 : 0 < m := by linarith
  have hc0 : 0 < c := by linarith
  by_cases hu : 2 * m ≤ c
  · have g := g0.smul (t := 2 * m / c) (by positivity) ((div_le_one hc0).2 hu)
    have e : 2 * m / c * (c / 2) = m := by field_simp
    rw [e] at g
    obtain ⟨⟨z, hz, hz'⟩, _⟩ := H _ g
    refine ⟨z, hz, ?_⟩
    rw [hz', form_smul_left, form_smul_right]
    calc 2 * m / c * (2 * m / c * form G z0 z0)
        ≤ 2 * m / c * (2 * m / c * (2 / 85 * c ^ 2)) := by gcongr
      _ = 2 / 85 * (2 * m) ^ 2 := by field_simp
      _ ≤ 2 / 85 * n ^ 2 := by
        have : (2 * m) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        linarith
  push Not at hu
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * m / c - 1 := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    have : 1 < 2 * m / c := (one_lt_div hc0).2 hu
    linarith
  have hs1 : s < 1 := by
    have : 2 * m / c < 2 := (div_lt_iff₀ hc0).2 (by linarith)
    linarith
  have hms : m = (1 + s) / 2 * c := by rw [hs]; field_simp; ring
  have g : Good C m (s • ind C + (1 - s) • z0) := by
    refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_, ?_⟩
    · have a1 := mul_nonneg hs0.le (ind_nonneg C x)
      have a2 := mul_nonneg (by linarith : 0 ≤ 1 - s) (g0.nonneg x)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · have a1 := mul_le_mul_of_nonneg_left (ind_le_one C x) hs0.le
      have a2 := mul_le_mul_of_nonneg_left (g0.le_one x) (by linarith : 0 ≤ 1 - s)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · simp [ind, hx, g0.supp x hx]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, sum_ind, g0.total, ← hc']
      rw [hms]
      ring
  have hF : form G (s • ind C + (1 - s) • z0) (s • ind C + (1 - s) • z0)
      ≤ s * E + (1 - s) * (2 / 85 * c ^ 2) := by
    have a1 : 0 ≤ form G (ind C - z0) (ind C - z0) := by
      have : ∀ x, 0 ≤ (ind C - z0) x := by
        intro x
        by_cases hx : x ∈ C
        · simpa [ind, hx] using g0.le_one x
        · simp [ind, hx, g0.supp x hx]
      exact form_nonneg G this this
    simp only [form_sub_left, form_sub_right, form_comm G z0 (ind C), ← hE] at a1
    have a2 := mul_nonneg (mul_nonneg hs0.le (by linarith : 0 ≤ 1 - s)) a1
    have a3 := mul_le_mul_of_nonneg_left f0 (by linarith : 0 ≤ 1 - s)
    simp only [form_add_left, form_add_right, form_smul_left, form_smul_right,
      form_comm G z0 (ind C), ← hE]
    linarith
  obtain ⟨F, hF'⟩ : ∃ F, F = form G (s • ind C + (1 - s) • z0) (s • ind C + (1 - s) • z0) :=
    ⟨_, rfl⟩
  obtain ⟨⟨z1, g1, f1⟩, z2, g2, f2⟩ := H _ g
  rw [← hF'] at f1 f2 hF
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * D * (c - m) := ⟨_, rfl⟩
  rw [← hW] at f2
  have hWn : s * W + (1 - s) * (2 / 85 * c ^ 2) ≤ 2 / 85 * n ^ 2 := by
    have a1 := mul_le_mul_of_nonneg_left (key_two s (D / c) hs0 hs1 (by positivity))
      (by positivity : 0 ≤ c ^ 2 / 85)
    have a2 : c ^ 2 / 85 * (85 * s * (1 - s) * (D / c) + 2 * (1 - s))
        = s * W + (1 - s) * (2 / 85 * c ^ 2) := by
      rw [hW, hms]
      field_simp
      ring
    have a3 : c ^ 2 / 85 * (2 * (1 + s) ^ 2 + 8 * (1 + s) * (D / c) + 8 * (D / c) ^ 2)
        = 2 / 85 * n ^ 2 := by
      have : n = (1 + s) * c + 2 * D := by linarith
      rw [this]
      field_simp
      ring
    rw [a2, a3] at a1
    exact a1
  by_cases h6 : F ≤ s * W + (1 - s) * (2 / 85 * c ^ 2)
  · exact ⟨z1, g1, by rw [f1]; linarith⟩
  · push Not at h6
    refine ⟨z2, g2, ?_⟩
    have hEW : W < E := by
      have : s * W < s * E := by linarith
      exact lt_of_mul_lt_mul_left this hs0.le
    have : 0 ≤ (1 - s) * (E - W) := mul_nonneg (by linarith) (by linarith)
    linarith

end Form

theorem sparse_halves {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.CliqueFree 3) (h5 : (SimpleGraph.cycleGraph 5).Free G) :
    ((∃ v : V, 2 * Fintype.card V ≤ 7 * G.degree v) →
      ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
        98 * (G.induce (S : Set V)).edgeSet.ncard ≤ Fintype.card V ^ 2) ∧
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      85 * (G.induce (S : Set V)).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  constructor
  · rintro ⟨v, hv⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter] at hv
    obtain ⟨z, hz, hle⟩ := frac_large G h3 h5 v hv
    obtain ⟨S, hS, hSle⟩ := round G z hz.nonneg hz.le_one hz.total
    refine ⟨S, hS, ?_⟩
    rw [← two_mul_edges] at hSle
    have : (98 * (G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      linarith
    exact_mod_cast this
  · obtain ⟨z, hz, hle⟩ := frac_all G h3 h5 (Fintype.card V) Finset.univ Finset.card_univ
    obtain ⟨S, hS, hSle⟩ := round G z hz.nonneg hz.le_one hz.total
    refine ⟨S, hS, ?_⟩
    rw [← two_mul_edges] at hSle
    have : (85 * (G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      linarith
    exact_mod_cast this

end Erdos128.OddGirthSeven
