import Mathlib

namespace Erdos914.EquitableUpToOne

open Finset

universe u

variable {V : Type u} [Fintype V] {k : ℕ}

def load (w : V → ℝ) (f : V → Fin k) (i : Fin k) : ℝ := ∑ v with f v = i, w v

def ProperColoring (G : SimpleGraph V) (f : V → Fin k) : Prop :=
  ∀ u v, G.Adj u v → f u ≠ f v

noncomputable def low (w : V → ℝ) (M : ℝ) (f : V → Fin k) : Finset (Fin k) :=
  {i | load w f i ≤ M}

noncomputable def bad (w : V → ℝ) (M : ℝ) (f : V → Fin k) : Finset V :=
  {v | ∀ u, f u = f v → M < load w f (f v) - w u}

noncomputable def cost (w : V → ℝ) (M : ℝ) (f : V → Fin k) : ℕ :=
  #(low w M f) * (Fintype.card V + 1) + #(bad w M f)

def near (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (f : V → Fin k)
    (c : Fin k) (z : V) : ℝ :=
  ∑ v with f v = c ∧ G.Adj v z, w v

theorem load_eq (w : V → ℝ) (f : V → Fin k) (i : Fin k) :
    load w f i = ∑ v, if f v = i then w v else 0 := sum_filter _ _

theorem load_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (f : V → Fin k) (i : Fin k) :
    0 ≤ load w f i := sum_nonneg fun v _ => hw v

theorem exists_free {A : Finset (Fin k)} (h : #A < k) : ∃ c, c ∉ A := by
  by_contra! hA
  have : A = univ := by ext c; simp [hA c]
  simp [this] at h

theorem exists_proper (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) (hk : Δ < k) : ∃ f : V → Fin k, ProperColoring G f := by
  classical
  have key : ∀ s : Finset V, ∃ f : V → Fin k, ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → f u ≠ f v := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
    | insert a s ha ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨c, hc⟩ := exists_free (A := (G.neighborFinset a).image f) (by
        have h1 : #((G.neighborFinset a).image f) ≤ #(G.neighborFinset a) := card_image_le
        have h2 := hΔ a
        rw [G.card_neighborFinset_eq_degree] at h1
        omega)
      have hc' : ∀ v, G.Adj a v → c ≠ f v := fun v hv h =>
        hc (mem_image.2 ⟨v, by simpa using hv, h.symm⟩)
      refine ⟨Function.update f a c, ?_⟩
      intro u hu v hv huv
      by_cases h1 : u = a
      · subst h1
        have : v ≠ u := huv.ne'
        simpa [this] using hc' v huv
      · by_cases h2 : v = a
        · subst h2
          simpa [h1] using (hc' u huv.symm).symm
        · simpa [h1, h2] using
            hf u (by simpa [h1] using hu) v (by simpa [h2] using hv) huv
  obtain ⟨f, hf⟩ := key univ
  exact ⟨f, fun u v => hf u (mem_univ u) v (mem_univ v)⟩

theorem load_update [DecidableEq V] (w : V → ℝ) (f : V → Fin k) (x : V) (j i : Fin k) :
    load w (Function.update f x j) i =
      load w f i - (if f x = i then w x else 0) + (if j = i then w x else 0) := by
  have h : ∀ v, (if Function.update f x j v = i then w v else 0) =
      (if f v = i then w v else 0) - (if v = x then (if f x = i then w x else 0) else 0) +
        (if v = x then (if j = i then w x else 0) else 0) := by
    intro v
    by_cases h : v = x
    · subst h; simp
    · simp [h]
  simp only [load_eq, h, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]

theorem push {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (hk : Δ < k) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {f : V → Fin k} (hf : ProperColoring G f)
    {z : V} {c : Fin k} (hz : f z ≠ c) :
    ∃ g : V → Fin k, ProperColoring G g ∧ load w g c = load w f c - near G w f c z + w z ∧
      ∀ i, i ≠ c → load w f i - (if f z = i then w z else 0) ≤ load w g i := by
  classical
  have free : ∀ u, ∃ d : Fin k,
      G.Adj u z → d ≠ c ∧ ∀ v, G.Adj u v → v ≠ z → d ≠ f v := by
    intro u
    by_cases huz : G.Adj u z
    · obtain ⟨d, hd⟩ := exists_free (A := insert c (((G.neighborFinset u).erase z).image f)) (by
        have h1 := card_insert_le c (((G.neighborFinset u).erase z).image f)
        have h2 : #(((G.neighborFinset u).erase z).image f) ≤ #((G.neighborFinset u).erase z) :=
          card_image_le
        have h3 : #((G.neighborFinset u).erase z) = G.degree u - 1 := by
          rw [card_erase_of_mem (by simpa using huz), G.card_neighborFinset_eq_degree]
        have h4 := hΔ u
        have h5 : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).2 ⟨z, huz⟩
        omega)
      refine ⟨d, fun _ => ⟨fun h => hd (by simp [h]), fun v hv hvz h => hd ?_⟩⟩
      exact mem_insert_of_mem (mem_image.2 ⟨v, by simp [hvz, hv], h.symm⟩)
    · exact ⟨c, fun h => absurd h huz⟩
  choose d hd using free
  refine ⟨fun v => if v = z then c else if f v = c ∧ G.Adj v z then d v else f v, ?_, ?_, ?_⟩
  · have half : ∀ v, G.Adj v z → (if f v = c ∧ G.Adj v z then d v else f v) ≠ c := by
      intro v hv
      by_cases h : f v = c
      · simpa [h, hv] using (hd v hv).1
      · simp [h]
    intro u v huv
    by_cases h1 : u = z
    · subst h1
      simpa [huv.ne'] using (half v huv.symm).symm
    by_cases h2 : v = z
    · subst h2
      simpa [h1] using half u huv
    simp only [h1, h2, ite_false]
    by_cases h3 : f u = c ∧ G.Adj u z
    · by_cases h4 : f v = c ∧ G.Adj v z
      · exact absurd (h3.1.trans h4.1.symm) (hf u v huv)
      · rw [ite_eq_left h3, ite_eq_right h4]
        exact (hd u h3.2).2 v huv h2
    · by_cases h4 : f v = c ∧ G.Adj v z
      · rw [ite_eq_right h3, ite_eq_left h4]
        exact ((hd v h4.2).2 u huv.symm h1).symm
      · rw [ite_eq_right h3, ite_eq_right h4]
        exact hf u v huv
  · have h : ∀ v, (if (if v = z then c else if f v = c ∧ G.Adj v z then d v else f v) = c
        then w v else 0) = (if f v = c then w v else 0) -
          (if f v = c ∧ G.Adj v z then w v else 0) + (if v = z then w z else 0) := by
      intro v
      by_cases h1 : v = z
      · subst h1; simp [hz]
      · by_cases h2 : f v = c
        · by_cases h3 : G.Adj v z
          · simp [h1, h2, h3, (hd v h3).1]
          · simp [h1, h2, h3]
        · simp [h1, h2]
    simp only [load_eq, near, sum_filter, h, sum_add_distrib, sum_sub_distrib, sum_ite_eq',
      mem_univ, ite_true]
  · intro i hi
    have h : ∀ v, (if f v = i then w v else 0) -
        (if v = z then (if f z = i then w z else 0) else 0) ≤
          (if (if v = z then c else if f v = c ∧ G.Adj v z then d v else f v) = i
            then w v else 0) := by
      intro v
      have h0 := hw v
      by_cases h1 : v = z
      · subst h1; simp [hi.symm]
      · by_cases h2 : f v = c ∧ G.Adj v z
        · have : f v ≠ i := fun h => hi (h.symm.trans h2.1)
          simp only [h1, this, ite_false, sub_zero]
          split_ifs <;> first | exact h0 | exact le_refl _
        · simp only [h1, h2, ite_false, sub_zero, le_refl]
    have h2 := sum_le_sum fun v (_ : v ∈ univ) => h v
    simpa only [load_eq, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true] using h2

theorem exists_best (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) (hk : Δ < k) (w : V → ℝ) :
    ∃ (M : ℝ) (f : V → Fin k), ProperColoring G f ∧ (∀ i, M ≤ load w f i) ∧
      (∃ c, load w f c ≤ M) ∧ ∀ g : V → Fin k, ProperColoring G g → (∀ i, M ≤ load w g i) →
        cost w M f ≤ cost w M g := by
  classical
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨f₀, h₀⟩ := exists_proper G hΔ hk
  obtain ⟨f₁, h₁, hmax⟩ := exists_max_image ({f | ProperColoring G f} : Finset (V → Fin k))
    (fun f => univ.inf' hne (load w f)) ⟨f₀, by simpa using h₀⟩
  obtain ⟨f, hf, hmin⟩ := exists_min_image
    ({f | ProperColoring G f ∧ ∀ i, univ.inf' hne (load w f₁) ≤ load w f i} :
      Finset (V → Fin k)) (cost w (univ.inf' hne (load w f₁)))
    ⟨f₁, by simpa using ⟨by simpa using h₁, fun i => ⟨i, le_refl _⟩⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hf hmin hmax
  refine ⟨_, f, hf.1, hf.2, ?_, fun g hg hgM => hmin g ⟨hg, hgM⟩⟩
  obtain ⟨c, -, hc⟩ := exists_mem_eq_inf' hne (load w f)
  exact ⟨c, hc ▸ hmax f hf.1⟩

theorem no_gain {G : SimpleGraph V} {w : V → ℝ} {M : ℝ} {f : V → Fin k}
    (hM : ∀ i, M ≤ load w f i)
    (hbest : ∀ g : V → Fin k, ProperColoring G g → (∀ i, M ≤ load w g i) →
      cost w M f ≤ cost w M g)
    {c : Fin k} (hc : load w f c ≤ M) {g : V → Fin k} (hg : ProperColoring G g)
    (h0 : M < load w g c) (h : ∀ i, i ≠ c → load w f i ≤ load w g i ∨ M < load w g i) :
    False := by
  have hgM : ∀ i, M ≤ load w g i := by
    intro i
    by_cases hi : i = c
    · exact hi ▸ h0.le
    · exact (h i hi).elim (hM i).trans le_of_lt
  have hlow : low w M g ⊂ low w M f := by
    refine (ssubset_iff_of_subset ?_).2 ⟨c, by simpa [low] using hc, by simpa [low] using h0⟩
    intro i hi
    simp only [low, mem_filter, mem_univ, true_and] at hi ⊢
    have hic : i ≠ c := fun e => absurd h0 (not_lt.2 (e ▸ hi))
    exact (h i hic).elim (fun h => h.trans hi) fun h => absurd h (not_lt.2 hi)
  have h1 := card_lt_card hlow
  have h2 : #(bad w M g) ≤ Fintype.card V := card_le_univ _
  have h3 := hbest g hg hgM
  unfold cost at h3
  nlinarith

theorem swap_gain {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {M : ℝ} {f : V → Fin k}
    (hf : ProperColoring G f) (hM : ∀ i, M ≤ load w f i)
    (hbest : ∀ g : V → Fin k, ProperColoring G g → (∀ i, M ≤ load w g i) →
      cost w M f ≤ cost w M g)
    {x : V} (hx : ∀ v, f v = f x → M < load w f (f x) - w v) {j : Fin k}
    (hj : ∀ v, G.Adj x v → f v ≠ j) (hjx : f x ≠ j) {z : V} (hz : f z = j) :
    M < load w f j + w x - w z := by
  classical
  by_contra! hcon
  have hzx : z ≠ x := fun e => hjx (e ▸ hz)
  have hl := load_update w f x j
  have hg : ProperColoring G (Function.update f x j) := by
    intro u v huv
    by_cases h1 : u = x
    · subst h1
      simpa [huv.ne'] using (hj v huv).symm
    · by_cases h2 : v = x
      · subst h2
        simpa [h1] using hj u huv.symm
      · simpa [h1, h2] using hf u v huv
  have hlj : load w (Function.update f x j) j = load w f j + w x := by simp [hl, hjx]
  have hlx : load w (Function.update f x j) (f x) = load w f (f x) - w x := by
    simp [hl, hjx.symm]
  have hli : ∀ i, i ≠ f x → i ≠ j → load w (Function.update f x j) i = load w f i := by
    intro i h1 h2
    simp [hl, h1.symm, h2.symm]
  have hx0 := hx x rfl
  have hcmp : ∀ i, load w f i ≤ load w (Function.update f x j) i ∨
      M < load w (Function.update f x j) i := by
    intro i
    by_cases h1 : i = f x
    · right; rw [h1, hlx]; exact hx0
    · by_cases h2 : i = j
      · left; rw [h2, hlj]; linarith [hw x]
      · left; rw [hli i h1 h2]
  have hlow : low w M (Function.update f x j) ⊆ low w M f := by
    intro i hi
    simp only [low, mem_filter, mem_univ, true_and] at hi ⊢
    exact (hcmp i).elim (fun h => h.trans hi) fun h => absurd h (not_lt.2 hi)
  have hnot : ∀ v, Function.update f x j v = j → v ∉ bad w M (Function.update f x j) := by
    intro v hv hvb
    simp only [bad, mem_filter, mem_univ, true_and] at hvb
    have := hvb z (by rw [hv]; simp [hzx, hz])
    rw [hv, hlj] at this
    linarith
  have hbad : bad w M (Function.update f x j) ⊂ bad w M f := by
    refine (ssubset_iff_of_subset ?_).2 ⟨x, by simpa [bad] using hx, hnot x (by simp)⟩
    intro v hv
    have hvx : v ≠ x := fun e => hnot v (by simp [e]) hv
    have hvj : f v ≠ j := fun e => hnot v (by simpa [hvx] using e) hv
    by_cases h1 : f v = f x
    · simpa [bad, h1] using hx
    · simp only [bad, mem_filter, mem_univ, true_and] at hv ⊢
      intro u hu
      have hux : u ≠ x := fun e => h1 (e ▸ hu.symm)
      have := hv u (by simpa [hvx, hux] using hu)
      simpa [hvx, hli _ h1 hvj] using this
  have h1 := card_le_card hlow
  have h2 := card_lt_card hbad
  have h3 := hbest _ hg fun i => (hcmp i).elim (hM i).trans le_of_lt
  unfold cost at h3
  nlinarith

theorem sum_near (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (f : V → Fin k) (c : Fin k) :
    ∑ z, near G w f c z ≤ Δ * load w f c := by
  simp only [near, sum_filter]
  rw [sum_comm, load_eq, mul_sum]
  refine sum_le_sum fun v _ => ?_
  by_cases h : f v = c
  · have h1 : ∑ z, (if G.Adj v z then w v else 0) = G.degree v * w v := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← G.card_neighborFinset_eq_degree,
        G.neighborFinset_eq_filter]
    simp only [h, true_and, ite_true, h1]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hΔ v) (hw v)
  · simp [h]

theorem no_bad_class {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) (hk : Δ < k) (hk2 : 2 * Δ ≤ k) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) {M : ℝ} {f : V → Fin k} (hf : ProperColoring G f)
    (hM : ∀ i, M ≤ load w f i) {c : Fin k} (hc : load w f c ≤ M)
    (hbest : ∀ g : V → Fin k, ProperColoring G g → (∀ i, M ≤ load w g i) →
      cost w M f ≤ cost w M g)
    {p : Fin k} (hp : M < load w f p) (hbad : ∀ v, f v = p → M < load w f p - w v) :
    False := by
  classical
  have hM0 : 0 ≤ M := (load_nonneg hw f c).trans hc
  have hpc : p ≠ c := fun e => absurd hp (not_lt.2 (e ▸ hc))
  have hnear0 : ∀ z, 0 ≤ near G w f c z := fun z => sum_nonneg fun v _ => hw v
  have stepC : ∀ z, f z = p → w z ≤ near G w f c z := by
    intro z hz
    by_contra! hlt
    obtain ⟨g, hg, hgc, hgi⟩ := push hΔ hk hw hf (z := z) (c := c) (hz ▸ hpc)
    refine no_gain hM hbest hc hg (by linarith [hM c]) fun i hi => ?_
    have h1 := hgi i hi
    by_cases h : f z = i
    · right
      have h2 := hbad z hz
      rw [ite_eq_left h, ← h, hz] at h1
      rw [← h, hz]
      linarith
    · left
      simpa [h] using h1
  obtain ⟨x, hx, hwx⟩ : ∃ x, f x = p ∧ 0 < w x := by
    by_contra! h
    have : load w f p ≤ 0 := sum_nonpos fun v hv => h v (by simpa using hv)
    linarith
  have hxc : ∃ v, G.Adj x v ∧ f v = c := by
    by_contra! h
    have h1 : near G w f c x = 0 := by
      refine sum_eq_zero fun v hv => ?_
      simp only [mem_filter, mem_univ, true_and] at hv
      exact absurd hv.1 (h v hv.2.symm)
    linarith [stepC x hx]
  have step : ∀ z, (∀ v, G.Adj x v → f v ≠ f z) → w z ≤ near G w f c z := by
    intro z hzJ
    by_cases hzp : f z = p
    · exact stepC z hzp
    by_contra! hlt
    have hzc : f z ≠ c := by
      obtain ⟨v, hv, hvc⟩ := hxc
      exact fun e => hzJ v hv (hvc.trans e.symm)
    have hzx : z ≠ x := fun e => hzp (e ▸ hx)
    have hxz : f x ≠ f z := fun e => hzp (e.symm.trans hx)
    have hsw := swap_gain hw hf hM hbest (x := x) (by rw [hx]; exact hbad) hzJ hxz rfl
    have hl := load_update w f x (f z)
    have hf' : ProperColoring G (Function.update f x (f z)) := by
      intro u v huv
      by_cases h1 : u = x
      · subst h1
        simpa [huv.ne'] using (hzJ v huv).symm
      · by_cases h2 : v = x
        · subst h2
          simpa [h1] using hzJ u huv.symm
        · simpa [h1, h2] using hf u v huv
    have hfz : Function.update f x (f z) z = f z := by simp [hzx]
    have hnear : near G w (Function.update f x (f z)) c z = near G w f c z := by
      refine sum_congr (filter_congr fun v _ => ?_) fun _ _ => rfl
      by_cases h : v = x
      · subst h
        simp [hzc, hx, hpc]
      · simp [h]
    obtain ⟨g, hg, hgc, hgi⟩ := push hΔ hk hw hf' (z := z) (c := c) (by rw [hfz]; exact hzc)
    have hlc : load w (Function.update f x (f z)) c = load w f c := by
      simp [hl, hzc, hx, hpc]
    refine no_gain hM hbest hc hg (by rw [hgc, hnear, hlc]; linarith [hM c]) fun i hi => ?_
    have h1 := hgi i hi
    rw [hfz, hl, hx] at h1
    by_cases h : f z = i
    · right
      have h2 : p ≠ i := fun e => hzp (h.trans e.symm)
      rw [ite_eq_left h, ite_eq_left h, ite_eq_right h2, ← h] at h1
      rw [← h]
      linarith
    · by_cases h2 : p = i
      · right
        have h3 := hbad x hx
        rw [ite_eq_right h, ite_eq_right h, ite_eq_left h2, ← h2] at h1
        rw [← h2]
        linarith
      · left
        simpa [h, h2] using h1
  set T : Finset (Fin k) := univ \ (G.neighborFinset x).image f with hT
  have hTcard : Δ ≤ #T := by
    have h1 : #((G.neighborFinset x).image f) ≤ #(G.neighborFinset x) := card_image_le
    have h2 := hΔ x
    have h3 : #T = k - #((G.neighborFinset x).image f) := by
      rw [hT, card_sdiff_of_subset (subset_univ _)]; simp
    rw [G.card_neighborFinset_eq_degree] at h1
    omega
  have hTmem : ∀ i, i ∈ T ↔ ∀ v, G.Adj x v → f v ≠ i := by
    intro i
    simp [hT]
  have hpT : p ∈ T := (hTmem p).2 fun v hv e => hf x v hv (hx.trans e.symm)
  have h1 : (#T : ℝ) * M < ∑ i ∈ T, load w f i := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_lt_sum (fun i _ => hM i) ⟨p, hpT, hp⟩
  have h2 : ∑ i ∈ T, load w f i ≤ ∑ i ∈ T, ∑ z with f z = i, near G w f c z := by
    refine sum_le_sum fun i hi => sum_le_sum fun z hz => step z ?_
    simp only [mem_filter, mem_univ, true_and] at hz
    rw [hz]
    exact (hTmem i).1 hi
  have h3 : ∑ i ∈ T, ∑ z with f z = i, near G w f c z ≤
      ∑ i, ∑ z with f z = i, near G w f c z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sum_nonneg fun z _ => hnear0 z
  have h4 : ∑ i, ∑ z with f z = i, near G w f c z = ∑ z, near G w f c z :=
    sum_fiberwise _ _ _
  have h5 := sum_near G hΔ hw f c
  have h6 : (Δ : ℝ) * load w f c ≤ Δ * M := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  have h7 : (Δ : ℝ) * M ≤ #T * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hTcard) hM0
  linarith

theorem equitable_up_to_one {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (Δ k : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hk : 1 ≤ k) (hk2 : 2 * Δ ≤ k) :
    ∃ C : G.Coloring (Fin k), ∀ i j : Fin k, (∃ v, C v = i) →
      ∃ v, C v = i ∧ (∑ u with C u = i, w u) - w v ≤ ∑ u with C u = j, w u := by
  have hlt : Δ < k := by omega
  obtain ⟨M, f, hf, hM, ⟨c, hc⟩, hbest⟩ := exists_best G hΔ hlt w
  refine ⟨SimpleGraph.Coloring.mk f fun {u v} h => hf u v h, ?_⟩
  by_contra! hcon
  obtain ⟨i, j, ⟨v, hv⟩, hij⟩ := hcon
  have hbad : ∀ v, f v = i → M < load w f i - w v := fun v hv =>
    (hM j).trans_lt (hij v hv)
  exact no_bad_class hΔ hlt hk2 hw hf hM hc hbest
    (by linarith [hbad v hv, hw v]) hbad

end Erdos914.EquitableUpToOne
