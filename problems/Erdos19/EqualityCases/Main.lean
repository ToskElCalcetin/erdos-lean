import Mathlib

open Finset

namespace Erdos19.EqualityCases

universe u

variable {V : Type u}

def IsLinearSpace (H : Finset (Finset V)) : Prop :=
  (∀ e ∈ H, 2 ≤ #e) ∧ ∀ u v : V, u ≠ v → ∃! e, e ∈ H ∧ u ∈ e ∧ v ∈ e

def largeLines (H : Finset (Finset V)) : Finset (Finset V) :=
  {e ∈ H | 3 ≤ #e}

def LineColorable (H : Finset (Finset V)) (m : ℕ) : Prop :=
  ∃ c : {e // e ∈ H} → Fin m, ∀ e f, e ≠ f → ¬ Disjoint e.1 f.1 → c e ≠ c f

noncomputable def lineChromaticIndex (H : Finset (Finset V)) : ℕ :=
  sInf {m | LineColorable H m}

variable [Fintype V] [DecidableEq V]

def half (n p : ℕ) : ℕ :=
  if p % 2 = 0 then p / 2 else if p = 1 then 0 else n - 1 - p / 2

def total (n p q : ℕ) : ℕ :=
  half n (if p = 0 then q else p) + half n (if q = 0 then p else q)

def base (n p q : ℕ) : ℕ :=
  if total n p q < n - 1 then total n p q else total n p q - (n - 1)

lemma base_comm (n p q : ℕ) : base n p q = base n q p := by
  have h : total n p q = total n q p := by
    unfold total
    exact add_comm _ _
  unfold base
  rw [h]

lemma half_lt {n p : ℕ} (hn : n % 2 = 0) (hp : p < n) : half n p < n - 1 := by
  unfold half
  split_ifs <;> omega

lemma half_inj {n p q : ℕ} (hn : n % 2 = 0) (hp : p < n) (hq : q < n) (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (h : half n p = half n q) : p = q := by
  unfold half at h
  split_ifs at h <;> omega

lemma base_lt {n p q : ℕ} (hn : n % 2 = 0) (hp : p < n) (hq : q < n) : base n p q < n - 1 := by
  unfold base total half
  split_ifs <;> omega

lemma base_inj {n p q r : ℕ} (hn : n % 2 = 0) (hp : p < n) (hq : q < n) (hr : r < n)
    (hpq : p ≠ q) (hpr : p ≠ r) (h : base n p q = base n p r) : q = r := by
  have a := half_lt hn hp
  have b := half_lt hn hq
  have c := half_lt hn hr
  have i := fun x y => half_inj hn hq hr x y
  have j := fun x y => half_inj hn hq hp x y
  have k := fun x y => half_inj hn hr hp x y
  unfold base total at h
  split_ifs at h <;> omega

lemma base_zero {n p q : ℕ} (hn : n % 2 = 0) (hp : p < n) (hq : q < n)
    (h : base n p q = 0) : p / 2 = q / 2 ∨ p = q := by
  unfold base total half at h
  split_ifs at h <;> omega

lemma base_one {n p q : ℕ} (hn : n % 2 = 0) (h4 : 4 ≤ n) (hp : p < n) (hq : q < n)
    (h : base n p q = 1) :
    (p + 1) / 2 = (q + 1) / 2 ∨ (p = 0 ∧ q = n - 1) ∨ (p = n - 1 ∧ q = 0) := by
  unfold base total half at h
  split_ifs at h <;> omega

lemma base_two {n p q : ℕ} (hn : n % 2 = 0) (h4 : 4 ≤ n) (hp : p < n) (hq : q < n)
    (h : base n p q = 2) : (p = 0 → q = 2) ∧ (p = n - 1 → q = n - 3) := by
  unfold base total half at h
  split_ifs at h <;> omega

omit [DecidableEq V] in
lemma exists_pos (key : V → ℕ) :
    ∃ pos : V → ℕ, Function.Injective pos ∧ (∀ v, pos v < Fintype.card V) ∧
      (∀ i < Fintype.card V, ∃ v, pos v = i) ∧
      ∀ k v, key v ≤ k ↔ pos v < #{w | key w ≤ k} := by
  let e := Fintype.equivFin V
  let f : Fin (Fintype.card V) → ℕ := fun i => key (e.symm i)
  let s := Tuple.sort f
  refine ⟨fun v => (s.symm (e v)).val, ?_, fun v => (s.symm (e v)).isLt, ?_, ?_⟩
  · intro u v h
    exact e.injective (s.symm.injective (Fin.ext h))
  · intro i hi
    exact ⟨e.symm (s ⟨i, hi⟩), by simp⟩
  · intro k v
    have h := Tuple.lt_card_le_iff_apply_le_of_monotone (f := f ∘ s) (a := k)
      (j := s.symm (e v)) (Tuple.monotone_sort f)
    have hc : #{i | (f ∘ s) i ≤ k} = #{w | key w ≤ k} := by
      refine Finset.card_equiv (s.trans e.symm) ?_
      intro i
      simp [f]
    rw [hc] at h
    rw [h]
    simp [f]

def IsLinear (H : Finset (Finset V)) : Prop :=
  (∀ e ∈ H, 2 ≤ #e) ∧ ∀ e ∈ H, ∀ f ∈ H, ∀ u v : V, u ≠ v → u ∈ e → v ∈ e → u ∈ f → v ∈ f → e = f

def Inside (H : Finset (Finset V)) (u v : V) : Prop :=
  ∃ L ∈ largeLines H, u ∈ L ∧ v ∈ L

omit [Fintype V] [DecidableEq V] in
lemma IsLinearSpace.isLinear {H : Finset (Finset V)} (h : IsLinearSpace H) : IsLinear H := by
  refine ⟨h.1, fun e he f hf u v huv hu hv hu' hv' => ?_⟩
  exact (h.2 u v huv).unique ⟨he, hu, hv⟩ ⟨hf, hu', hv'⟩

omit [Fintype V] in
lemma not_inside {H : Finset (Finset V)} (h : IsLinear H) {u v : V} (huv : u ≠ v)
    (hp : {u, v} ∈ H) : ¬ Inside H u v := by
  rintro ⟨L, hL, hu, hv⟩
  have hL' := (mem_filter.1 hL)
  have := h.2 L hL'.1 _ hp u v huv hu hv (by simp) (by simp)
  have h3 := hL'.2
  rw [this, card_pair huv] at h3
  omega

omit [Fintype V] in
lemma pair_of_small {H : Finset (Finset V)} (h : IsLinear H) {e : Finset V} (he : e ∈ H)
    (hs : e ∉ largeLines H) {u : V} (hu : u ∈ e) : ∃ v, u ≠ v ∧ e = {u, v} := by
  have h2 := h.1 e he
  have h3 : ¬ 3 ≤ #e := fun h3 => hs (mem_filter.2 ⟨he, h3⟩)
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (by omega : #e = 2)
  rcases mem_insert.1 hu with rfl | hu
  · exact ⟨y, hxy, rfl⟩
  · rw [mem_singleton.1 hu]
    exact ⟨x, hxy.symm, pair_comm _ _⟩

omit [Fintype V] in
lemma colorable_of_pairs {H : Finset (Finset V)} (h : IsLinear H) {m : ℕ} (t : Finset V → ℕ)
    (r : V → V → ℕ) (hr : ∀ u v, r u v = r v u) (ht : ∀ L ∈ largeLines H, t L < m)
    (hrm : ∀ u v, u ≠ v → r u v < m)
    (hLL : ∀ L ∈ largeLines H, ∀ K ∈ largeLines H, L ≠ K → ¬ Disjoint L K → t L ≠ t K)
    (hLp : ∀ L ∈ largeLines H, ∀ u ∈ L, ∀ v, u ≠ v → ¬ Inside H u v → r u v ≠ t L)
    (hpp : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → ¬ Inside H u v → ¬ Inside H u w → r u v ≠ r u w) :
    LineColorable H m := by
  have hc : ∀ e : Finset V, ∃ k : ℕ, (e ∈ largeLines H → k = t e) ∧
      (e ∉ largeLines H → ∀ u v, u ≠ v → e = {u, v} → k = r u v) := by
    intro e
    by_cases he : e ∈ largeLines H
    · exact ⟨t e, fun _ => rfl, fun h => absurd he h⟩
    · by_cases h2 : ∃ u v, u ≠ v ∧ e = {u, v}
      · obtain ⟨u, v, huv, rfl⟩ := h2
        refine ⟨r u v, fun h => absurd h he, fun _ x y hxy hp => ?_⟩
        have hx : x ∈ ({u, v} : Finset V) := by rw [hp]; simp
        have hy : y ∈ ({u, v} : Finset V) := by rw [hp]; simp
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · rfl
        · exact hr _ _
        · exact absurd rfl hxy
      · exact ⟨0, fun h => absurd h he, fun _ u v huv hp => absurd ⟨u, v, huv, hp⟩ h2⟩
  choose c hc1 hc2 using hc
  have hlt : ∀ e ∈ H, c e < m := by
    intro e he
    by_cases hL : e ∈ largeLines H
    · rw [hc1 e hL]
      exact ht e hL
    · obtain ⟨u, hu⟩ : e.Nonempty := card_pos.1 (by have := h.1 e he; omega)
      obtain ⟨v, huv, hp⟩ := pair_of_small h he hL hu
      rw [hc2 e hL u v huv hp]
      exact hrm u v huv
  refine ⟨fun e => ⟨c e.1, hlt e.1 e.2⟩, ?_⟩
  rintro ⟨e, he⟩ ⟨f, hf⟩ hef hd hceq
  have hef' : e ≠ f := fun h => hef (Subtype.ext h)
  have hceq' : c e = c f := congrArg Fin.val hceq
  obtain ⟨u, hue, huf⟩ := not_disjoint_iff.1 hd
  by_cases hL : e ∈ largeLines H <;> by_cases hK : f ∈ largeLines H
  · rw [hc1 e hL, hc1 f hK] at hceq'
    exact hLL e hL f hK hef' hd hceq'
  · obtain ⟨v, huv, rfl⟩ := pair_of_small h hf hK huf
    rw [hc1 e hL, hc2 _ hK u v huv rfl] at hceq'
    exact hLp e hL u hue v huv (not_inside h huv hf) hceq'.symm
  · obtain ⟨v, huv, rfl⟩ := pair_of_small h he hL hue
    rw [hc1 f hK, hc2 _ hL u v huv rfl] at hceq'
    exact hLp f hK u huf v huv (not_inside h huv he) hceq'
  · obtain ⟨v, huv, rfl⟩ := pair_of_small h he hL hue
    obtain ⟨w, huw, rfl⟩ := pair_of_small h hf hK huf
    rw [hc2 _ hL u v huv rfl, hc2 _ hK u w huw rfl] at hceq'
    exact hpp u v w huv huw (fun hvw => hef' (by rw [hvw])) (not_inside h huv he)
      (not_inside h huw hf) hceq'

open Classical in
noncomputable def moved (n T : ℕ) (w : Prop) (p q : ℕ) : ℕ :=
  if p / 2 = q / 2 ∧ p < T ∧ q < T then 1
  else if w ∧ ((p = 0 ∧ q = n - 1) ∨ (p = n - 1 ∧ q = 0)) then 2
  else base n p q

lemma moved_comm (n T : ℕ) (w : Prop) (p q : ℕ) : moved n T w p q = moved n T w q p := by
  unfold moved
  rw [base_comm n p q]
  congr 1
  · exact propext ⟨fun h => ⟨h.1.symm, h.2.2, h.2.1⟩, fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  · congr 1
    exact propext ⟨fun h => ⟨h.1, h.2.symm.imp And.symm And.symm⟩,
      fun h => ⟨h.1, h.2.symm.imp And.symm And.symm⟩⟩

omit [Fintype V] in
lemma layout {H : Finset (Finset V)} (h : IsLinear H) {n : ℕ} (hn : n % 2 = 0) (h4 : 4 ≤ n)
    (pos : V → ℕ) (hinj : Function.Injective pos) (hlt : ∀ v, pos v < n)
    (t : Finset V → ℕ) (T : ℕ) (w : Prop)
    (ht : ∀ L ∈ largeLines H, t L = 0 ∨ t L = 1)
    (hLL : ∀ L ∈ largeLines H, ∀ K ∈ largeLines H, L ≠ K → ¬ Disjoint L K → t L ≠ t K)
    (h0 : ∀ L ∈ largeLines H, t L = 0 → ∀ u ∈ L, ∀ v, u ≠ v → pos u / 2 = pos v / 2 →
      Inside H u v ∨ (pos u < T ∧ pos v < T))
    (h1 : ∀ L ∈ largeLines H, t L = 1 → ∀ u ∈ L, T ≤ pos u ∧
      (∀ v, u ≠ v → (pos u + 1) / 2 = (pos v + 1) / 2 → Inside H u v) ∧
      (∀ v, (pos u = 0 ∧ pos v = n - 1) ∨ (pos u = n - 1 ∧ pos v = 0) → w ∨ Inside H u v))
    (hs : ∀ u v, pos u / 2 = pos v / 2 → u ≠ v → pos u < T → pos v < T → ¬ Inside H u v →
      0 < pos u ∧ pos u < n - 1 ∧
      ∀ x, u ≠ x → (pos u + 1) / 2 = (pos x + 1) / 2 → Inside H u x)
    (hw : w → T < n ∧ (∀ u v, pos u = 0 → pos v = 2 → Inside H u v) ∧
      ∀ u v, pos u = n - 1 → pos v = n - 3 → Inside H u v) :
    LineColorable H (n - 1) := by
  have hne : ∀ u v, u ≠ v → pos u ≠ pos v := fun u v huv he => huv (hinj he)
  refine colorable_of_pairs h t (fun u v => moved n T w (pos u) (pos v))
    (fun u v => moved_comm _ _ _ _ _) ?_ ?_ hLL ?_ ?_
  · intro L hL
    have := ht L hL
    omega
  · intro u v huv
    have := base_lt hn (hlt u) (hlt v)
    unfold moved
    split_ifs <;> omega
  · intro L hL u hu v huv hD he
    have hnp := hne u v huv
    have hu' := hlt u
    have hv' := hlt v
    unfold moved at he
    rcases ht L hL with htL | htL <;> rw [htL] at he
    · split_ifs at he with c1 c2
      rcases base_zero hn (hlt u) (hlt v) he with h5 | h5
      · rcases h0 L hL htL u hu v huv h5 with h6 | h6
        · exact hD h6
        · exact c1 ⟨h5, h6⟩
      · exact hnp h5
    · obtain ⟨a1, a2, a3⟩ := h1 L hL htL u hu
      split_ifs at he with c1 c2
      · omega
      · omega
      · rcases base_one hn h4 (hlt u) (hlt v) he with h5 | h5
        · exact hD (a2 v huv h5)
        · rcases a3 v h5 with h6 | h6
          · exact c2 ⟨h6, h5⟩
          · exact hD h6
  · have key : ∀ u v x, u ≠ v → u ≠ x → ¬ Inside H u v → ¬ Inside H u x →
        pos u / 2 = pos v / 2 ∧ pos u < T ∧ pos v < T →
        moved n T w (pos u) (pos x) = 1 → v = x := by
      intro u v x huv hux hD hD' c1 he
      obtain ⟨b1, b2, b3⟩ := hs u v c1.1 huv c1.2.1 c1.2.2 hD
      have := hne u v huv
      have := hne u x hux
      unfold moved at he
      split_ifs at he with c2 c3
      · exact hinj (by omega)
      · omega
      · rcases base_one hn h4 (hlt u) (hlt x) he with h5 | h5
        · exact absurd (b3 x hux h5) hD'
        · omega
    have key2 : ∀ u v x, u ≠ v → u ≠ x → ¬ Inside H u v → ¬ Inside H u x →
        w ∧ ((pos u = 0 ∧ pos v = n - 1) ∨ (pos u = n - 1 ∧ pos v = 0)) →
        moved n T w (pos u) (pos x) = 2 → v = x := by
      intro u v x huv hux hD hD' c1 he
      obtain ⟨b1, b2, b3⟩ := hw c1.1
      unfold moved at he
      split_ifs at he with c2 c3
      · omega
      · exact hinj (by omega)
      · have h5 := base_two hn h4 (hlt u) (hlt x) he
        rcases c1.2 with h6 | h6
        · exact absurd (b2 u x h6.1 (h5.1 h6.1)) hD'
        · exact absurd (b3 u x h6.1 (h5.2 h6.1)) hD'
    intro u v x huv hux hvx hD hD' he
    have he' : moved n T w (pos u) (pos v) = moved n T w (pos u) (pos x) := he
    by_cases c1 : pos u / 2 = pos v / 2 ∧ pos u < T ∧ pos v < T
    · exact hvx (key u v x huv hux hD hD' c1 (by rw [← he']; unfold moved; rw [ite_eq_left c1]))
    by_cases d1 : pos u / 2 = pos x / 2 ∧ pos u < T ∧ pos x < T
    · exact hvx (key u x v hux huv hD' hD d1 (by rw [he']; unfold moved; rw [ite_eq_left d1])).symm
    by_cases c2 : w ∧ ((pos u = 0 ∧ pos v = n - 1) ∨ (pos u = n - 1 ∧ pos v = 0))
    · exact hvx (key2 u v x huv hux hD hD' c2
        (by rw [← he']; unfold moved; rw [ite_eq_right c1, ite_eq_left c2]))
    by_cases d2 : w ∧ ((pos u = 0 ∧ pos x = n - 1) ∨ (pos u = n - 1 ∧ pos x = 0))
    · exact hvx (key2 u x v hux huv hD' hD d2
        (by rw [he']; unfold moved; rw [ite_eq_right d1, ite_eq_left d2])).symm
    unfold moved at he'
    rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right d1, ite_eq_right d2] at he'
    exact hvx (hinj (base_inj hn (hlt u) (hlt v) (hlt x) (hne u v huv) (hne u x hux) he'))

omit [Fintype V] [DecidableEq V] in
lemma far_up {K : Finset V} (h3 : 3 ≤ #K) {pos : V → ℕ} (hinj : Function.Injective pos) {a : ℕ}
    (hm : ∀ y ∈ K, a ≤ pos y) : ∃ y ∈ K, a + 2 ≤ pos y := by
  by_contra hc
  push Not at hc
  have h1 : K.image pos ⊆ {a, a + 1} := by
    intro i hi
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hi
    have h2 := hm y hy
    have h4 := hc y hy
    simp only [mem_insert, mem_singleton]
    omega
  have h2 := card_le_card h1
  rw [card_image_of_injective _ hinj, card_pair (by omega)] at h2
  omega

omit [Fintype V] [DecidableEq V] in
lemma far_down {K : Finset V} (h3 : 3 ≤ #K) {pos : V → ℕ} (hinj : Function.Injective pos) {a : ℕ}
    (hm : ∀ y ∈ K, pos y ≤ a) : ∃ y ∈ K, pos y + 2 ≤ a := by
  by_contra hc
  push Not at hc
  have h1 : K.image pos ⊆ {a - 1, a} := by
    intro i hi
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hi
    have h2 := hm y hy
    have h4 := hc y hy
    simp only [mem_insert, mem_singleton]
    omega
  have h2 := (card_le_card h1).trans card_le_two
  rw [card_image_of_injective _ hinj] at h2
  omega

lemma exists_key {S : Finset (Finset V)} {L : Finset V}
    (hd : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) (hL : ∀ A ∈ S, Disjoint A L) :
    ∃ (key : V → ℕ) (M : ℕ) (f : Finset V → ℕ), Function.Injective f ∧ (∀ A, f A < M) ∧
      (∀ v ∈ L, key v = M + 1) ∧ (∀ A ∈ S, ∀ v ∈ A, key v = f A) ∧
      ∀ v, v ∉ L → (∀ A ∈ S, v ∉ A) → key v = M := by
  classical
  refine ⟨fun v => if v ∈ L then Fintype.card (Finset V) + 1 else
    if hv : ∃ A ∈ S, v ∈ A then Fintype.equivFin (Finset V) hv.choose
    else Fintype.card (Finset V), Fintype.card (Finset V), fun A => Fintype.equivFin (Finset V) A,
    fun A B h => (Fintype.equivFin _).injective (Fin.ext h), fun A => Fin.isLt _, ?_, ?_, ?_⟩
  · intro v hv
    simp [hv]
  · intro A hA v hv
    have h1 : v ∉ L := fun h => disjoint_left.1 (hL A hA) hv h
    have h2 : ∃ A ∈ S, v ∈ A := ⟨A, hA, hv⟩
    have h3 : h2.choose = A := by
      by_contra hne
      exact disjoint_left.1 (hd _ h2.choose_spec.1 A hA hne) h2.choose_spec.2 hv
    simp only [h1, ite_false, h2, dite_eq_left]
    rw [h3]
  · intro v hv h
    have h2 : ¬ ∃ A ∈ S, v ∈ A := fun ⟨A, hA, hvA⟩ => h A hA hvA
    simp only [hv, ite_false, h2, dite_eq_right, not_false_eq_true]

lemma disjoint_case {H : Finset (Finset V)} (h : IsLinear H) {n : ℕ} (hV : Fintype.card V = n)
    (hn : n % 2 = 0) (h4 : 4 ≤ n)
    (hd : ∀ A ∈ largeLines H, ∀ B ∈ largeLines H, A ≠ B → Disjoint A B) (L : Finset V)
    (hL : L = ∅ ∨ (L ∈ largeLines H ∧ #L % 2 = 1 ∧ ∃ K ∈ largeLines H, K ≠ L))
    (hS : (∑ K ∈ (largeLines H).erase L, #K) % 2 = 0) : LineColorable H (n - 1) := by
  have hdL : ∀ A ∈ (largeLines H).erase L, Disjoint A L := by
    intro A hA
    rcases hL with rfl | hL
    · exact disjoint_empty_right _
    · exact hd A (mem_of_mem_erase hA) L hL.1 (ne_of_mem_erase hA)
  have hdS : ∀ A ∈ (largeLines H).erase L, ∀ B ∈ (largeLines H).erase L, A ≠ B → Disjoint A B :=
    fun A hA B hB => hd A (mem_of_mem_erase hA) B (mem_of_mem_erase hB)
  obtain ⟨key, M, f, hf, hfM, k1, k2, k3⟩ := exists_key hdS hdL
  obtain ⟨pos, hinj, hlt, -, hk⟩ := exists_pos key
  rw [hV] at hlt
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (hfM ∅)
  have hcov : ∀ v, key v < M → ∃ A ∈ (largeLines H).erase L, v ∈ A := by
    intro v hv
    by_contra hc
    push Not at hc
    by_cases hvL : v ∈ L
    · have := k1 v hvL
      omega
    · have := k3 v hvL hc
      omega
  have hTcard : #{w | key w ≤ M - 1} = ∑ K ∈ (largeLines H).erase L, #K := by
    rw [← card_biUnion (t := fun K => K) hdS]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · intro hv
      exact hcov v (by omega)
    · rintro ⟨A, hA, hv⟩
      have h1 := k2 A hA v hv
      have h2 := hfM A
      omega
  have hUcard : #{w | key w ≤ M} = n - #L := by
    rw [← hV, ← card_compl]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_compl]
    constructor
    · intro hv hvL
      have := k1 v hvL
      omega
    · intro hvL
      by_cases hc : key v < M
      · exact hc.le
      · refine (k3 v hvL fun A hA hv => hc ?_).le
        rw [k2 A hA v hv]
        exact hfM A
  have hT := fun v => hk (M - 1) v
  have hU := fun v => hk M v
  rw [hTcard] at hT
  rw [hUcard] at hU
  generalize (∑ K ∈ (largeLines H).erase L, #K) = T at hS hT hTcard
  have hTU : T ≤ n - #L := by
    rw [← hTcard, ← hUcard]
    refine card_le_card fun v hv => ?_
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    omega
  have hLn : #L ≤ n := hV ▸ card_le_univ L
  have hmemL : ∀ v, v ∈ L ↔ n - #L ≤ pos v := by
    intro v
    constructor
    · intro hv
      have h1 := k1 v hv
      have h2 := hU v
      omega
    · intro hv
      by_contra hvL
      have h2 := hU v
      by_cases hc : key v < M
      · omega
      · have : key v = M := k3 v hvL fun A hA hvA => hc (by rw [k2 A hA v hvA]; exact hfM A)
        omega
  have hmemT : ∀ v, pos v < T ↔ ∃ A ∈ (largeLines H).erase L, v ∈ A := by
    intro v
    rw [← hT v]
    constructor
    · intro hv
      exact hcov v (by omega)
    · rintro ⟨A, hA, hv⟩
      have h1 := k2 A hA v hv
      have h2 := hfM A
      omega
  have hmono : ∀ u v, pos u ≤ pos v → key u ≤ key v := by
    intro u v huv
    exact (hk (key v) u).2 (lt_of_le_of_lt huv ((hk (key v) v).1 le_rfl))
  have hconv : ∀ A ∈ (largeLines H).erase L, ∀ x ∈ A, ∀ y ∈ A, ∀ z, pos x ≤ pos z →
      pos z ≤ pos y → z ∈ A := by
    intro A hA x hx y hy z h1 h2
    have h3 := hmono _ _ h1
    have h5 := hmono _ _ h2
    rw [k2 A hA x hx] at h3
    rw [k2 A hA y hy] at h5
    have h6 := hfM A
    obtain ⟨B, hB, hz⟩ := hcov z (by omega)
    rw [k2 B hB z hz] at h3 h5
    rw [hf (le_antisymm h3 h5)]
    exact hz
  have hbig : ∀ A ∈ (largeLines H).erase L, 3 ≤ #A := fun A hA =>
    (mem_filter.1 (mem_of_mem_erase hA)).2
  have hin : ∀ A ∈ (largeLines H).erase L, ∀ x ∈ A, ∀ y ∈ A, Inside H x y :=
    fun A hA x hx y hy => ⟨A, mem_of_mem_erase hA, hx, hy⟩
  refine layout h hn h4 pos hinj hlt (fun K => if K = L then 1 else 0) T (L ≠ ∅) ?_ ?_ ?_ ?_ ?_ ?_
  · intro K _
    by_cases hK : K = L <;> simp [hK]
  · intro A hA B hB hAB hnd
    exact absurd (hd A hA B hB hAB) hnd
  · intro A hA htA u hu v _ huv
    have hAL : A ≠ L := by
      intro hc
      simp [hc] at htA
    have h1 : pos u < T := (hmemT u).2 ⟨A, mem_erase.2 ⟨hAL, hA⟩, hu⟩
    exact Or.inr ⟨h1, by omega⟩
  · intro A hA htA u hu
    have hAL : A = L := by
      by_contra hc
      simp [hc] at htA
    subst hAL
    have h3 := (mem_filter.1 hA).2
    rcases hL with hL | hL
    · rw [hL, card_empty] at h3
      omega
    have h1 := (hmemL u).1 hu
    refine ⟨by omega, fun v _ huv => ⟨A, hA, hu, (hmemL v).2 (by omega)⟩, fun v _ => Or.inl ?_⟩
    rintro rfl
    simp at hu
  · intro u v huv hne hu hv hD
    obtain ⟨A, hA, huA⟩ := (hmemT u).1 hu
    have hvA : v ∉ A := fun hc => hD (hin A hA u huA v hc)
    have hne' : pos u ≠ pos v := fun hc => hne (hinj hc)
    have hv' := hlt v
    rcases Nat.lt_or_ge (pos u) (pos v) with hl | hl
    · obtain ⟨y, hy, hy2⟩ := far_down (hbig A hA) hinj (a := pos u) (by
        intro y hy
        by_contra hc
        exact hvA (hconv A hA u huA y hy v (by omega) (by omega)))
      exact ⟨by omega, by omega, fun x _ hx =>
        hin A hA u huA x (hconv A hA y hy u huA x (by omega) (by omega))⟩
    · obtain ⟨y, hy, hy2⟩ := far_up (hbig A hA) hinj (a := pos u) (by
        intro y hy
        by_contra hc
        exact hvA (hconv A hA y hy u huA v (by omega) (by omega)))
      have hy' := hlt y
      exact ⟨by omega, by omega, fun x _ hx =>
        hin A hA u huA x (hconv A hA u huA y hy x (by omega) (by omega))⟩
  · intro hne
    rcases hL with hL | ⟨hL, hLodd, K, hK, hKL⟩
    · exact absurd hL hne
    have h3 := (mem_filter.1 hL).2
    refine ⟨by omega, fun u v hu hv => ?_, fun u v hu hv => ?_⟩
    · have hKe : K ∈ (largeLines H).erase L := mem_erase.2 ⟨hKL, hK⟩
      obtain ⟨x, hx⟩ : K.Nonempty := card_pos.1 (by have := hbig K hKe; omega)
      have h1 := (hmemT x).2 ⟨K, hKe, hx⟩
      obtain ⟨A, hA, huA⟩ := (hmemT u).1 (by omega)
      obtain ⟨y, hy, hy2⟩ := far_up (hbig A hA) hinj (a := 0) (fun _ _ => Nat.zero_le _)
      exact hin A hA u huA v (hconv A hA u huA y hy v (by omega) (by omega))
    · exact ⟨L, hL, (hmemL u).2 (by omega), (hmemL v).2 (by omega)⟩

omit [DecidableEq V] in
lemma mem_iff_pos {key pos : V → ℕ} (hk : ∀ k v, key v ≤ k ↔ pos v < #{w | key w ≤ k}) {k c : ℕ}
    {S : Finset V} (hS : ∀ v, key v ≤ k ↔ v ∈ S) (hc : #S = c) (v : V) : v ∈ S ↔ pos v < c := by
  have h1 : ({w | key w ≤ k} : Finset V) = S := by
    ext w
    simp [hS w]
  rw [← hS v, hk k v, h1, hc]

lemma touching_near {H : Finset (Finset V)} (h : IsLinear H) {n : ℕ} (hV : Fintype.card V = n)
    (hn : n % 2 = 0) {A B : Finset V} (hAB : largeLines H = {A, B}) (hne : A ≠ B) {z : V}
    (hzA : z ∈ A) (hzB : z ∈ B) (hz : ∀ v, v ∈ A → v ∈ B → v = z)
    (hpar : #A % 2 = #B % 2 ∨ (#A % 2 = 0 ∧ #B % 2 = 1 ∧ n ≤ #A + #B)) :
    LineColorable H (n - 1) := by
  have hA : A ∈ largeLines H := by simp [hAB]
  have hB : B ∈ largeLines H := by simp [hAB]
  have hA3 := (mem_filter.1 hA).2
  have hB3 := (mem_filter.1 hB).2
  have hint : A ∩ B = {z} := by
    ext v
    simp only [mem_inter, mem_singleton]
    exact ⟨fun hv => hz v hv.1 hv.2, fun hv => hv ▸ ⟨hzA, hzB⟩⟩
  have hun : #(A ∪ B) + 1 = #A + #B := by
    rw [← card_union_add_card_inter, hint, card_singleton]
  have hle : #(A ∪ B) ≤ n := hV ▸ card_le_univ _
  obtain ⟨key, hkey⟩ : ∃ key : V → ℕ, ∀ v, key v =
      if v = z then 1 else if v ∈ A then 0 else if v ∈ B then 2 else 3 := ⟨_, fun _ => rfl⟩
  have c0 : ∀ v, key v ≤ 0 ↔ v ∈ A.erase z := by
    intro v
    rw [hkey v, mem_erase]
    split_ifs <;> grind
  have c1 : ∀ v, key v ≤ 1 ↔ v ∈ A := by
    intro v
    rw [hkey v]
    split_ifs <;> grind
  have c2 : ∀ v, key v ≤ 2 ↔ v ∈ A ∪ B := by
    intro v
    rw [hkey v, mem_union]
    split_ifs <;> grind
  obtain ⟨pos, hinj, hlt, -, hk⟩ := exists_pos key
  rw [hV] at hlt
  have m0 := mem_iff_pos hk c0 (card_erase_of_mem hzA)
  have mA := mem_iff_pos hk c1 rfl
  have m2 := mem_iff_pos hk c2 rfl
  have mB : ∀ v, v ∈ B ↔ #A - 1 ≤ pos v ∧ pos v < #(A ∪ B) := by
    intro v
    rw [← not_lt, ← m0 v, ← m2 v, mem_erase, mem_union]
    have := hz v
    by_cases hv : v = z
    · simp [hv, hzB]
    · tauto
  clear c0 c1 c2 m0 m2 hk hkey
  refine layout h hn (by omega) pos hinj hlt (fun K => if K = A then 0 else 1) 0
    (#A % 2 ≠ #B % 2) ?_ ?_ ?_ ?_ ?_ ?_
  · intro K _
    by_cases hK : K = A <;> simp [hK]
  · intro K hK L hL hKL _
    simp only [hAB, mem_insert, mem_singleton] at hK hL
    rcases hK with rfl | rfl <;> rcases hL with rfl | rfl <;>
      first | exact absurd rfl hKL | simp [hKL, hKL.symm]
  · intro K hK htK u hu v huv hp
    have hKA : K = A := by
      by_contra hc
      simp [hc] at htK
    subst hKA
    left
    have h1 := (mA u).1 hu
    have h2 : pos u ≠ pos v := fun hc => huv (hinj hc)
    by_cases h3 : pos v < #K
    · exact ⟨K, hK, hu, (mA v).2 h3⟩
    · exact ⟨B, hB, (mB u).2 (by omega), (mB v).2 (by omega)⟩
  · intro K hK htK u hu
    have hKB : K = B := by
      simp only [hAB, mem_insert, mem_singleton] at hK
      rcases hK with rfl | rfl
      · simp at htK
      · rfl
    subst hKB
    have h1 := (mB u).1 hu
    refine ⟨Nat.zero_le _, fun v huv hp => ?_, fun v hp => ?_⟩
    · have h2 : pos u ≠ pos v := fun hc => huv (hinj hc)
      have h4 := hlt v
      by_cases h3 : pos v < #A - 1
      · exact ⟨A, hA, (mA u).2 (by omega), (mA v).2 (by omega)⟩
      · exact ⟨K, hK, hu, (mB v).2 (by omega)⟩
    · left
      omega
  · intro u v _ _ hu
    omega
  · intro hw
    refine ⟨by omega, fun u v hu hv => ⟨A, hA, (mA u).2 (by omega), (mA v).2 (by omega)⟩,
      fun u v hu hv => ⟨B, hB, (mB u).2 (by omega), (mB v).2 (by omega)⟩⟩

lemma far_pos {n : ℕ} (hV : Fintype.card V = n) {A B : Finset V} (hA3 : 3 ≤ #A) (hB3 : 3 ≤ #B)
    {z : V} (hzA : z ∈ A) (hzB : z ∈ B) (hz : ∀ v, v ∈ A → v ∈ B → v = z)
    (hlen : #A + #B ≤ n) : ∃ pos : V → ℕ, Function.Injective pos ∧ (∀ v, pos v < n) ∧
      (∀ v, v ∈ B ↔ pos v < #B - 1 ∨ pos v = #B + 1) ∧
      ∀ v, v ∈ A ↔ #B ≤ pos v ∧ pos v < #A + #B := by
  have hint : A ∩ B = {z} := by
    ext v
    simp only [mem_inter, mem_singleton]
    exact ⟨fun hv => hz v hv.1 hv.2, fun hv => hv ▸ ⟨hzA, hzB⟩⟩
  have hun : #(A ∪ B) + 1 = #A + #B := by
    rw [← card_union_add_card_inter, hint, card_singleton]
  obtain ⟨y, hy⟩ : ∃ y, y ∉ A ∪ B := by
    by_contra hc
    push Not at hc
    have h1 : A ∪ B = univ := eq_univ_iff_forall.2 hc
    rw [h1, card_univ, hV] at hun
    omega
  obtain ⟨hyA, hyB⟩ : y ∉ A ∧ y ∉ B := by simpa using hy
  obtain ⟨x, hx⟩ : (A.erase z).Nonempty := card_pos.1 (by rw [card_erase_of_mem hzA]; omega)
  obtain ⟨hxz, hxA⟩ := mem_erase.1 hx
  have hxB : x ∉ B := fun hc => hxz (hz x hxA hc)
  have hyx : y ≠ x := fun hc => hyA (hc ▸ hxA)
  have hyz : y ≠ z := fun hc => hyA (hc ▸ hzA)
  have hyB' : y ∉ B.erase z := fun hc => hyB (mem_of_mem_erase hc)
  have hx1 : x ∉ insert y (B.erase z) := by simp [hyx.symm, hxB]
  have hx2 : x ∉ insert y B := by simp [hyx.symm, hxB]
  have n0 := card_erase_of_mem hzB
  have n1 := card_insert_of_notMem hyB'
  have n2 := card_insert_of_notMem hx1
  have n3 := card_insert_of_notMem hx2
  have n3' := card_insert_of_notMem hyB
  have n4 := card_insert_of_notMem hy
  obtain ⟨key, hkey⟩ : ∃ key : V → ℕ, ∀ v, key v = if v = y then 1 else if v = x then 2 else
    if v = z then 3 else if v ∈ B then 0 else if v ∈ A then 4 else 5 := ⟨_, fun _ => rfl⟩
  have c0 : ∀ v, key v ≤ 0 ↔ v ∈ B.erase z := by
    intro v
    rw [hkey v, mem_erase]
    split_ifs <;> grind
  have c1 : ∀ v, key v ≤ 1 ↔ v ∈ insert y (B.erase z) := by
    intro v
    rw [hkey v, mem_insert, mem_erase]
    split_ifs <;> grind
  have c2 : ∀ v, key v ≤ 2 ↔ v ∈ insert x (insert y (B.erase z)) := by
    intro v
    rw [hkey v, mem_insert, mem_insert, mem_erase]
    split_ifs <;> grind
  have c3 : ∀ v, key v ≤ 3 ↔ v ∈ insert x (insert y B) := by
    intro v
    rw [hkey v, mem_insert, mem_insert]
    split_ifs <;> grind
  have c4 : ∀ v, key v ≤ 4 ↔ v ∈ insert y (A ∪ B) := by
    intro v
    rw [hkey v, mem_insert, mem_union]
    split_ifs <;> grind
  obtain ⟨pos, hinj, hlt, -, hk⟩ := exists_pos key
  rw [hV] at hlt
  have m0 := mem_iff_pos hk c0 n0
  have m1 := mem_iff_pos hk c1 (c := #B) (by omega)
  have m2 := mem_iff_pos hk c2 (c := #B + 1) (by omega)
  have m3 := mem_iff_pos hk c3 (c := #B + 2) (by omega)
  have m4 := mem_iff_pos hk c4 (c := #A + #B) (by omega)
  simp only [mem_insert, mem_erase, mem_union] at m0 m1 m2 m3 m4
  have mz : ∀ v, v = z ↔ pos v = #B + 1 := by
    intro v
    have e2 := m2 v
    have e3 := m3 v
    constructor
    · rintro rfl
      have h2 : ¬ pos v < #B + 1 := by
        rw [← e2]
        simp [hyz.symm, hxz.symm]
      have h3 : pos v < #B + 2 := e3.1 (Or.inr (Or.inr hzB))
      omega
    · intro hv
      have h2 : ¬ (v = x ∨ v = y ∨ v ≠ z ∧ v ∈ B) := by
        rw [e2]
        omega
      rcases e3.2 (by omega) with h3 | h3 | h3
      · exact absurd (Or.inl h3) h2
      · exact absurd (Or.inr (Or.inl h3)) h2
      · by_contra hvz
        exact h2 (Or.inr (Or.inr ⟨hvz, h3⟩))
  have mB : ∀ v, v ∈ B ↔ pos v < #B - 1 ∨ pos v = #B + 1 := by
    intro v
    rw [← mz v, ← m0 v]
    by_cases hv : v = z
    · simp [hv, hzB]
    · tauto
  have mA : ∀ v, v ∈ A ↔ #B ≤ pos v ∧ pos v < #A + #B := by
    intro v
    rw [← m4 v, ← not_lt, ← m1 v]
    have := hz v
    by_cases hv : v = z
    · simp [hv, hzA, hyz.symm]
    · by_cases hv' : v = y
      · simp [hv', hyA]
      · tauto
  exact ⟨pos, hinj, hlt, mB, mA⟩

lemma touching_far {H : Finset (Finset V)} (h : IsLinear H) {n : ℕ} (hV : Fintype.card V = n)
    (hn : n % 2 = 0) {A B : Finset V} (hAB : largeLines H = {A, B}) (hne : A ≠ B) {z : V}
    (hzA : z ∈ A) (hzB : z ∈ B) (hz : ∀ v, v ∈ A → v ∈ B → v = z)
    (hA2 : #A % 2 = 0) (hB2 : #B % 2 = 1) (hlen : #A + #B < n) : LineColorable H (n - 1) := by
  have hA : A ∈ largeLines H := by simp [hAB]
  have hB : B ∈ largeLines H := by simp [hAB]
  have hA3 := (mem_filter.1 hA).2
  have hB3 := (mem_filter.1 hB).2
  obtain ⟨pos, hinj, hlt, mB, mA⟩ := far_pos hV hA3 hB3 hzA hzB hz hlen.le
  refine layout h hn (by omega) pos hinj hlt (fun K => if K = A then 1 else 0) 0 False
    ?_ ?_ ?_ ?_ ?_ (fun hf => hf.elim)
  · intro K _
    by_cases hK : K = A <;> simp [hK]
  · intro K hK L hL hKL _
    simp only [hAB, mem_insert, mem_singleton] at hK hL
    rcases hK with rfl | rfl <;> rcases hL with rfl | rfl <;>
      first | exact absurd rfl hKL | simp [hKL, hKL.symm]
  · intro K hK htK u hu v huv hp
    have hKB : K = B := by
      simp only [hAB, mem_insert, mem_singleton] at hK
      rcases hK with rfl | rfl
      · simp at htK
      · rfl
    subst hKB
    left
    have h1 := (mB u).1 hu
    have h2 : pos u ≠ pos v := fun hc => huv (hinj hc)
    rcases h1 with h1 | h1
    · exact ⟨K, hK, hu, (mB v).2 (by omega)⟩
    · exact ⟨A, hA, (mA u).2 (by omega), (mA v).2 (by omega)⟩
  · intro K hK htK u hu
    have hKA : K = A := by
      by_contra hc
      simp [hc] at htK
    subst hKA
    have h1 := (mA u).1 hu
    refine ⟨Nat.zero_le _, fun v _ hp => ⟨K, hK, hu, (mA v).2 (by omega)⟩, fun v hp => ?_⟩
    omega
  · intro u v _ _ hu
    omega

lemma colorable_no_large {H : Finset (Finset V)} (h : IsLinear H) {n : ℕ}
    (hV : Fintype.card V = n) (hn : n % 2 = 0) (hS : largeLines H = ∅) :
    LineColorable H (n - 1) := by
  obtain ⟨pos, hinj, hlt, -, -⟩ := exists_pos (V := V) (fun _ => 0)
  rw [hV] at hlt
  have hne : ∀ u v, u ≠ v → pos u ≠ pos v := fun u v huv he => huv (hinj he)
  refine colorable_of_pairs h (fun _ => 0) (fun u v => base n (pos u) (pos v))
    (fun u v => base_comm _ _ _) ?_ (fun u v _ => base_lt hn (hlt u) (hlt v)) ?_ ?_ ?_
  · simp [hS]
  · simp [hS]
  · simp [hS]
  · intro u v w huv huw hvw _ _ he
    exact hvw (hinj (base_inj hn (hlt u) (hlt v) (hlt w) (hne u v huv) (hne u w huw) he))

lemma colorable_one_large {H : Finset (Finset V)} (h : IsLinear H) {n : ℕ}
    (hV : Fintype.card V = n) (hn : n % 2 = 0) (h2 : 2 ≤ n) {L : Finset V}
    (hS : largeLines H = {L}) : LineColorable H n := by
  obtain ⟨pos, hinj, hlt, -, -⟩ := exists_pos (V := V) (fun _ => 0)
  rw [hV] at hlt
  have hne : ∀ u v, u ≠ v → pos u ≠ pos v := fun u v huv he => huv (hinj he)
  have hb : ∀ u v, base n (pos u) (pos v) < n - 1 := fun u v => base_lt hn (hlt u) (hlt v)
  refine colorable_of_pairs h (fun _ => n - 1) (fun u v => base n (pos u) (pos v))
    (fun u v => base_comm _ _ _) (fun _ _ => by omega) (fun u v _ => ?_) ?_ ?_ ?_
  · have := hb u v
    omega
  · intro A hA B hB hAB
    rw [hS, mem_singleton] at hA hB
    exact absurd (hA.trans hB.symm) hAB
  · intro A _ u _ v _ _
    exact (hb u v).ne
  · intro u v w huv huw hvw _ _ he
    exact hvw (hinj (base_inj hn (hlt u) (hlt v) (hlt w) (hne u v huv) (hne u w huw) he))

omit [Fintype V] in
lemma pair_mem {H : Finset (Finset V)} (hH : IsLinearSpace H) {L : Finset V}
    (hS : largeLines H = {L}) {u v : V} (hu : u ∉ L) (huv : u ≠ v) : {u, v} ∈ H := by
  obtain ⟨e, ⟨he, hue, hve⟩, -⟩ := hH.2 u v huv
  have hs : e ∉ largeLines H := by
    rw [hS, mem_singleton]
    rintro rfl
    exact hu hue
  obtain ⟨w, _, rfl⟩ := pair_of_small hH.isLinear he hs hue
  rcases mem_insert.1 hve with h1 | h1
  · exact absurd h1.symm huv
  · rw [mem_singleton.1 h1]
    exact he

lemma exists_partner {H : Finset (Finset V)} (hH : IsLinearSpace H) {n : ℕ}
    (hV : Fintype.card V = n) {L : Finset V} (hS : largeLines H = {L}) (hLH : L ∈ H)
    (c : {e // e ∈ H} → Fin (n - 1)) (hc : ∀ e f, e ≠ f → ¬ Disjoint e.1 f.1 → c e ≠ c f)
    (u : V) (hu : u ∉ L) :
    ∃ v, v ≠ u ∧ v ∉ L ∧ ∃ h : {u, v} ∈ H, c ⟨{u, v}, h⟩ = c ⟨L, hLH⟩ := by
  let g : {v // v ≠ u} → Fin (n - 1) := fun v => c ⟨{u, v.1}, pair_mem hH hS hu v.2.symm⟩
  have hg : Function.Injective g := by
    intro v w hvw
    by_contra hne
    refine hc ⟨{u, v.1}, pair_mem hH hS hu v.2.symm⟩ ⟨{u, w.1}, pair_mem hH hS hu w.2.symm⟩
      ?_ ?_ hvw
    · intro he
      have he' : ({u, v.1} : Finset V) = {u, w.1} := congrArg Subtype.val he
      have h1 : v.1 ∈ ({u, w.1} : Finset V) := by
        rw [← he']
        simp
      rcases mem_insert.1 h1 with h1 | h1
      · exact v.2 h1
      · exact hne (Subtype.ext (mem_singleton.1 h1))
    · exact not_disjoint_iff.2 ⟨u, by simp, by simp⟩
  have hcard : Fintype.card {v // v ≠ u} = Fintype.card (Fin (n - 1)) := by
    rw [Fintype.card_fin, ← hV]
    simp [Fintype.card_subtype_compl]
  obtain ⟨v, hv⟩ := ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg, hcard⟩).2 (c ⟨L, hLH⟩)
  refine ⟨v.1, v.2, fun hvL => ?_, pair_mem hH hS hu v.2.symm, hv⟩
  refine hc ⟨{u, v.1}, pair_mem hH hS hu v.2.symm⟩ ⟨L, hLH⟩ ?_ ?_ hv
  · intro he
    have he' : ({u, v.1} : Finset V) = L := congrArg Subtype.val he
    apply hu
    rw [← he']
    simp
  · exact not_disjoint_iff.2 ⟨v.1, by simp, hvL⟩

lemma not_colorable {H : Finset (Finset V)} (hH : IsLinearSpace H) {n : ℕ}
    (hV : Fintype.card V = n) (hn : Even n) {L : Finset V} (hS : largeLines H = {L})
    (hL : Odd #L) : ¬ LineColorable H (n - 1) := by
  rintro ⟨c, hc⟩
  have hLH : L ∈ H := (mem_filter.1 (hS ▸ mem_singleton_self L : L ∈ largeLines H)).1
  choose φ h1 h2 h3 h4 using exists_partner hH hV hS hLH c hc
  have h5 : ∑ _u ∈ Lᶜ, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun u hu => φ u (mem_compl.1 hu)) (fun _ _ => by decide)
      (fun u hu _ => h1 u _) (fun u hu => mem_compl.2 (h2 u _)) ?_
    intro u hu
    have hu' := mem_compl.1 hu
    by_contra hne
    refine hc ⟨_, h3 _ (h2 u hu')⟩ ⟨_, h3 u hu'⟩ ?_ ?_ ((h4 _ _).trans (h4 _ _).symm)
    · intro he
      have he' : ({φ u hu', φ (φ u hu') (h2 u hu')} : Finset V) = {u, φ u hu'} :=
        congrArg Subtype.val he
      have h6 : φ (φ u hu') (h2 u hu') ∈ ({u, φ u hu'} : Finset V) := by
        rw [← he']
        simp
      rcases mem_insert.1 h6 with h6 | h6
      · exact hne h6
      · exact h1 _ _ (mem_singleton.1 h6)
    · exact not_disjoint_iff.2 ⟨φ u hu', by simp, by simp⟩
  rw [sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff_even, card_compl, hV] at h5
  have h6 : #L ≤ n := hV ▸ card_le_univ L
  exact Nat.not_even_iff_odd.2 hL ((Nat.even_sub h6).1 h5 |>.1 hn)

omit [Fintype V] [DecidableEq V] in
lemma LineColorable.mono {H : Finset (Finset V)} {m k : ℕ} (h : LineColorable H m) (hmk : m ≤ k) :
    LineColorable H k := by
  obtain ⟨c, hc⟩ := h
  exact ⟨fun e => Fin.castLE hmk (c e), fun e f hef hd he =>
    hc e f hef hd (Fin.castLE_injective hmk he)⟩

lemma colorable_of_not_exception {H : Finset (Finset V)} (h : IsLinear H) {n : ℕ}
    (hV : Fintype.card V = n) (hn : n % 2 = 0)
    (hL : (∀ A ∈ largeLines H, ∀ B ∈ largeLines H, A ≠ B → Disjoint A B) ∨ #(largeLines H) ≤ 2)
    (hE : ¬ ∃ L, largeLines H = {L} ∧ Odd #L) : LineColorable H (n - 1) := by
  rcases (largeLines H).eq_empty_or_nonempty with hS | ⟨K, hK⟩
  · exact colorable_no_large h hV hn hS
  have h4 : 4 ≤ n := by
    have h1 := (mem_filter.1 hK).2
    have h2 : #K ≤ n := hV ▸ card_le_univ K
    omega
  by_cases hd : ∀ A ∈ largeLines H, ∀ B ∈ largeLines H, A ≠ B → Disjoint A B
  · by_cases hs : (∑ A ∈ largeLines H, #A) % 2 = 0
    · refine disjoint_case h hV hn h4 hd ∅ (Or.inl rfl) ?_
      rwa [erase_eq_of_notMem]
      intro hc
      have := (mem_filter.1 hc).2
      simp at this
    · obtain ⟨L, hL', hodd⟩ : ∃ L ∈ largeLines H, #L % 2 = 1 := by
        by_contra hc
        push Not at hc
        refine hs (Nat.mod_eq_zero_of_dvd (dvd_sum fun A hA => ?_))
        have := hc A hA
        omega
      refine disjoint_case h hV hn h4 hd L (Or.inr ⟨hL', hodd, ?_⟩) ?_
      · by_contra hc
        push Not at hc
        exact hE ⟨L, eq_singleton_iff_unique_mem.2 ⟨hL', hc⟩, Nat.odd_iff.2 hodd⟩
      · have := add_sum_erase (largeLines H) (fun A => #A) hL'
        omega
  · have h2 := hL.resolve_left hd
    push Not at hd
    obtain ⟨A, hA, B, hB, hne, hnd⟩ := hd
    have hAB : largeLines H = {A, B} := by
      refine (eq_of_subset_of_card_le ?_ (by rw [card_pair hne]; exact h2)).symm
      intro X hX
      rcases mem_insert.1 hX with rfl | hX
      · exact hA
      · rw [mem_singleton.1 hX]
        exact hB
    obtain ⟨z, hzA, hzB⟩ := not_disjoint_iff.1 hnd
    have hz : ∀ v, v ∈ A → v ∈ B → v = z := by
      intro v hvA hvB
      by_contra hvz
      exact hne (h.2 A (mem_filter.1 hA).1 B (mem_filter.1 hB).1 v z hvz hvA hzA hvB hzB)
    have hBA : largeLines H = {B, A} := by rw [hAB, pair_comm]
    have hz' : ∀ v, v ∈ B → v ∈ A → v = z := fun v h1 h2 => hz v h2 h1
    by_cases hp : #A % 2 = #B % 2
    · exact touching_near h hV hn hAB hne hzA hzB hz (Or.inl hp)
    by_cases hA2 : #A % 2 = 0
    · by_cases hlen : #A + #B < n
      · exact touching_far h hV hn hAB hne hzA hzB hz hA2 (by omega) hlen
      · exact touching_near h hV hn hAB hne hzA hzB hz (Or.inr ⟨hA2, by omega, by omega⟩)
    · by_cases hlen : #B + #A < n
      · exact touching_far h hV hn hBA hne.symm hzB hzA hz' (by omega) (by omega) hlen
      · exact touching_near h hV hn hBA hne.symm hzB hzA hz'
          (Or.inr ⟨by omega, by omega, by omega⟩)

theorem equality_cases {V : Type u} [Fintype V] (n : ℕ) (hV : Fintype.card V = n) (hpos : 0 < n)
    (hn : Even n) (H : Finset (Finset V)) (hH : IsLinearSpace H)
    (hL : (∀ A ∈ largeLines H, ∀ B ∈ largeLines H, A ≠ B → Disjoint A B) ∨
      #(largeLines H) ≤ 2) :
    (lineChromaticIndex H = n ↔ ∃ L, largeLines H = {L} ∧ Odd #L) ∧
      ((¬ ∃ L, largeLines H = {L} ∧ Odd #L) → lineChromaticIndex H ≤ n - 1) := by
  classical
  have hn2 : n % 2 = 0 := Nat.even_iff.1 hn
  have hup : (¬ ∃ L, largeLines H = {L} ∧ Odd #L) → lineChromaticIndex H ≤ n - 1 := fun hE =>
    Nat.sInf_le (colorable_of_not_exception hH.isLinear hV hn2 hL hE)
  refine ⟨⟨fun he => ?_, ?_⟩, hup⟩
  · by_contra hE
    have := hup hE
    omega
  · rintro ⟨L, hS, hodd⟩
    have h1 : LineColorable H n := colorable_one_large hH.isLinear hV hn2 (by omega) hS
    refine le_antisymm (Nat.sInf_le h1) ?_
    by_contra hlt
    have h2 : LineColorable H (lineChromaticIndex H) :=
      Nat.sInf_mem (s := {m | LineColorable H m}) ⟨n, h1⟩
    exact not_colorable hH hV hn hS hodd (h2.mono (by omega))

end Erdos19.EqualityCases
