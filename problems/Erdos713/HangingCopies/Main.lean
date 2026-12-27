import Mathlib

open SimpleGraph Finset Filter Topology

namespace Erdos713.HangingCopies

abbrev K2 (t : ℕ) : SimpleGraph (Fin 2 ⊕ Fin t) := completeBipartiteGraph (Fin 2) (Fin t)

def hang {A J : Type} (K : SimpleGraph A) (r : J → A) (t : ℕ) :
    SimpleGraph (A ⊕ J × Option (Fin t)) :=
  SimpleGraph.fromRel fun x y => match x, y with
    | .inl a, .inl b => K.Adj a b
    | .inl a, .inr (j, some _) => a = r j
    | .inr (i, none), .inr (j, some _) => i = j
    | _, _ => False

def HungAll (t k : ℕ) := hang (K2 t) (Prod.fst : (Fin 2 ⊕ Fin t) × Fin k → Fin 2 ⊕ Fin t) t

def HungCenters (t k : ℕ) := hang (K2 t) (fun j : Fin 2 × Fin k => Sum.inl j.1) t

def TuranConstant {W : Type} (H : SimpleGraph W) (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (extremalNumber n H : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 c)

def Rich {V : Type} (G : SimpleGraph V) (t N : ℕ) (c : V) : Prop :=
  ∀ Z : Finset V, Z.card ≤ N → ∃ f : Option (Fin t) → V, Function.Injective f ∧
    (∀ x, f x ∉ Z) ∧ ∀ i, G.Adj c (f (some i)) ∧ G.Adj (f none) (f (some i))

lemma greedy {V J : Type} [DecidableEq V] [Fintype J] [DecidableEq J] {G : SimpleGraph V}
    {t N : ℕ} (r : J → V) (Y : Finset V) (hN : Y.card + Fintype.card J * (t + 1) ≤ N)
    (hr : ∀ j, Rich G t N (r j)) (s : Finset J) :
    ∃ g : J → Option (Fin t) → V,
      (∀ j ∈ s, Function.Injective (g j) ∧ (∀ x, g j x ∉ Y) ∧
        ∀ i, G.Adj (r j) (g j (some i)) ∧ G.Adj (g j none) (g j (some i))) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x y, g i x ≠ g j y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun j _ => r j, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨g, hg, hd⟩ := ih
    have hZ : (Y ∪ s.biUnion fun j => univ.image (g j)).card ≤ N := by
      refine (card_union_le _ _).trans (le_trans ?_ hN)
      have h1 : (s.biUnion fun j => univ.image (g j)).card ≤ s.card * (t + 1) :=
        card_biUnion_le_card_mul _ _ _ fun j _ => card_image_le.trans (by simp)
      have h2 : s.card * (t + 1) ≤ Fintype.card J * (t + 1) :=
        Nat.mul_le_mul_right _ (card_le_univ s)
      omega
    obtain ⟨f, hf, hfZ, hfa⟩ := hr a _ hZ
    have hfY : ∀ x, f x ∉ Y := fun x h => hfZ x (mem_union_left _ h)
    have hfg : ∀ j ∈ s, ∀ x y, f x ≠ g j y := fun j hj x y h =>
      hfZ x (mem_union_right _ (mem_biUnion.2 ⟨j, hj, mem_image.2 ⟨y, mem_univ _, h.symm⟩⟩))
    have hne : ∀ j ∈ s, j ≠ a := fun j hj h => ha (h ▸ hj)
    refine ⟨Function.update g a f, ?_, ?_⟩
    · intro j hj
      rw [mem_insert] at hj
      rcases hj with rfl | hj
      · simpa using ⟨hf, hfY, hfa⟩
      · simpa [Function.update_of_ne (hne j hj)] using hg j hj
    · intro i hi j hj hij x y
      rw [mem_insert] at hi hj
      rcases hi with rfl | hi <;> rcases hj with rfl | hj
      · exact absurd rfl hij
      · simpa [Function.update_of_ne (hne j hj)] using hfg j hj x y
      · simpa [Function.update_of_ne (hne i hi)] using (hfg i hi y x).symm
      · simpa [Function.update_of_ne (hne i hi), Function.update_of_ne (hne j hj)] using
          hd i hi j hj hij x y

lemma hang_isContained {V A J : Type} [Fintype A] [Fintype J] {G : SimpleGraph V}
    {K : SimpleGraph A} {r : J → A} {t N : ℕ} (φ : A → V) (hφ : Function.Injective φ)
    (hK : ∀ a b, K.Adj a b → G.Adj (φ a) (φ b)) (hr : ∀ j, Rich G t N (φ (r j)))
    (hN : Fintype.card A + Fintype.card J * (t + 1) ≤ N) : hang K r t ⊑ G := by
  classical
  obtain ⟨g, hg, hd⟩ := greedy (fun j => φ (r j)) (univ.image φ)
    (by rw [card_image_of_injective _ hφ]; exact hN) hr univ
  have hφg : ∀ a j x, φ a ≠ g j x := fun a j x h =>
    (hg j (mem_univ _)).2.1 x (mem_image.2 ⟨a, mem_univ _, h⟩)
  refine ⟨⟨⟨Sum.elim φ fun p => g p.1 p.2, ?_⟩, ?_⟩⟩
  · rintro (a | ⟨i, _ | x⟩) (b | ⟨j, _ | y⟩) h <;>
      simp only [hang, SimpleGraph.fromRel_adj, or_false, false_or, or_self, and_false] at h
    · exact h.2.elim (hK a b) fun h => (hK b a h).symm
    · obtain ⟨-, rfl⟩ := h
      exact ((hg j (mem_univ _)).2.2 y).1
    · obtain ⟨-, rfl⟩ := h
      exact ((hg i (mem_univ _)).2.2 y).2
    · obtain ⟨-, rfl⟩ := h
      exact ((hg i (mem_univ _)).2.2 x).1.symm
    · obtain ⟨-, rfl⟩ := h
      exact ((hg j (mem_univ _)).2.2 x).2.symm
  · rintro (a | ⟨i, x⟩) (b | ⟨j, y⟩) h
    · exact congrArg Sum.inl (hφ h)
    · exact absurd h (hφg a j y)
    · exact absurd h.symm (hφg b i x)
    · by_cases hij : i = j
      · subst hij
        exact congrArg (fun z => Sum.inr (i, z)) ((hg i (mem_univ _)).1 h)
      · exact absurd h (hd i (mem_univ _) j (mem_univ _) hij x y)

lemma core_map {V : Type} {G : SimpleGraph V} {t : ℕ} {u v : V} (huv : u ≠ v) {W : Finset V}
    (hW : t ≤ W.card) (ha : ∀ w ∈ W, G.Adj u w ∧ G.Adj v w) :
    ∃ φ : Fin 2 ⊕ Fin t → V, Function.Injective φ ∧
      (∀ a b, (K2 t).Adj a b → G.Adj (φ a) (φ b)) ∧ (∀ i, φ (.inl i) = u ∨ φ (.inl i) = v) ∧
      ∀ i, φ (.inr i) ∈ W := by
  obtain ⟨e⟩ : Nonempty (Fin t ↪ W) := Function.Embedding.nonempty_of_card_le (by simpa using hW)
  have hu : ∀ i, u ≠ e i := fun i => (ha _ (e i).2).1.ne
  have hv : ∀ i, v ≠ e i := fun i => (ha _ (e i).2).2.ne
  refine ⟨Sum.elim ![u, v] fun i => e i, ?_, ?_, ?_, fun i => (e i).2⟩
  · rintro (a | a) (b | b) h
    · fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
    · fin_cases a <;> simp_all
    · fin_cases b <;> simp_all [eq_comm]
    · exact congrArg Sum.inr (e.injective (Subtype.ext h))
  · rintro (a | a) (b | b) h
    · simp at h
    · fin_cases a
      · exact (ha _ (e b).2).1
      · exact (ha _ (e b).2).2
    · fin_cases b
      · exact (ha _ (e a).2).1.symm
      · exact (ha _ (e a).2).2.symm
    · simp at h
  · intro i
    fin_cases i <;> simp

lemma key_pointwise {d r c : ℝ} (hr : 0 ≤ r) (hrd : r ≤ d) (hc : 0 ≤ c) (hcd : c ≤ d - r) :
    (d + c - r) ^ 2 ≤ (1 - r / d) * ((d + c) ^ 2 - r ^ 2) := by
  rcases (hr.trans hrd).eq_or_lt with h | h
  · have h1 : r = 0 := by linarith
    have h2 : c = 0 := by linarith
    simp [← h, h1, h2]
  · have h1 : (1 - r / d) * ((d + c) ^ 2 - r ^ 2) - (d + c - r) ^ 2 =
        (d + c - r) * (r * (d - r - c)) / d := by
      field_simp
      ring
    have h2 : 0 ≤ (d + c - r) * (r * (d - r - c)) / d := by
      have : 0 ≤ d + c - r := by linarith
      have : 0 ≤ d - r - c := by linarith
      positivity
    linarith

lemma cubic_bound {s n : ℝ} (hn : 0 ≤ n) (hs : s ≤ n) :
    s * (2 * n - s) ^ 2 ≤ 32 / 27 * n ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (s - 2 * n / 3)) (by linarith : (0 : ℝ) ≤ 8 * n / 3 - s)]

lemma le_add_of_sq_le {E A b : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (h : E ^ 2 ≤ A ^ 2 + b * E) :
    E ≤ A + b := by
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg hA hb, mul_pos (by linarith : 0 < E - b - A) (by linarith : 0 < E)]

lemma weighted {V : Type} [Fintype V] [DecidableEq V] (a : V → V → ℝ)
    (ha : ∀ u v, a u v = 0 ∨ a u v = 1) (hsymm : ∀ u v, a u v = a v u) (R : Finset V)
    (S : V → Finset V) {M : ℝ} {N : ℕ} (hM : 0 ≤ M) (hS : ∀ v, (S v).card ≤ N)
    (h1 : ∀ u v, u ≠ v → v ∉ S u → u ∉ S v → ¬(u ∈ R ∧ v ∈ R) → ∑ w, a u w * a v w ≤ M)
    (h2 : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ∑ w ∈ R, a u w * a v w ≤ M) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ Fintype.card V ∧ (R = ∅ → s = Fintype.card V) ∧
      (∑ u, ∑ v, a u v) ^ 2 ≤ s * (M * (2 * Fintype.card V - s) ^ 2 +
        4 * (1 + 2 * N) * ∑ u, ∑ v, a u v) := by
  have ha0 : ∀ u v, 0 ≤ a u v := fun u v => by rcases ha u v with h | h <;> simp [h]
  have ha1 : ∀ u v, a u v ≤ 1 := fun u v => by rcases ha u v with h | h <;> simp [h]
  let ρ : V → ℝ := fun u => if u ∈ R then 1 else 0
  let d : V → ℝ := fun u => ∑ w, a u w
  let q : V → ℝ := fun u => ∑ w, a u w * ρ w
  let g : V → ℝ := fun u => (1 - ρ u) * (q u / d u)
  let c : V → ℝ := fun w => ∑ u, a w u * g u
  let T : V → ℝ := fun w => (d w + c w) ^ 2 - (1 - ρ w) * q w ^ 2
  have hρ : ∀ u, ρ u = 0 ∨ ρ u = 1 := fun u => by by_cases h : u ∈ R <;> simp [ρ, h]
  have hρ0 : ∀ u, 0 ≤ ρ u := fun u => by rcases hρ u with h | h <;> simp [h]
  have hρ1 : ∀ u, ρ u ≤ 1 := fun u => by rcases hρ u with h | h <;> simp [h]
  have hd0 : ∀ u, 0 ≤ d u := fun u => sum_nonneg fun w _ => ha0 u w
  have hq0 : ∀ u, 0 ≤ q u := fun u => sum_nonneg fun w _ => mul_nonneg (ha0 u w) (hρ0 w)
  have hqd : ∀ u, q u ≤ d u := fun u => sum_le_sum fun w _ =>
    mul_le_of_le_one_right (ha0 u w) (hρ1 w)
  have hr0 : ∀ u, 0 ≤ q u / d u := fun u => div_nonneg (hq0 u) (hd0 u)
  have hr1 : ∀ u, q u / d u ≤ 1 := fun u => div_le_one_of_le₀ (hqd u) (hd0 u)
  have hg0 : ∀ u, 0 ≤ g u := fun u => mul_nonneg (by linarith [hρ1 u]) (hr0 u)
  have hgρ : ∀ u, g u ≤ 1 - ρ u := fun u =>
    mul_le_of_le_one_right (by linarith [hρ1 u]) (hr1 u)
  have hg1 : ∀ u, g u ≤ 1 := fun u => by linarith [hgρ u, hρ0 u]
  have hgz : ∀ u, g u * ρ u = 0 := fun u => by rcases hρ u with h | h <;> simp [g, h]
  have hgd : ∀ u, g u * d u = (1 - ρ u) * q u := fun u => by
    by_cases h : d u = 0
    · have : q u = 0 := le_antisymm (h ▸ hqd u) (hq0 u)
      simp [h, this]
    · simp only [g]
      field_simp
  have hc0 : ∀ w, 0 ≤ c w := fun w => sum_nonneg fun u _ => mul_nonneg (ha0 w u) (hg0 u)
  have hcd : ∀ w, c w ≤ d w - q w := fun w => by
    simp only [c, d, q, ← sum_sub_distrib]
    refine sum_le_sum fun u _ => ?_
    have := mul_le_mul_of_nonneg_left (hgρ u) (ha0 w u)
    linarith
  have hsumc : ∑ w, c w = ∑ u, (1 - ρ u) * q u := by
    simp only [c]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← hgd u, mul_comm (g u), sum_mul]
    exact sum_congr rfl fun w _ => by rw [hsymm]
  have hsum : ∑ w, (d w + c w - (1 - ρ w) * q w) = ∑ u, ∑ v, a u v := by
    rw [sum_sub_distrib, sum_add_distrib, hsumc]
    simp [d]
  have hCS : (∑ u, ∑ v, a u v) ^ 2 ≤ (∑ w, (1 - g w)) * ∑ w, T w := by
    have hpt : ∀ w, (d w + c w - (1 - ρ w) * q w) ^ 2 ≤ (1 - g w) * T w := fun w => by
      rcases hρ w with h | h
      · simpa [g, T, h] using key_pointwise (hq0 w) (hqd w) (hc0 w) (hcd w)
      · simp [g, T, h]
    have hT : ∀ w, 0 ≤ T w := fun w => by
      have h3 : q w ^ 2 ≤ (d w + c w) ^ 2 := by
        have := hq0 w; have := hqd w; have := hc0 w
        gcongr
        linarith
      have h4 : (1 - ρ w) * q w ^ 2 ≤ q w ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (by linarith [hρ0 w])
      simp only [T]
      linarith
    rw [← hsum]
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun w _ => by linarith [hg1 w])
      (fun w _ => hT w) fun w _ => hpt w
  let b : V → V → ℝ := fun u v => ∑ w, a u w * a v w * (1 - (1 - ρ w) * (ρ u * ρ v))
  have hTsum : ∑ w, T w = ∑ u, ∑ v, (1 + g u) * (1 + g v) * b u v := by
    have hX : ∀ w, d w + c w = ∑ u, a u w * (1 + g u) := fun w => by
      simp only [d, c, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => by rw [hsymm]; ring
    have hq : ∀ w, q w = ∑ u, a u w * ρ u := fun w => sum_congr rfl fun u _ => by rw [hsymm]
    have hterm : ∀ w, T w = ∑ u, ∑ v, (1 + g u) * (1 + g v) *
        (a u w * a v w * (1 - (1 - ρ w) * (ρ u * ρ v))) := fun w => by
      simp only [T]
      rw [hX, hq, sq, sq, sum_mul_sum, sum_mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      have e1 : (1 + g u) * ρ u = ρ u := by linarith [hgz u]
      have e2 : (1 + g v) * ρ v = ρ v := by linarith [hgz v]
      linear_combination (a u w * a v w * (1 - ρ w) * ((1 + g v) * ρ v)) * e1 +
        (a u w * a v w * (1 - ρ w) * ρ u) * e2
    simp only [hterm, b, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_comm
  have hb0 : ∀ u v w, 0 ≤ 1 - (1 - ρ w) * (ρ u * ρ v) ∧
      1 - (1 - ρ w) * (ρ u * ρ v) ≤ 1 := fun u v w => by
    rcases hρ u with h | h <;> rcases hρ v with h' | h' <;> rcases hρ w with h'' | h'' <;>
      simp [h, h', h'']
  have hbd : ∀ u v, b u v ≤ d u := fun u v => sum_le_sum fun w _ => by
    have h3 : a u w * a v w ≤ a u w := mul_le_of_le_one_right (ha0 u w) (ha1 v w)
    exact (mul_le_of_le_one_right (mul_nonneg (ha0 u w) (ha0 v w)) (hb0 u v w).2).trans h3
  have hbs : ∀ u v, b u v = b v u := fun u v => sum_congr rfl fun w _ => by ring
  let e : V → V → ℝ := fun u v =>
    (if u = v then d u else 0) + (if v ∈ S u then d u else 0) + (if u ∈ S v then d v else 0)
  have hi0 : ∀ (p : Prop) [Decidable p] (u : V), 0 ≤ if p then d u else 0 := fun p _ u => by
    have := hd0 u
    split_ifs <;> linarith
  have he0 : ∀ u v, 0 ≤ e u v := fun u v =>
    add_nonneg (add_nonneg (hi0 _ u) (hi0 _ u)) (hi0 _ v)
  have hbe : ∀ u v, b u v ≤ M + e u v := fun u v => by
    have h5 := hbd u v
    have h6 := hbs u v ▸ hbd v u
    have i1 := hi0 (u = v) u
    have i2 := hi0 (v ∈ S u) u
    have i3 := hi0 (u ∈ S v) v
    simp only [e]
    by_cases huv : u = v
    · rw [ite_eq_left huv] at *
      linarith
    by_cases hv : v ∈ S u
    · rw [ite_eq_left hv] at *
      linarith
    by_cases hu : u ∈ S v
    · rw [ite_eq_left hu] at *
      linarith
    rw [ite_eq_right huv, ite_eq_right hv, ite_eq_right hu, add_zero, add_zero, add_zero]
    by_cases hR : u ∈ R ∧ v ∈ R
    · refine le_trans (le_of_eq ?_) (h2 u hR.1 v hR.2 huv)
      refine (sum_subset (subset_univ R) fun w _ hw => ?_).symm.trans (sum_congr rfl fun w hw => ?_)
      · simp [ρ, hw, hR.1, hR.2]
      · simp [ρ, hw]
    · refine le_trans (le_of_eq ?_) (h1 u v huv hv hu hR)
      refine sum_congr rfl fun w _ => ?_
      have : ρ u * ρ v = 0 := by
        rcases not_and_or.1 hR with h | h <;> simp [ρ, h]
      rw [this]
      ring
  have hesum : ∑ u, ∑ v, e u v ≤ (1 + 2 * N) * ∑ u, ∑ v, a u v := by
    have h3 : ∀ u, ∑ v, (if v ∈ S u then d u else 0) ≤ N * d u := fun u => by
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS u) (hd0 u)
    have h4 : ∑ u, ∑ v, e u v = ∑ u, d u + ∑ u, ∑ v, (if v ∈ S u then d u else 0) +
        ∑ u, ∑ v, (if v ∈ S u then d u else 0) := by
      simp only [e, sum_add_distrib]
      congr 1
      · simp
      · exact sum_comm
    have h5 := sum_le_sum fun u (_ : u ∈ univ) => h3 u
    rw [← mul_sum] at h5
    rw [h4]
    simp only [d] at h5 ⊢
    linarith
  have hfinal : ∑ w, T w ≤ M * (∑ u, (1 + g u)) ^ 2 + 4 * ((1 + 2 * N) * ∑ u, ∑ v, a u v) := by
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hesum (by norm_num)) _)
    rw [hTsum, sq, sum_mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have h3 : 0 ≤ (1 + g u) * (1 + g v) := by
      have := hg0 u; have := hg0 v; positivity
    have h4 : (1 + g u) * (1 + g v) ≤ 4 := by
      nlinarith [hg0 u, hg0 v, hg1 u, hg1 v]
    have h5 := mul_le_mul_of_nonneg_left (hbe u v) h3
    have h6 := mul_le_mul_of_nonneg_right h4 (he0 u v)
    linarith
  have hG : ∑ u, g u ≤ Fintype.card V := by
    refine (sum_le_sum fun u _ => hg1 u).trans (by simp)
  have hG0 : 0 ≤ ∑ u, g u := sum_nonneg fun u _ => hg0 u
  refine ⟨Fintype.card V - ∑ u, g u, by linarith, by linarith, ?_, ?_⟩
  · rintro rfl
    simp [g, q, ρ]
  · have h3 : ∑ w, (1 - g w) = Fintype.card V - ∑ u, g u := by simp
    have h4 : ∑ w, (1 + g w) = 2 * Fintype.card V - (Fintype.card V - ∑ u, g u) := by
      simp [sum_add_distrib]
      ring
    rw [h3] at hCS
    rw [h4] at hfinal
    refine hCS.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    linarith

noncomputable def adjR {V : Type} (G : SimpleGraph V) (u v : V) : ℝ :=
  open Classical in if G.Adj u v then 1 else 0

lemma adjR_pos {V : Type} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : adjR G u v = 1 := by
  simp [adjR, h]

lemma adjR_neg {V : Type} {G : SimpleGraph V} {u v : V} (h : ¬G.Adj u v) : adjR G u v = 0 := by
  simp [adjR, h]

lemma adjR_or {V : Type} (G : SimpleGraph V) (u v : V) : adjR G u v = 0 ∨ adjR G u v = 1 := by
  by_cases h : G.Adj u v
  · exact Or.inr (adjR_pos h)
  · exact Or.inl (adjR_neg h)

lemma adjR_symm {V : Type} (G : SimpleGraph V) (u v : V) : adjR G u v = adjR G v u := by
  by_cases h : G.Adj u v
  · rw [adjR_pos h, adjR_pos h.symm]
  · rw [adjR_neg h, adjR_neg fun h' => h h'.symm]

lemma sum_adjR {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u, ∑ v, adjR G u v = 2 * (G.edgeFinset.card : ℝ) := by
  classical
  have h : ∀ u, ∑ v, adjR G u v = (G.degree u : ℝ) := fun u => by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter, Nat.cast_sum]
    exact sum_congr rfl fun v _ => by by_cases h : G.Adj u v <;> simp [adjR, h]
  simp only [h]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

lemma common_le {V : Type} {G : SimpleGraph V} {t : ℕ} {u v : V} (W : Finset V)
    (h : ∀ W' ⊆ W, (∀ w ∈ W', G.Adj u w ∧ G.Adj v w) → W'.card < t) :
    ∑ w ∈ W, adjR G u w * adjR G v w ≤ (t : ℝ) - 1 := by
  classical
  have h1 : ∑ w ∈ W, adjR G u w * adjR G v w =
      ((W.filter fun w => G.Adj u w ∧ G.Adj v w).card : ℝ) := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun w _ => ?_
    by_cases hu : G.Adj u w <;> by_cases hv : G.Adj v w <;> simp [adjR, hu, hv]
  have h2 : (W.filter fun w => G.Adj u w ∧ G.Adj v w).card + 1 ≤ t :=
    h _ (filter_subset _ _) fun w hw => (mem_filter.1 hw).2
  have h3 : ((W.filter fun w => G.Adj u w ∧ G.Adj v w).card : ℝ) + 1 ≤ t := by exact_mod_cast h2
  rw [h1]
  linarith

lemma exists_bad {V : Type} (G : SimpleGraph V) (t N : ℕ) :
    ∃ S : V → Finset V, (∀ v, (S v).card ≤ N) ∧ ∀ c, ¬Rich G t N c →
      ∀ f : Option (Fin t) → V, Function.Injective f → (∀ x, f x ∉ S c) →
        ¬∀ i, G.Adj c (f (some i)) ∧ G.Adj (f none) (f (some i)) := by
  have h : ∀ c, ∃ Z : Finset V, Z.card ≤ N ∧ (¬Rich G t N c →
      ∀ f : Option (Fin t) → V, Function.Injective f → (∀ x, f x ∉ Z) →
        ¬∀ i, G.Adj c (f (some i)) ∧ G.Adj (f none) (f (some i))) := fun c => by
    by_cases hc : Rich G t N c
    · exact ⟨∅, by simp, fun h => absurd hc h⟩
    · have hc' := hc
      unfold Rich at hc'
      push Not at hc'
      obtain ⟨Z, hZ, hf⟩ := hc'
      exact ⟨Z, hZ, fun _ f h1 h2 h3 => by
        obtain ⟨i, hi⟩ := hf f h1 h2
        exact hi (h3 i).1 (h3 i).2⟩
  choose S hS using h
  exact ⟨S, fun v => (hS v).1, fun c => (hS c).2⟩

def cleaned {V : Type} (G : SimpleGraph V) (S : V → Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ y ∉ S x ∧ x ∉ S y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma poor_common {V : Type} {G : SimpleGraph V} {t N : ℕ} {S : V → Finset V}
    (hS : ∀ c, ¬Rich G t N c → ∀ f : Option (Fin t) → V, Function.Injective f →
      (∀ x, f x ∉ S c) → ¬∀ i, G.Adj c (f (some i)) ∧ G.Adj (f none) (f (some i)))
    {u v : V} (hu : ¬Rich G t N u) (hv : v ∉ S u) (W : Finset V)
    (hW : ∀ w ∈ W, (cleaned G S).Adj u w ∧ (cleaned G S).Adj v w) : W.card < t := by
  by_contra hc
  obtain ⟨e⟩ : Nonempty (Fin t ↪ W) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc)
  have hne : ∀ i, v ≠ e i := fun i => (hW _ (e i).2).2.ne
  refine hS u hu (fun o => o.elim v fun i => e i) ?_ ?_ fun i =>
    ⟨(hW _ (e i).2).1.1, (hW _ (e i).2).2.1⟩
  · rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h (hne j)
    · exact absurd h.symm (hne i)
    · exact congrArg some (e.injective (Subtype.ext h))
  · rintro (_ | i)
    · exact hv
    · exact (hW _ (e i).2).1.2.1

lemma cleaned_sum {V : Type} [Fintype V] (G : SimpleGraph V) {S : V → Finset V} {N : ℕ}
    (hS : ∀ v, (S v).card ≤ N) :
    ∑ u, ∑ v, adjR G u v ≤ ∑ u, ∑ v, adjR (cleaned G S) u v + 2 * N * Fintype.card V := by
  classical
  have h1 : ∀ u v, adjR G u v ≤ adjR (cleaned G S) u v + (if v ∈ S u then 1 else 0) +
      (if u ∈ S v then 1 else 0) := fun u v => by
    by_cases hG : G.Adj u v <;> by_cases h2 : v ∈ S u <;> by_cases h3 : u ∈ S v <;>
      simp [adjR, cleaned, hG, h2, h3]
  have h2 : ∑ u, ∑ v, (if v ∈ S u then (1 : ℝ) else 0) ≤ N * Fintype.card V := by
    have h3 : ∀ u ∈ (univ : Finset V), ∑ v, (if v ∈ S u then (1 : ℝ) else 0) ≤ N := fun u _ => by
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hS u
    refine (sum_le_sum h3).trans ?_
    simp [mul_comm]
  refine (sum_le_sum fun u _ => sum_le_sum fun v _ => h1 u v).trans ?_
  simp only [sum_add_distrib]
  have h3 : ∑ u, ∑ v, (if u ∈ S v then (1 : ℝ) else 0) =
      ∑ u, ∑ v, (if v ∈ S u then (1 : ℝ) else 0) := sum_comm
  rw [h3]
  linarith

lemma rpow_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast]
  norm_num

lemma finish {n E κ B N e : ℝ} (hn : 0 ≤ n) (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    (h : E ^ 2 ≤ (2 * κ) ^ 2 * n ^ 3 + B * n * E) (he : 2 * e ≤ E + 2 * N * n) :
    e ≤ κ * n ^ (3 / 2 : ℝ) + (B / 2 + N) * n := by
  have h1 : E ≤ 2 * κ * n ^ (3 / 2 : ℝ) + B * n :=
    le_add_of_sq_le (by positivity) (by positivity) (by rw [mul_pow, rpow_sq hn]; exact h)
  linarith

lemma upper_all {t k : ℕ} (ht : 1 ≤ t) {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : (HungAll t k).Free G) :
    (G.edgeFinset.card : ℝ) ≤ (2 / 3 : ℝ) ^ (3 / 2 : ℝ) * √((t : ℝ) - 1) *
      (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) +
      (4 * (1 + 2 * ((2 + t + (2 + t) * k * (t + 1) : ℕ) : ℝ)) / 2 +
        ((2 + t + (2 + t) * k * (t + 1) : ℕ) : ℝ)) * Fintype.card V := by
  classical
  set N := 2 + t + (2 + t) * k * (t + 1) with hNdef
  have hM : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  obtain ⟨S, hS, hbad⟩ := exists_bad G t N
  obtain ⟨s, hs0, hs1, -, hs⟩ := weighted (adjR (cleaned G S)) (adjR_or _) (adjR_symm _)
    (univ.filter fun c => Rich G t N c) S hM hS
    (fun u v _ hv hu hR => common_le univ fun W _ hW => by
      simp only [mem_filter, mem_univ, true_and, not_and_or] at hR
      rcases hR with h | h
      · exact poor_common hbad h hv W hW
      · exact poor_common hbad h hu W fun w hw => (hW w hw).symm)
    (fun u hu v hv huv => common_le _ fun W hWR hW => by
      simp only [mem_filter, mem_univ, true_and] at hu hv
      by_contra hc
      obtain ⟨φ, hφ, hK, hl, hr⟩ := core_map huv (not_lt.1 hc) hW
      refine hG (hang_isContained (N := N) φ hφ (fun a b h => (hK a b h).1) ?_ (by simp [hNdef]))
      rintro ⟨c | c, j⟩
      · rcases hl c with h | h <;> simpa [h]
      · exact (mem_filter.1 (hWR (hr c))).2)
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hE : 0 ≤ ∑ u, ∑ v, adjR (cleaned G S) u v := sum_nonneg fun u _ => sum_nonneg fun v _ => by
    rcases adjR_or (cleaned G S) u v with h | h <;> simp [h]
  have hκ : (2 * ((2 / 3 : ℝ) ^ (3 / 2 : ℝ) * √((t : ℝ) - 1))) ^ 2 =
      32 / 27 * ((t : ℝ) - 1) := by
    rw [mul_pow, mul_pow, rpow_sq (by norm_num), Real.sq_sqrt hM]
    ring
  refine finish hn (by positivity) (by positivity) (hs.trans ?_)
    (by rw [← sum_adjR]; exact cleaned_sum G hS)
  rw [hκ]
  have h1 := mul_le_mul_of_nonneg_left (cubic_bound hn hs1) hM
  have h2 := mul_le_mul_of_nonneg_right hs1
    (by positivity : 0 ≤ 4 * (1 + 2 * (N : ℝ)) * ∑ u, ∑ v, adjR (cleaned G S) u v)
  linarith

lemma upper_centers {t k : ℕ} (ht : 1 ≤ t) {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : (HungCenters t k).Free G) :
    (G.edgeFinset.card : ℝ) ≤ √((t : ℝ) - 1) / 2 * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) +
      (4 * (1 + 2 * ((2 + t + 2 * k * (t + 1) : ℕ) : ℝ)) / 2 +
        ((2 + t + 2 * k * (t + 1) : ℕ) : ℝ)) * Fintype.card V := by
  classical
  set N := 2 + t + 2 * k * (t + 1) with hNdef
  have hM : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  obtain ⟨S, hS, hbad⟩ := exists_bad G t N
  obtain ⟨s, -, -, hs1, hs⟩ := weighted (adjR (cleaned G S)) (adjR_or _) (adjR_symm _)
    ∅ S hM hS
    (fun u v huv hv hu _ => common_le univ fun W _ hW => by
      by_cases h1 : Rich G t N u
      · by_cases h2 : Rich G t N v
        · by_contra hc
          obtain ⟨φ, hφ, hK, hl, -⟩ := core_map huv (not_lt.1 hc) hW
          refine hG (hang_isContained (N := N) φ hφ (fun a b h => (hK a b h).1) ?_
            (by simp [hNdef]))
          rintro ⟨c, j⟩
          rcases hl c with h | h <;> simpa [h]
        · exact poor_common hbad h2 hu W fun w hw => (hW w hw).symm
      · exact poor_common hbad h1 hv W hW)
    (by simp)
  rw [hs1 rfl] at hs
  refine finish (Nat.cast_nonneg _) (by positivity) (by positivity) (hs.trans (le_of_eq ?_))
    (by rw [← sum_adjR]; exact cleaned_sum G hS)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.sq_sqrt hM]
  ring

def clone {V I : Type} (F : SimpleGraph V) (x : I → V) : SimpleGraph (V ⊕ I) where
  Adj p q := F.Adj (Sum.elim id x p) (Sum.elim id x q) ∧ (p.isLeft ∨ q.isLeft)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma clone_sum {V I : Type} [Fintype V] [Fintype I] (F : SimpleGraph V) (x : I → V) :
    ∑ p, ∑ q, adjR (clone F x) p q = ∑ u, ∑ v, adjR F u v + 2 * ∑ i, ∑ v, adjR F (x i) v := by
  have h1 : ∀ u v, adjR (clone F x) (.inl u) (.inl v) = adjR F u v := fun u v => by
    by_cases h : F.Adj u v <;> simp [adjR, clone, h]
  have h2 : ∀ u i, adjR (clone F x) (.inl u) (.inr i) = adjR F (x i) u := fun u i => by
    rw [adjR_symm F]
    by_cases h : F.Adj u (x i) <;> simp [adjR, clone, h]
  have h3 : ∀ i u, adjR (clone F x) (.inr i) (.inl u) = adjR F (x i) u := fun i u => by
    by_cases h : F.Adj (x i) u <;> simp [adjR, clone, h]
  have h4 : ∀ i j, adjR (clone F x) (.inr i) (.inr j) = 0 := fun i j => by simp [adjR, clone]
  simp only [Fintype.sum_sum_type, h1, h2, h3, h4, sum_const_zero, add_zero, sum_add_distrib]
  rw [sum_comm (f := fun u i => adjR F (x i) u)]
  ring

lemma clone_partner {V I : Type} {F : SimpleGraph V} {x : I → V} {t : ℕ} (hF : (K2 t).Free F)
    (hx : Function.Injective x) {i : I} {y : V ⊕ I} (hy : y ≠ .inr i) {f : Fin t → V ⊕ I}
    (hf : Function.Injective f)
    (h : ∀ j, (clone F x).Adj (.inr i) (f j) ∧ (clone F x).Adj y (f j)) : y = .inl (x i) := by
  classical
  have h1 : ∀ j, ∃ w, f j = .inl w := fun j => by
    have h2 := (h j).1.2
    rcases hj : f j with w | w
    · exact ⟨w, rfl⟩
    · simp [hj] at h2
  choose w hw using h1
  have hwi : Function.Injective w := fun a b hab => hf (by rw [hw, hw, hab])
  have hp : x i = Sum.elim id x y := by
    by_contra hne
    obtain ⟨φ, hφ, hK, -, -⟩ := core_map (G := F) (W := univ.image w) (t := t) hne
      (by rw [card_image_of_injective _ hwi]; simp) (fun z hz => by
        obtain ⟨j, -, rfl⟩ := mem_image.1 hz
        have h2 := h j
        rw [hw] at h2
        exact ⟨h2.1.1, h2.2.1⟩)
    exact hF ⟨⟨⟨φ, fun {a b} => hK a b⟩, hφ⟩⟩
  rcases y with v | j
  · exact congrArg Sum.inl hp.symm
  · exact absurd (congrArg Sum.inr (hx hp).symm) hy

lemma two_partners {t k : ℕ} (hk : 1 ≤ k) (h : 2 ≤ k ∨ t = 2) (c : Fin 2 ⊕ Fin t) :
    ∃ y z, y ≠ z ∧ y ≠ .inl c ∧ z ≠ .inl c ∧
      (∃ f, Function.Injective f ∧ ∀ i : Fin t, (HungAll t k).Adj (.inl c) (f i) ∧
        (HungAll t k).Adj y (f i)) ∧
      ∃ f, Function.Injective f ∧ ∀ i : Fin t, (HungAll t k).Adj (.inl c) (f i) ∧
        (HungAll t k).Adj z (f i) := by
  have key : ∀ j : Fin k, ∃ f, Function.Injective f ∧ ∀ i : Fin t,
      (HungAll t k).Adj (.inl c) (f i) ∧ (HungAll t k).Adj (.inr ((c, j), none)) (f i) := fun j =>
    ⟨fun i => .inr ((c, j), some i), fun a b hab => by simpa using hab, fun i => by
      simp [HungAll, hang]⟩
  rcases h with h | rfl
  · exact ⟨.inr ((c, ⟨0, by omega⟩), none), .inr ((c, ⟨1, by omega⟩), none), by simp, by simp,
      by simp, key _, key _⟩
  · rcases c with c | c
    · exact ⟨.inr ((.inl c, ⟨0, hk⟩), none), .inl (.inl (1 - c)), by simp, by simp,
        by fin_cases c <;> simp, key _, fun i => .inl (.inr i), fun a b hab => by simpa using hab,
        fun i => by simp [HungAll, hang]⟩
    · exact ⟨.inr ((.inr c, ⟨0, hk⟩), none), .inl (.inr (1 - c)), by simp, by simp,
        by fin_cases c <;> simp, key _, fun i => .inl (.inl i), fun a b hab => by simpa using hab,
        fun i => by simp [HungAll, hang]⟩

lemma clone_free {V I : Type} {F : SimpleGraph V} {x : I → V} {t k : ℕ} (hF : (K2 t).Free F)
    (hx : Function.Injective x) (hk : 1 ≤ k) (h : 2 ≤ k ∨ t = 2) :
    (HungAll t k).Free (clone F x) := by
  rintro ⟨ψ⟩
  have hψ : Function.Injective ψ := ψ.injective
  have ha : ∀ {a b}, (HungAll t k).Adj a b → (clone F x).Adj (ψ a) (ψ b) := ψ.toHom.map_adj
  have h1 : ∀ c, ∃ v, ψ (.inl c) = .inl v := fun c => by
    rcases hc : ψ (.inl c) with v | i
    · exact ⟨v, rfl⟩
    obtain ⟨y, z, hyz, hy, hz, ⟨f, hf, hf'⟩, ⟨g, hg, hg'⟩⟩ := two_partners hk h c
    have e1 := clone_partner hF hx (y := ψ y) (fun e => hy (hψ (e.trans hc.symm)))
      (hψ.comp hf) fun j => ⟨hc ▸ ha (hf' j).1, ha (hf' j).2⟩
    have e2 := clone_partner hF hx (y := ψ z) (fun e => hz (hψ (e.trans hc.symm)))
      (hψ.comp hg) fun j => ⟨hc ▸ ha (hg' j).1, ha (hg' j).2⟩
    exact absurd (hψ (e1.trans e2.symm)) hyz
  choose v hv using h1
  refine hF ⟨⟨⟨v, fun {a b} hab => ?_⟩, fun a b hab => ?_⟩⟩
  · have h2 : (HungAll t k).Adj (.inl a) (.inl b) := by
      simp only [HungAll, hang, SimpleGraph.fromRel_adj]
      exact ⟨fun e => hab.ne (Sum.inl_injective e), Or.inl hab⟩
    have h3 := ha h2
    rw [hv, hv] at h3
    exact h3.1
  · exact Sum.inl_injective (hψ (by rw [hv, hv]; exact congrArg Sum.inl hab))

lemma lower_all {t k : ℕ} (hk : 1 ≤ k) (h : 2 ≤ k ∨ t = 2) (m : ℕ) :
    2 * extremalNumber (2 * m) (K2 t) ≤ extremalNumber (3 * m) (HungAll t k) := by
  classical
  have hcard : Fintype.card (Fin m ⊕ Fin m) = 2 * m := by simp; ring
  have hcard' : Fintype.card ((Fin m ⊕ Fin m) ⊕ Fin m) = 3 * m := by simp; ring
  have key : extremalNumber (2 * m) (K2 t) ≤ extremalNumber (3 * m) (HungAll t k) / 2 := by
    rw [← hcard, extremalNumber_le_iff]
    intro F _ hF
    rw [Nat.le_div_iff_mul_le two_pos]
    have h1 : ∀ x : Fin m → Fin m ⊕ Fin m, Function.Injective x →
        (F.edgeFinset.card : ℝ) + ∑ i, ∑ v, adjR F (x i) v ≤
          extremalNumber (3 * m) (HungAll t k) := fun x hx => by
      have h2 := card_edgeFinset_le_extremalNumber (clone_free (k := k) hF hx hk h)
      rw [hcard'] at h2
      have h3 : ((clone F x).edgeFinset.card : ℝ) ≤ extremalNumber (3 * m) (HungAll t k) := by
        exact_mod_cast h2
      have h4 := clone_sum F x
      rw [sum_adjR, sum_adjR] at h4
      linarith
    have h2 := sum_adjR F
    rw [Fintype.sum_sum_type] at h2
    have h3 := h1 Sum.inl Sum.inl_injective
    have h4 := h1 Sum.inr Sum.inr_injective
    have h5 : (F.edgeFinset.card : ℝ) * 2 ≤ extremalNumber (3 * m) (HungAll t k) := by linarith
    exact_mod_cast h5
  omega

lemma ex_mono {W : Type} {H : SimpleGraph W} (hH : ∀ w, ∃ w', H.Adj w w') {a b : ℕ}
    (hab : a ≤ b) : extremalNumber a H ≤ extremalNumber b H := by
  classical
  rw [← Fintype.card_fin a, extremalNumber_le_iff]
  intro G _ hG
  let e : Fin a ↪ Fin b := Fin.castLEEmb hab
  have h1 : H.Free (G.map e) := by
    rintro ⟨ψ⟩
    have h2 : ∀ w, ∃ v, e v = ψ w := fun w => by
      obtain ⟨w', hw⟩ := hH w
      obtain ⟨v, -, -, h, -⟩ := (SimpleGraph.map_adj e G _ _).1 (ψ.toHom.map_adj hw)
      exact ⟨v, h⟩
    choose p hp using h2
    refine hG ⟨⟨⟨p, fun {u v} huv => ?_⟩, fun u v huv => ?_⟩⟩
    · have h3 : (G.map e).Adj (ψ u) (ψ v) := ψ.toHom.map_adj huv
      rwa [← hp, ← hp, SimpleGraph.map_adj_apply] at h3
    · exact ψ.injective ((hp u).symm.trans ((congrArg e huv).trans (hp v)))
  have h2 := card_edgeFinset_le_extremalNumber h1
  rw [Fintype.card_fin] at h2
  exact le_trans (le_of_eq (by convert (SimpleGraph.card_edgeFinset_map e G).symm)) h2

lemma turan_of_bounds {W : Type} {H : SimpleGraph W} {c C : ℝ} {l : ℕ → ℝ}
    (hup : ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ c * (n : ℝ) ^ (3 / 2 : ℝ) + C * n)
    (hl : Tendsto l atTop (𝓝 c))
    (hlow : ∀ᶠ n : ℕ in atTop, l n ≤ (extremalNumber n H : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) :
    TuranConstant H c := by
  have h1 : Tendsto (fun n : ℕ => c + C * (n : ℝ) ^ (-(1 / 2) : ℝ)) atTop (𝓝 (c + C * 0)) :=
    ((((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul C).const_add c)
  rw [mul_zero, add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h1 hlow ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (n : ℝ) ^ (-(1 / 2) : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n := by
    rw [← Real.rpow_add hn']
    norm_num
  rw [div_le_iff₀ (by positivity), add_mul, mul_assoc, h2]
  exact hup n

lemma third_ratio : Tendsto (fun n : ℕ => ((2 * (n / 3) : ℕ) : ℝ) / n) atTop (𝓝 (2 / 3)) := by
  have h1 := ((tendsto_nat_floor_mul_div_atTop (by norm_num : (0 : ℝ) ≤ 1 / 3)).comp
    tendsto_natCast_atTop_atTop).const_mul 2
  have h2 : (2 : ℝ) * (1 / 3) = 2 / 3 := by norm_num
  rw [h2] at h1
  refine h1.congr fun n => ?_
  have h3 : ⌊(1 / 3 : ℝ) * n⌋₊ = n / 3 := by
    rw [← Nat.floor_div_eq_div (K := ℝ) n 3]
    congr 1
    push_cast
    ring
  simp only [Function.comp, h3]
  push_cast
  ring

lemma upper_bound {W : Type} {H : SimpleGraph W} {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (n : ℕ)
    (h : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], H.Free G →
      (G.edgeFinset.card : ℝ) ≤ c * (Fintype.card (Fin n) : ℝ) ^ (3 / 2 : ℝ) +
        C * Fintype.card (Fin n)) :
    (extremalNumber n H : ℝ) ≤ c * (n : ℝ) ^ (3 / 2 : ℝ) + C * n := by
  have h1 := (extremalNumber_le_iff_of_nonneg (V := Fin n) H
    (m := c * (Fintype.card (Fin n) : ℝ) ^ (3 / 2 : ℝ) + C * Fintype.card (Fin n))
    (by positivity)).2 fun G _ hG => h G hG
  simpa only [Fintype.card_fin] using h1

lemma no_isolated {t k : ℕ} (ht : 1 ≤ t) (w : (Fin 2 ⊕ Fin t) ⊕
    ((Fin 2 ⊕ Fin t) × Fin k) × Option (Fin t)) : ∃ w', (HungAll t k).Adj w w' := by
  rcases w with (c | c) | ⟨j, _ | i⟩
  · exact ⟨.inl (.inr ⟨0, ht⟩), by simp [HungAll, hang]⟩
  · exact ⟨.inl (.inl 0), by simp [HungAll, hang]⟩
  · exact ⟨.inr (j, some ⟨0, ht⟩), by simp [HungAll, hang]⟩
  · exact ⟨.inr (j, none), by simp [HungAll, hang]⟩

lemma limit_all {t k : ℕ} {C : ℝ} (ht : 1 ≤ t) (hk : 1 ≤ k) (h : 2 ≤ k ∨ t = 2)
    (hup : ∀ n : ℕ, (extremalNumber n (HungAll t k) : ℝ) ≤
      (2 / 3 : ℝ) ^ (3 / 2 : ℝ) * √((t : ℝ) - 1) * (n : ℝ) ^ (3 / 2 : ℝ) + C * n)
    (hF : TuranConstant (K2 t) (√((t : ℝ) - 1) / 2)) :
    TuranConstant (HungAll t k) ((2 / 3 : ℝ) ^ (3 / 2 : ℝ) * √((t : ℝ) - 1)) := by
  have h3 : Tendsto (fun n : ℕ => 2 * (n / 3)) atTop atTop :=
    tendsto_atTop.2 fun b => by
      filter_upwards [eventually_ge_atTop (3 * b)] with n hn
      omega
  have h1 := ((hF.comp h3).mul (third_ratio.rpow_const (p := 3 / 2)
    (Or.inl (by norm_num)))).const_mul 2
  have h2 : 2 * (√((t : ℝ) - 1) / 2 * (2 / 3 : ℝ) ^ (3 / 2 : ℝ)) =
      (2 / 3 : ℝ) ^ (3 / 2 : ℝ) * √((t : ℝ) - 1) := by ring
  rw [h2] at h1
  refine turan_of_bounds hup h1 ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm : (0 : ℝ) < ((2 * (n / 3) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * (n / 3))
  have h4 : 2 * extremalNumber (2 * (n / 3)) (K2 t) ≤ extremalNumber n (HungAll t k) :=
    (lower_all hk h _).trans (ex_mono (no_isolated ht) (by omega))
  have h5 : (2 : ℝ) * extremalNumber (2 * (n / 3)) (K2 t) ≤ extremalNumber n (HungAll t k) := by
    exact_mod_cast h4
  have h6 : 0 < ((2 * (n / 3) : ℕ) : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hm _
  simp only [Function.comp]
  rw [Real.div_rpow hm.le hn'.le, div_mul_div_cancel₀ h6.ne', ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h5 (by positivity)

theorem hanging_constant (t k : ℕ) (ht : 2 ≤ t) (hk : 1 ≤ k) :
    (∃ C : ℝ, ∀ n : ℕ, (extremalNumber n (HungAll t k) : ℝ) ≤
      (2 / 3 : ℝ) ^ (3 / 2 : ℝ) * √((t : ℝ) - 1) * (n : ℝ) ^ (3 / 2 : ℝ) + C * n) ∧
    (2 ≤ k ∨ t = 2 → ∀ m : ℕ,
      2 * extremalNumber (2 * m) (K2 t) ≤ extremalNumber (3 * m) (HungAll t k)) ∧
    (2 ≤ k ∨ t = 2 → TuranConstant (K2 t) (√((t : ℝ) - 1) / 2) →
      TuranConstant (HungAll t k) ((2 / 3 : ℝ) ^ (3 / 2 : ℝ) * √((t : ℝ) - 1))) ∧
    (∃ C : ℝ, ∀ n : ℕ, extremalNumber n (K2 t) ≤ extremalNumber n (HungCenters t k) ∧
      (extremalNumber n (HungCenters t k) : ℝ) ≤
        √((t : ℝ) - 1) / 2 * (n : ℝ) ^ (3 / 2 : ℝ) + C * n) ∧
    (TuranConstant (K2 t) (√((t : ℝ) - 1) / 2) →
      TuranConstant (HungCenters t k) (√((t : ℝ) - 1) / 2)) := by
  have ht' : 1 ≤ t := by omega
  have hall := fun n : ℕ => upper_bound (H := HungAll t k) (by positivity) (by positivity) n
    fun G _ hG => upper_all ht' hG
  have hcen := fun n : ℕ => upper_bound (H := HungCenters t k) (by positivity) (by positivity) n
    fun G _ hG => upper_centers ht' hG
  have hsub : ∀ n, extremalNumber n (K2 t) ≤ extremalNumber n (HungCenters t k) := fun n =>
    IsContained.extremalNumber_le ⟨⟨⟨Sum.inl, fun {a b} hab => by
      simp only [HungCenters, hang, SimpleGraph.fromRel_adj]
      exact ⟨fun e => hab.ne (Sum.inl_injective e), Or.inl hab⟩⟩, Sum.inl_injective⟩⟩
  refine ⟨⟨_, hall⟩, fun h m => lower_all hk h m, fun h hF => limit_all ht' hk h hall hF,
    ⟨_, fun n => ⟨hsub n, hcen n⟩⟩, fun hF => turan_of_bounds hcen hF ?_⟩
  exact Eventually.of_forall fun n =>
    div_le_div_of_nonneg_right (by exact_mod_cast hsub n) (by positivity)

end Erdos713.HangingCopies
