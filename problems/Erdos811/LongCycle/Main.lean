import Mathlib

namespace Erdos811.LongCycle

universe u

def BalancedColouring {n m : ℕ} (c : Sym2 (Fin n) → Fin m) (t : ℕ) : Prop :=
  ∀ (v : Fin n) (a : Fin m), (Finset.univ.filter fun w => w ≠ v ∧ c s(v, w) = a).card = t

def RainbowCopy {W : Type u} (H : SimpleGraph W) {n m : ℕ} (c : Sym2 (Fin n) → Fin m) : Prop :=
  ∃ f : W ↪ Fin n, Set.InjOn (fun e : Sym2 W => c (e.map f)) H.edgeSet

def RainbowProperty {W : Type u} (H : SimpleGraph W) : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → n ≡ 1 [MOD H.edgeSet.ncard] →
    ∀ c : Sym2 (Fin n) → Fin H.edgeSet.ncard,
      BalancedColouring c ((n - 1) / H.edgeSet.ncard) → RainbowCopy H c

section Operators

variable {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C]

def nb (c : V → V → C) (a : C) (y : V) : Finset V :=
  Finset.univ.filter fun x => x ≠ y ∧ c x y = a

noncomputable def T (c : V → V → C) (t : ℕ) (a : C) (f : V → ℝ) (y : V) : ℝ :=
  (∑ x ∈ nb c a y, f x) / t

noncomputable def W (c : V → V → C) (t : ℕ) (u : V) : List C → V → ℝ
  | [], y => if y = u then 1 else 0
  | a :: w, y => T c t a (W c t u w) y

structure Reg (c : V → V → C) (t : ℕ) : Prop where
  symm : ∀ x y, c x y = c y x
  card : ∀ a y, (nb c a y).card = t
  pos : 0 < t

variable {c : V → V → C} {t : ℕ}

lemma mem_nb {a : C} {x y : V} : x ∈ nb c a y ↔ x ≠ y ∧ c x y = a := by
  simp [nb]

lemma nb_symm (h : Reg c t) {a : C} {x y : V} : x ∈ nb c a y ↔ y ∈ nb c a x := by
  rw [mem_nb, mem_nb, h.symm x y]
  exact ⟨fun ⟨p, q⟩ => ⟨p.symm, q⟩, fun ⟨p, q⟩ => ⟨p.symm, q⟩⟩

lemma T_nonneg {a : C} {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (y : V) : 0 ≤ T c t a f y :=
  div_nonneg (Finset.sum_nonneg fun x _ => hf x) (Nat.cast_nonneg t)

lemma T_adj (h : Reg c t) (a : C) (f g : V → ℝ) :
    ∑ y, T c t a f y * g y = ∑ y, f y * T c t a g y := by
  have e1 : ∀ y, T c t a f y * g y = (∑ x, if x ∈ nb c a y then f x * g y else 0) / t := by
    intro y
    rw [T, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_ite_mem, Finset.univ_inter]
  have e2 : ∀ y, f y * T c t a g y = (∑ x, if x ∈ nb c a y then f y * g x else 0) / t := by
    intro y
    rw [T, mul_div_assoc', Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [e1, e2, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [nb_symm h (x := x) (y := y)]

lemma T_one (h : Reg c t) (a : C) (y : V) : T c t a (fun _ => 1) y = 1 := by
  have : (t : ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  simp [T, h.card, this]

lemma T_sum (h : Reg c t) (a : C) (f : V → ℝ) : ∑ y, T c t a f y = ∑ y, f y := by
  have := T_adj h a f (fun _ => 1)
  simpa [T_one h] using this

lemma T_add (a : C) (f g : V → ℝ) (y : V) :
    T c t a (fun x => f x + g x) y = T c t a f y + T c t a g y := by
  simp [T, Finset.sum_add_distrib, add_div]

lemma T_le (h : Reg c t) {a : C} {f : V → ℝ} {M : ℝ} (hf : ∀ x, f x ≤ M) (y : V) :
    T c t a f y ≤ M := by
  have ht : (0 : ℝ) < t := by exact_mod_cast h.pos
  rw [T, div_le_iff₀ ht]
  calc ∑ x ∈ nb c a y, f x ≤ ∑ _x ∈ nb c a y, M := Finset.sum_le_sum fun x _ => hf x
    _ = M * t := by rw [Finset.sum_const, h.card, nsmul_eq_mul, mul_comm]

lemma T_sq (h : Reg c t) (a : C) (f : V → ℝ) :
    ∑ y, T c t a f y ^ 2 ≤ ∑ y, f y ^ 2 := by
  have ht : (0 : ℝ) < t := by exact_mod_cast h.pos
  calc ∑ y, T c t a f y ^ 2 ≤ ∑ y, T c t a (fun x => f x ^ 2) y := by
        refine Finset.sum_le_sum fun y _ => ?_
        have := sq_sum_le_card_mul_sum_sq (s := nb c a y) (f := f)
        rw [h.card] at this
        rw [T, T, div_pow, div_le_div_iff₀ (by positivity) ht]
        nlinarith
    _ = _ := T_sum h a _

lemma T_colors (h : Reg c t) (S : Finset C) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (y : V) :
    ∑ a ∈ S, T c t a f y ≤ (∑ x, f x) / t := by
  have ht : (0 : ℝ) < t := by exact_mod_cast h.pos
  simp_rw [T, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ ht.le
  rw [← Finset.sum_biUnion]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hf x
  · intro a _ b _ hab
    refine Finset.disjoint_left.2 fun x hx hy => hab ?_
    rw [← (mem_nb.1 hx).2, ← (mem_nb.1 hy).2]

lemma T_pair (h : Reg c t) (S : Finset C) {f g : V → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) :
    ∑ a ∈ S, ∑ y, T c t a f y * g y ≤ (∑ x, f x) * (∑ x, g x) / t := by
  rw [Finset.sum_comm]
  calc ∑ y, ∑ a ∈ S, T c t a f y * g y ≤ ∑ y, (∑ x, f x) / t * g y := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (T_colors h S hf y) (hg y)
    _ = _ := by rw [← Finset.mul_sum, div_mul_eq_mul_div]

variable {u : V}

lemma W_nonneg (w : List C) (y : V) : 0 ≤ W c t u w y := by
  induction w generalizing y with
  | nil => simp only [W]; split_ifs <;> norm_num
  | cons a w ih => exact T_nonneg ih y

lemma W_sum (h : Reg c t) (w : List C) : ∑ y, W c t u w y = 1 := by
  induction w with
  | nil => simp [W]
  | cons a w ih => rw [← ih]; exact T_sum h a _

lemma W_le (h : Reg c t) (a : C) (w : List C) (y : V) : W c t u (a :: w) y ≤ 1 / t := by
  have ht : (0 : ℝ) < t := by exact_mod_cast h.pos
  rw [W, T]
  refine div_le_div_of_nonneg_right ?_ ht.le
  rw [← W_sum (u := u) h w]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => W_nonneg w x

lemma W_pair (h : Reg c t) (w v : List C) :
    ∑ y, W c t u v y * W c t u w y = W c t u (w.reverse ++ v) u := by
  induction w generalizing v with
  | nil => simp [W]
  | cons a w ih =>
    have := ih (a :: v)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, ← this]
    exact (T_adj h a _ _).symm

def Good (c : V → V → C) (u : V) : List C → V → Finset V → Prop
  | [], _, _ => False
  | [a], y, _ => u ∈ nb c a y
  | a :: b :: w, y, X => ∃ x ∈ nb c a y, x ∉ X ∧ Good c u (b :: w) x (insert x X)

lemma W_bad (h : Reg c t) (w : List C) : ∀ (a : C) (y : V) (X : Finset V),
    ¬ Good c u (a :: w) y X →
      W c t u (a :: w) y ≤ w.length * (X.card + w.length + 1) / (t : ℝ) ^ 2 := by
  have ht : (0 : ℝ) < t := by exact_mod_cast h.pos
  induction w with
  | nil =>
    intro a y X hg
    simp only [Good] at hg
    have : W c t u [a] y = 0 := by
      simp only [W, T]
      rw [Finset.sum_ite_eq', ite_eq_right hg, zero_div]
    simp [this]
  | cons b w ih =>
    intro a y X hg
    simp only [Good, not_exists, not_and] at hg
    set K : ℝ := w.length * (X.card + 1 + w.length + 1) / (t : ℝ) ^ 2 with hK
    have hK0 : 0 ≤ K := by positivity
    have key : ∑ x ∈ nb c a y, W c t u (b :: w) x ≤ X.card * (1 / t) + t * K := by
      rw [← Finset.sum_filter_add_sum_filter_not (nb c a y) (fun x => x ∈ X)]
      refine add_le_add ?_ ?_
      · calc _ ≤ ∑ _x ∈ (nb c a y).filter (fun x => x ∈ X), (1 / t : ℝ) :=
              Finset.sum_le_sum fun x _ => W_le h b w x
          _ = ((nb c a y).filter (fun x => x ∈ X)).card * (1 / t : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2
      · calc _ ≤ ∑ _x ∈ (nb c a y).filter (fun x => x ∉ X), K := by
              refine Finset.sum_le_sum fun x hx => ?_
              obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
              have := ih b x (insert x X) (hg x hx1 hx2)
              rw [Finset.card_insert_of_notMem hx2] at this
              push_cast at this
              exact this
          _ = ((nb c a y).filter (fun x => x ∉ X)).card * K := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right ?_ hK0
              rw [← h.card a y]
              exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    rw [W, T, div_le_iff₀ ht]
    refine key.trans ?_
    rw [hK, List.length_cons]
    push_cast
    have e1 : (X.card : ℝ) * (1 / t) + t * (w.length * (X.card + 1 + w.length + 1) / (t : ℝ) ^ 2)
        = (X.card + w.length * (X.card + 1 + w.length + 1)) / t := by
      field_simp
    have e2 : ((w.length : ℝ) + 1) * (X.card + (w.length + 1) + 1) / (t : ℝ) ^ 2 * t
        = ((w.length : ℝ) + 1) * (X.card + (w.length + 1) + 1) / t := by
      field_simp
    rw [e1, e2]
    refine div_le_div_of_nonneg_right ?_ ht.le
    nlinarith

lemma Good.path (w : List C) : ∀ (a : C) (y : V) (X : Finset V), Good c u (a :: w) y X →
    ∃ v : ℕ → V, v 0 = y ∧ v (w.length + 1) = u ∧
      (∀ i, ∀ hi : i < w.length + 1, v (i + 1) ∈ nb c ((a :: w)[i]'(by simpa using hi)) (v i)) ∧
      (∀ i, 0 < i → i < w.length + 1 → v i ∉ X) ∧
      (∀ i j, 0 < i → i < j → j < w.length + 1 → v i ≠ v j) := by
  induction w with
  | nil =>
    intro a y X hg
    simp only [Good] at hg
    refine ⟨fun i => if i = 0 then y else u, by simp, by simp, ?_, ?_, ?_⟩
    · intro i hi
      have : i = 0 := by simpa using hi
      subst this
      simpa using hg
    · intro i h1 h2
      simp at h2
      omega
    · intro i j h1 h2 h3
      simp at h3
      omega
  | cons b w ih =>
    intro a y X hg
    simp only [Good] at hg
    obtain ⟨x, hx, hxX, hg⟩ := hg
    obtain ⟨v, v0, vl, hv, hX, hinj⟩ := ih b x (insert x X) hg
    refine ⟨fun i => if i = 0 then y else v (i - 1), by simp, by simpa using vl, ?_, ?_, ?_⟩
    · intro i hi
      rcases i with _ | i
      · simpa [v0] using hx
      · have := hv i (by simpa using hi)
        simpa using this
    · intro i h1 h2
      rcases i with _ | i
      · omega
      · rcases i with _ | i
        · simpa [v0] using hxX
        · have := hX (i + 1) (by omega) (by simpa using h2)
          simp only [Finset.mem_insert, not_or] at this
          simpa using this.2
    · intro i j h1 h2 h3
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [List.length_cons] at h3
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      rcases i with _ | i
      · have := hX j (by omega) (by omega)
        simp only [Finset.mem_insert, not_or] at this
        rw [v0]
        exact fun e => this.1 e.symm
      · exact hinj (i + 1) j (by omega) (by omega) (by omega)

lemma cycle_of_W (h : Reg c t) {k : ℕ} (hk : 2 ≤ k) {w : List C} (hl : w.length = k)
    (hn : w.Nodup) (hW : ((k : ℝ) ^ 2 - 1) / (t : ℝ) ^ 2 < W c t u w u) :
    ∃ v : ℕ → V, (∀ i j, i < j → j < k → v i ≠ v j) ∧
      ∀ i j, i < j → j < k → c (v i) (v ((i + 1) % k)) ≠ c (v j) (v ((j + 1) % k)) := by
  obtain ⟨a, w, rfl⟩ : ∃ a w', w = a :: w' := by
    cases w with
    | nil => simp at hl; omega
    | cons a w => exact ⟨a, w, rfl⟩
  have hg : Good c u (a :: w) u {u} := by
    by_contra hg
    have := W_bad h w a u {u} hg
    refine absurd (hW.trans_le this) (not_lt.2 (le_of_eq ?_))
    rw [← hl]
    simp only [Finset.card_singleton, List.length_cons]
    push_cast
    ring
  obtain ⟨v, v0, vl, hv, hX, hinj⟩ := Good.path w a u {u} hg
  simp only [List.length_cons] at hl
  subst hl
  have hmod : ∀ i, i < w.length + 1 → v ((i + 1) % (w.length + 1)) = v (i + 1) := by
    intro i hi
    rcases Nat.lt_or_ge (i + 1) (w.length + 1) with h1 | h1
    · rw [Nat.mod_eq_of_lt h1]
    · have : i + 1 = w.length + 1 := by omega
      rw [this, Nat.mod_self, v0, vl]
  refine ⟨v, ?_, ?_⟩
  · intro i j hij hj
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have := hX j hij hj
      rw [v0]
      exact fun e => this (by simp [← e])
    · exact hinj i j hi hij hj
  · intro i j hij hj
    rw [hmod i (by omega), hmod j hj]
    have h1 := (mem_nb.1 (hv i (by omega))).2
    have h2 := (mem_nb.1 (hv j hj)).2
    rw [h.symm, h1, h.symm, h2]
    intro e
    have := (List.Nodup.getElem_inj_iff hn).1 e
    omega

end Operators

section Pools

variable {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C]
variable {c : V → V → C} {t : ℕ} {u : V}

noncomputable def F (c : V → V → C) (t : ℕ) (u : V) (L : List (List C)) (y : V) : ℝ :=
  (L.map fun w => W c t u w y).sum

lemma F_cons (w : List C) (L : List (List C)) (y : V) :
    F c t u (w :: L) y = W c t u w y + F c t u L y := by simp [F]

lemma F_append (L L' : List (List C)) (y : V) :
    F c t u (L ++ L') y = F c t u L y + F c t u L' y := by simp [F]

lemma F_nonneg (L : List (List C)) (y : V) : 0 ≤ F c t u L y := by
  induction L with
  | nil => simp [F]
  | cons w L ih => rw [F_cons]; exact add_nonneg (W_nonneg w y) ih

lemma F_sum (h : Reg c t) (L : List (List C)) : ∑ y, F c t u L y = L.length := by
  induction L with
  | nil => simp [F]
  | cons w L ih =>
    simp_rw [F_cons]
    rw [Finset.sum_add_distrib, ih, W_sum h, List.length_cons]
    push_cast
    ring

lemma F_map (d : C) (L : List (List C)) (y : V) :
    F c t u (L.map (List.cons d)) y = T c t d (F c t u L) y := by
  induction L generalizing y with
  | nil => simp [F, T]
  | cons w L ih =>
    rw [List.map_cons, F_cons, ih]
    have : F c t u (w :: L) = fun x => W c t u w x + F c t u L x := funext fun x => F_cons w L x
    rw [this, T_add]
    rfl

lemma F_map_sq (h : Reg c t) (z : List C) (L : List (List C)) :
    ∑ y, F c t u (L.map (fun w => z ++ w)) y ^ 2 ≤ ∑ y, F c t u L y ^ 2 := by
  induction z with
  | nil => simp
  | cons a z ih =>
    have : L.map (fun w => (a :: z) ++ w) = (L.map (fun w => z ++ w)).map (List.cons a) := by
      simp [List.map_map, Function.comp_def]
    rw [this]
    simp_rw [F_map]
    exact (T_sq h a _).trans ih

lemma F_pair_one {f : V → ℝ} {K : ℝ} (L : List (List C))
    (hL : ∀ w ∈ L, ∑ y, f y * W c t u w y ≤ K) :
    ∑ y, f y * F c t u L y ≤ L.length * K := by
  induction L with
  | nil => simp [F]
  | cons w L ih =>
    simp_rw [F_cons, mul_add]
    rw [Finset.sum_add_distrib, List.length_cons]
    have h1 := hL w (by simp)
    have h2 := ih fun v hv => hL v (by simp [hv])
    push_cast
    linarith

lemma F_pair {K : ℝ} (L L' : List (List C))
    (hL : ∀ v ∈ L, ∀ w ∈ L', ∑ y, W c t u v y * W c t u w y ≤ K) :
    ∑ y, F c t u L y * F c t u L' y ≤ L.length * (L'.length * K) := by
  have : ∀ y, F c t u L y * F c t u L' y = F c t u L' y * F c t u L y := fun y => mul_comm _ _
  simp_rw [this]
  refine F_pair_one L fun v hv => ?_
  have : ∀ y, F c t u L' y * W c t u v y = W c t u v y * F c t u L' y := fun y => mul_comm _ _
  simp_rw [this]
  exact F_pair_one L' fun w hw => hL v hv w hw

structure St (S : Finset C) (i : ℕ) (R : Finset C) (w : List C) (L₁ L₂ : List (List C)) :
    Prop where
  sub : R ⊆ S
  card : R.card + i + 1 = S.card
  zero : w.length = i + 1 ∧ w.Nodup ∧ ∀ a ∈ w, a ∈ S ∧ a ∉ R
  one : ∀ v ∈ L₁, v.length = i ∧ v.Nodup ∧ ∀ a ∈ v, a ∈ S ∧ a ∉ R
  two : ∀ v ∈ L₂, v.length + 1 = i ∧ v.Nodup ∧ ∀ a ∈ v, a ∈ S ∧ a ∉ R
  len_one : L₁.length = i
  len_two : L₂.length = i.choose 2

lemma cons_ok {S R : Finset C} {d : C} (hd : d ∈ R) (hR : R ⊆ S) {v : List C}
    (hv : v.Nodup ∧ ∀ a ∈ v, a ∈ S ∧ a ∉ R) :
    (d :: v).Nodup ∧ ∀ a ∈ d :: v, a ∈ S ∧ a ∉ R.erase d := by
  refine ⟨List.nodup_cons.2 ⟨fun h => (hv.2 d h).2 hd, hv.1⟩, fun a ha => ?_⟩
  rcases List.mem_cons.1 ha with rfl | ha
  · exact ⟨hR hd, Finset.notMem_erase _ _⟩
  · exact ⟨(hv.2 a ha).1, fun h => (hv.2 a ha).2 (Finset.mem_of_mem_erase h)⟩

lemma St.step {S R : Finset C} {i : ℕ} {w : List C} {L₁ L₂ : List (List C)}
    (h : St S i R w L₁ L₂) {d : C} (hd : d ∈ R) :
    St S (i + 1) (R.erase d) (d :: w) (L₁.map (List.cons d) ++ [w])
      (L₂.map (List.cons d) ++ L₁) := by
  have mono : ∀ {v : List C}, (∀ a ∈ v, a ∈ S ∧ a ∉ R) → ∀ a ∈ v, a ∈ S ∧ a ∉ R.erase d :=
    fun hv a ha => ⟨(hv a ha).1, fun h' => (hv a ha).2 (Finset.mem_of_mem_erase h')⟩
  refine ⟨(Finset.erase_subset _ _).trans h.sub, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Finset.card_erase_add_one hd
    have := h.card
    omega
  · exact ⟨by simp [h.zero.1], cons_ok hd h.sub h.zero.2⟩
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hv
      exact ⟨by simp [(h.one v' hv').1], cons_ok hd h.sub (h.one v' hv').2⟩
    · rw [List.mem_singleton.1 hv]
      exact ⟨h.zero.1, h.zero.2.1, mono h.zero.2.2⟩
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hv
      exact ⟨by simp [(h.two v' hv').1], cons_ok hd h.sub (h.two v' hv').2⟩
    · exact ⟨by rw [(h.one v hv).1], (h.one v hv).2.1, mono (h.one v hv).2.2⟩
  · simp [h.len_one]
  · rw [List.length_append, List.length_map, h.len_one, h.len_two, Nat.choose_succ_succ' i 1,
      Nat.choose_one_right, add_comm]

lemma exists_color (h : Reg c t) {R : Finset C} {D α β : ℝ} (hD : 0 < D) (hR : D ≤ R.card)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) {f₀ f₁ f₂ : V → ℝ} (h₀ : ∀ y, 0 ≤ f₀ y) (h₁ : ∀ y, 0 ≤ f₁ y)
    (h₂ : ∀ y, 0 ≤ f₂ y) :
    ∃ d ∈ R, α * ∑ y, T c t d f₁ y * f₀ y + β * ∑ y, T c t d f₂ y * f₁ y ≤
      (α * ((∑ y, f₁ y) * ∑ y, f₀ y) + β * ((∑ y, f₂ y) * ∑ y, f₁ y)) / (t * D) := by
  have ht : (0 : ℝ) < t := by exact_mod_cast h.pos
  have hne : R.Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast hD.trans_le hR
  set M := α * ((∑ y, f₁ y) * ∑ y, f₀ y) + β * ((∑ y, f₂ y) * ∑ y, f₁ y) with hM
  have hM0 : 0 ≤ M := by
    have a₀ := Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => h₀ y
    have a₁ := Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => h₁ y
    have a₂ := Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => h₂ y
    positivity
  refine Finset.exists_le_of_sum_le hne ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  calc _ ≤ α * ((∑ y, f₁ y) * (∑ y, f₀ y) / t) + β * ((∑ y, f₂ y) * (∑ y, f₁ y) / t) :=
        add_le_add (mul_le_mul_of_nonneg_left (T_pair h R h₁ h₀) hα)
          (mul_le_mul_of_nonneg_left (T_pair h R h₂ h₁) hβ)
    _ = D * (M / (t * D)) := by rw [hM]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hR (by positivity)

lemma sq_step (h : Reg c t) (d : C) (f g : V → ℝ) :
    ∑ y, (T c t d f y + g y) ^ 2 ≤
      ∑ y, f y ^ 2 + 2 * ∑ y, T c t d f y * g y + ∑ y, g y ^ 2 := by
  have : ∑ y, (T c t d f y + g y) ^ 2 =
      ∑ y, T c t d f y ^ 2 + 2 * ∑ y, T c t d f y * g y + ∑ y, g y ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [this]
  linarith [T_sq h d f]

lemma pool (h : Reg c t) (u : V) (S : Finset C) (p : ℕ) {D α β : ℝ} (hD : 0 < D)
    (hS : D + p ≤ S.card) (hα : 0 ≤ α) (hβ : 0 ≤ β) : ∀ i : ℕ, i ≤ p →
    ∃ R w L₁ L₂, St S i R w L₁ L₂ ∧
      β * (∑ y, F c t u L₂ y ^ 2 + (p - i) * ∑ y, F c t u L₁ y ^ 2 +
          (p - i) * (p - i - 1) / 2 * ∑ y, W c t u w y ^ 2) +
        α * (∑ y, F c t u L₁ y ^ 2 + (p - i) * ∑ y, W c t u w y ^ 2) ≤
      (β * (p * (p - 1) / 2) + α * p) / t + 2 / (t * D) *
        ∑ j ∈ Finset.range i,
          (β * ((p - 1 - j) * j + j * (j * (j - 1) / 2 : ℝ)) + α * j) := by
  have ht : (0 : ℝ) < t := by exact_mod_cast h.pos
  have hcons : ∀ r : ℕ, (0 : ℝ) ≤ r * (r - 1) / 2 := by
    intro r
    rcases r with _ | r
    · simp
    · push_cast
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
  intro i
  induction i with
  | zero =>
    intro _
    have hne : S.Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < S.card := by
        have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        linarith
      exact_mod_cast this
    obtain ⟨a, ha⟩ := hne
    refine ⟨S.erase a, [a], [], [], ⟨Finset.erase_subset _ _, ?_, ?_, by simp, by simp, rfl, rfl⟩,
      ?_⟩
    · simpa using Finset.card_erase_add_one ha
    · simp [ha]
    · have e0 : ∑ y, W c t u [a] y ^ 2 ≤ 1 / t := by
        calc ∑ y, W c t u [a] y ^ 2 ≤ ∑ y, 1 / t * W c t u [a] y := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [sq]
              exact mul_le_mul_of_nonneg_right (W_le h a [] y) (W_nonneg _ _)
          _ = 1 / t := by rw [← Finset.mul_sum, W_sum h, mul_one]
      have hF : ∀ y, F c t u [] y = 0 := fun y => by simp [F]
      simp only [hF, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, sub_zero, mul_zero,
        add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      have h1 := mul_le_mul_of_nonneg_left e0 (mul_nonneg hβ (hcons p))
      have h2 := mul_le_mul_of_nonneg_left e0 (mul_nonneg hα (Nat.cast_nonneg (α := ℝ) p))
      calc _ = β * (p * (p - 1) / 2) * ∑ y, W c t u [a] y ^ 2 +
            α * p * ∑ y, W c t u [a] y ^ 2 := by ring
        _ ≤ _ := add_le_add h1 h2
        _ = _ := by ring
  | succ i ih =>
    intro hi
    obtain ⟨R, w, L₁, L₂, hst, hb⟩ := ih (by omega)
    have hRc : D ≤ R.card := by
      have h1 : (R.card : ℝ) + i + 1 = S.card := by exact_mod_cast hst.card
      have h2 : ((i : ℝ) + 1) ≤ p := by exact_mod_cast hi
      linarith
    obtain ⟨q, hq⟩ : ∃ q : ℕ, p = i + 1 + q := ⟨p - (i + 1), by omega⟩
    have hqr : (p : ℝ) = i + 1 + q := by exact_mod_cast hq
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    obtain ⟨d, hd, hx⟩ := exists_color h hD hRc (α := β * q + α) (β := β) (by positivity) hβ
      (f₀ := W c t u w) (f₁ := F c t u L₁) (f₂ := F c t u L₂) (W_nonneg w) (F_nonneg L₁)
      (F_nonneg L₂)
    rw [F_sum h, F_sum h, W_sum h, hst.len_one, hst.len_two, Nat.cast_choose_two] at hx
    refine ⟨_, _, _, _, hst.step hd, ?_⟩
    have g0 : ∑ y, W c t u (d :: w) y ^ 2 ≤ ∑ y, W c t u w y ^ 2 := T_sq h d _
    have g1 : ∑ y, F c t u (L₁.map (List.cons d) ++ [w]) y ^ 2 ≤ ∑ y, F c t u L₁ y ^ 2 +
        2 * ∑ y, T c t d (F c t u L₁) y * W c t u w y + ∑ y, W c t u w y ^ 2 := by
      have : ∀ y, F c t u (L₁.map (List.cons d) ++ [w]) y =
          T c t d (F c t u L₁) y + W c t u w y := by
        intro y
        rw [F_append, F_map]
        simp [F]
      simp_rw [this]
      exact sq_step h d _ _
    have g2 : ∑ y, F c t u (L₂.map (List.cons d) ++ L₁) y ^ 2 ≤ ∑ y, F c t u L₂ y ^ 2 +
        2 * ∑ y, T c t d (F c t u L₂) y * F c t u L₁ y + ∑ y, F c t u L₁ y ^ 2 := by
      have : ∀ y, F c t u (L₂.map (List.cons d) ++ L₁) y =
          T c t d (F c t u L₂) y + F c t u L₁ y := by
        intro y
        rw [F_append, F_map]
      simp_rw [this]
      exact sq_step h d _ _
    rw [Finset.sum_range_succ]
    set e0 := ∑ y, W c t u w y ^ 2
    set e1 := ∑ y, F c t u L₁ y ^ 2
    set e2 := ∑ y, F c t u L₂ y ^ 2
    set e0' := ∑ y, W c t u (d :: w) y ^ 2
    set e1' := ∑ y, F c t u (L₁.map (List.cons d) ++ [w]) y ^ 2
    set e2' := ∑ y, F c t u (L₂.map (List.cons d) ++ L₁) y ^ 2
    set x1 := ∑ y, T c t d (F c t u L₁) y * W c t u w y
    set x2 := ∑ y, T c t d (F c t u L₂) y * F c t u L₁ y
    set Q := ∑ j ∈ Finset.range i,
          (β * (((p : ℝ) - 1 - j) * j + j * (j * (j - 1) / 2 : ℝ)) + α * j)
    have k1 := mul_le_mul_of_nonneg_left g2 hβ
    have k2 := mul_le_mul_of_nonneg_left g1 (mul_nonneg hβ hq0)
    have k3 := mul_le_mul_of_nonneg_left g0 (mul_nonneg hβ (hcons q))
    have k4 := mul_le_mul_of_nonneg_left g1 hα
    have k5 := mul_le_mul_of_nonneg_left g0 (mul_nonneg hα hq0)
    have k6 : 2 * ((β * q + α) * x1 + β * x2) ≤ 2 / (t * D) *
        (β * (((p : ℝ) - 1 - i) * i + i * (i * (i - 1) / 2 : ℝ)) + α * i) := by
      calc _ ≤ 2 * _ := mul_le_mul_of_nonneg_left hx (by norm_num)
        _ = _ := by rw [hqr]; ring
    have k7 : (β * (e2 + ((p : ℝ) - i) * e1 + ((p : ℝ) - i) * (p - i - 1) / 2 * e0) +
        α * (e1 + ((p : ℝ) - i) * e0)) =
        β * (e2 + (q + 1) * e1 + (q + 1) * q / 2 * e0) + α * (e1 + (q + 1) * e0) := by
      rw [hqr]; ring
    have k8 : β * (e2' + ((p : ℝ) - ((i + 1 : ℕ) : ℝ)) * e1' +
        ((p : ℝ) - ((i + 1 : ℕ) : ℝ)) * (p - ((i + 1 : ℕ) : ℝ) - 1) / 2 * e0') +
        α * (e1' + ((p : ℝ) - ((i + 1 : ℕ) : ℝ)) * e0') =
        β * (e2' + q * e1' + q * (q - 1) / 2 * e0') + α * (e1' + q * e0') := by
      rw [hqr]; push_cast; ring
    rw [k7] at hb
    rw [k8]
    linarith

lemma sum_closed (P α β : ℝ) (i : ℕ) :
    ∑ j ∈ Finset.range i, (β * ((P - 1 - j) * j + j * (j * (j - 1) / 2 : ℝ)) + α * j) =
      β * ((P - 1) * (i * (i - 1) / 2) - (i - 1) * i * (2 * i - 1) / 4 +
        (i * (i - 1) / 2) ^ 2 / 2) + α * (i * (i - 1) / 2) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma pool_two (h : Reg c t) (u : V) (S : Finset C) {p : ℕ} (hp : 3 ≤ p) {D : ℝ} (hD : 0 < D)
    (hS : D + p ≤ S.card) :
    ∃ R w L₁ L₂, St S p R w L₁ L₂ ∧
      ∑ y, F c t u L₂ y ^ 2 ≤
        (p * (p - 1) / 2) ^ 2 * (2 / (p * (p - 1)) + 1 / D) / t := by
  have ht : (0 : ℝ) < t := by exact_mod_cast h.pos
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨R, w, L₁, L₂, hst, hb⟩ := pool h u S p hD hS le_rfl zero_le_one p le_rfl
  refine ⟨R, w, L₁, L₂, hst, ?_⟩
  rw [sum_closed] at hb
  have e1 : ∑ y, F c t u L₂ y ^ 2 ≤
      (p * (p - 1) / 2) / t + 2 / (t * D) * ((p + 1) * p * (p - 1) * (p - 2) / 8) := by
    refine le_trans (le_of_eq ?_) (hb.trans (le_of_eq ?_)) <;> ring
  refine e1.trans ?_
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have e2 : (p * (p - 1) / 2 : ℝ) ^ 2 * (2 / (p * (p - 1)) + 1 / D) / t =
      (p * (p - 1) / 2) / t + 2 / (t * D) * (p * (p - 1) * (p * (p - 1)) / 8) := by
    field_simp
    ring
  rw [e2]
  have h2 : (0 : ℝ) ≤ p * (p - 1) := by nlinarith
  have h3 : ((p : ℝ) + 1) * p * (p - 1) * (p - 2) / 8 ≤ p * (p - 1) * (p * (p - 1)) / 8 := by
    nlinarith
  have h4 : (0 : ℝ) ≤ 2 / (t * D) := by positivity
  linarith [mul_le_mul_of_nonneg_left h3 h4]

lemma pool_one (h : Reg c t) (u : V) (S : Finset C) {q : ℕ} (hq : 1 ≤ q) {D : ℝ} (hD : 0 < D)
    (hS : D + q ≤ S.card) :
    ∃ R w L₁ L₂, St S q R w L₁ L₂ ∧
      ∑ y, F c t u L₁ y ^ 2 ≤ (q : ℝ) ^ 2 * (1 / q + 1 / D) / t := by
  have ht : (0 : ℝ) < t := by exact_mod_cast h.pos
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨R, w, L₁, L₂, hst, hb⟩ := pool h u S q hD hS zero_le_one le_rfl q le_rfl
  refine ⟨R, w, L₁, L₂, hst, ?_⟩
  rw [sum_closed] at hb
  have e1 : ∑ y, F c t u L₁ y ^ 2 ≤ q / t + 2 / (t * D) * (q * (q - 1) / 2) := by
    refine le_trans (le_of_eq ?_) (hb.trans (le_of_eq ?_)) <;> ring
  refine e1.trans ?_
  have e2 : (q : ℝ) ^ 2 * (1 / q + 1 / D) / t = q / t + 2 / (t * D) * (q * q / 2) := by
    field_simp
  rw [e2]
  have h3 : (q : ℝ) * (q - 1) / 2 ≤ q * q / 2 := by nlinarith
  have h4 : (0 : ℝ) ≤ 2 / (t * D) := by positivity
  linarith [mul_le_mul_of_nonneg_left h3 h4]

omit [DecidableEq V] in
lemma overlap {f g : V → ℝ} {A B a b ν : ℝ} (hA : 0 < A) (hB : 0 < B) (ht : (0 : ℝ) < t)
    (hf : ∑ y, f y = A) (hg : ∑ y, g y = B) (hf2 : ∑ y, f y ^ 2 ≤ A ^ 2 * a / t)
    (hg2 : ∑ y, g y ^ 2 ≤ B ^ 2 * b / t) (hn : (Fintype.card V : ℝ) = ν * t) (hν : 0 < ν)
    (hab : 4 * (ν * a - 1) + (ν * b - 1) / 4 ≤ 39 / 20) :
    1 / 40 / (ν * t) * (A * B) ≤ ∑ y, f y * g y := by
  have hn0 : (0 : ℝ) < ν * t := by positivity
  set n := ν * t with hndef
  have key : 0 ≤ ∑ y, (2 / A * f y + 1 / (2 * B) * g y - 5 / (2 * n)) ^ 2 :=
    Finset.sum_nonneg fun y _ => sq_nonneg _
  have e : ∑ y, (2 / A * f y + 1 / (2 * B) * g y - 5 / (2 * n)) ^ 2 =
      4 / A ^ 2 * ∑ y, f y ^ 2 + 1 / (4 * B ^ 2) * ∑ y, g y ^ 2 +
        2 / (A * B) * ∑ y, f y * g y - 10 / (n * A) * ∑ y, f y - 5 / (2 * n * B) * ∑ y, g y +
        n * (25 / (4 * n ^ 2)) := by
    rw [← hn]
    simp only [Finset.mul_sum]
    rw [show (Fintype.card V : ℝ) * (25 / (4 * (Fintype.card V : ℝ) ^ 2)) =
      ∑ _y : V, 25 / (4 * (Fintype.card V : ℝ) ^ 2) by simp]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hn]
    field_simp
    ring
  rw [e, hf, hg] at key
  have e1 : 4 / A ^ 2 * ∑ y, f y ^ 2 ≤ 4 * (ν * a) / n := by
    calc _ ≤ 4 / A ^ 2 * (A ^ 2 * a / t) := mul_le_mul_of_nonneg_left hf2 (by positivity)
      _ = _ := by rw [hndef]; field_simp
  have e2 : 1 / (4 * B ^ 2) * ∑ y, g y ^ 2 ≤ (ν * b) / 4 / n := by
    calc _ ≤ 1 / (4 * B ^ 2) * (B ^ 2 * b / t) := mul_le_mul_of_nonneg_left hg2 (by positivity)
      _ = _ := by rw [hndef]; field_simp
  have e3 : 10 / (n * A) * A + 5 / (2 * n * B) * B - n * (25 / (4 * n ^ 2)) = 25 / 4 / n := by
    field_simp
    ring
  have e4 : (4 * (ν * a) + (ν * b) / 4 - 25 / 4) / n ≤ (- (1 / 20)) / n :=
    div_le_div_of_nonneg_right (by linarith) hn0.le
  have e5 : (4 * (ν * a) + (ν * b) / 4 - 25 / 4) / n =
      4 * (ν * a) / n + (ν * b) / 4 / n - 25 / 4 / n := by ring
  have e6 : 1 / 20 / n ≤ 2 / (A * B) * ∑ y, f y * g y := by
    have : (- (1 / 20 : ℝ)) / n = - (1 / 20 / n) := by ring
    linarith
  have hAB : 0 < A * B := by positivity
  calc 1 / 40 / n * (A * B) = A * B / 2 * (1 / 20 / n) := by ring
    _ ≤ A * B / 2 * (2 / (A * B) * ∑ y, f y * g y) :=
        mul_le_mul_of_nonneg_left e6 (by positivity)
    _ = _ := by field_simp

end Pools

section Words

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
variable {c : V → V → C} {t : ℕ} {u : V}

lemma numeric {s m ν : ℝ} (hs : 150 ≤ s) (h1 : 8 * s ≤ m) (h2 : m ≤ 8 * s + 7)
    (hν' : ν ≤ m + 1 / 1000) :
    4 * (ν * (2 / (s * (s - 1)) + 1 / (m - s)) - 1) +
      (ν * (1 / (3 * s) + 1 / (m - 1 - 4 * s)) - 1) / 4 ≤ 39 / 20 := by
  have p1 : 0 < s * (s - 1) := by nlinarith
  have p2 : 0 < m - s := by linarith
  have p3 : 0 < 3 * s := by linarith
  have p4 : 0 < m - 1 - 4 * s := by linarith
  have a1 : ν * (2 / (s * (s - 1))) ≤ 109 / 1000 := by
    rw [mul_div_assoc', div_le_iff₀ p1]
    nlinarith
  have a2 : ν * (1 / (m - s)) ≤ 1143 / 1000 := by
    rw [mul_div_assoc', div_le_iff₀ p2]
    linarith
  have a3 : ν * (1 / (3 * s)) ≤ 26823 / 10000 := by
    rw [mul_div_assoc', div_le_iff₀ p3]
    linarith
  have a4 : ν * (1 / (m - 1 - 4 * s)) ≤ 20034 / 10000 := by
    rw [mul_div_assoc', div_le_iff₀ p4]
    linarith
  rw [mul_add, mul_add]
  linarith

lemma few_colors (h : Reg c t) (u : V) {k m : ℕ} (hC : Fintype.card C = m)
    (hV : Fintype.card V = m * t + 1) (hk : 1200 ≤ k) (h1 : k + 3 ≤ m) (h2 : m + 3 ≤ 2 * k)
    (ht : m ^ 2 * k ^ 2 ≤ t) :
    ∃ w : List C, w.length = k ∧ w.Nodup ∧ ((k : ℝ) ^ 2 - 1) / (t : ℝ) ^ 2 < W c t u w u := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have ht0 : (0 : ℝ) < t := by exact_mod_cast h.pos
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℕ, 8 * s ≤ m ∧ m ≤ 8 * s + 7 := ⟨m / 8, by omega, by omega⟩
  have hs : 150 ≤ s := by omega
  have rs1 : 8 * (s : ℝ) ≤ m := by exact_mod_cast hs1
  have rs2 : (m : ℝ) ≤ 8 * s + 7 := by exact_mod_cast hs2
  have rs : (150 : ℝ) ≤ s := by exact_mod_cast hs
  have rk : (1200 : ℝ) ≤ k := by exact_mod_cast hk
  have rm : (k : ℝ) + 3 ≤ m := by exact_mod_cast h1
  obtain ⟨R₁, w₁, A₁, A₂, hA, eA⟩ := pool_two h u (Finset.univ : Finset C) (p := s) (by omega)
    (D := m - s) (by linarith) (by rw [Finset.card_univ, hC]; linarith)
  have cA := hA.card
  rw [Finset.card_univ, hC] at cA
  have rA : (R₁.card : ℝ) + s + 1 = m := by exact_mod_cast cA
  obtain ⟨R₂, w₂, B₁, B₂, hB, eB⟩ := pool_one h u R₁ (q := 3 * s) (by omega)
    (D := m - 1 - 4 * s) (by linarith) (by push_cast; linarith)
  have cB := hB.card
  obtain ⟨Z, hZ, cZ⟩ := Finset.exists_subset_card_eq (s := R₂) (n := k + 1 - 4 * s) (by omega)
  set z := Z.toList with hz
  have hzm : ∀ a, a ∈ z ↔ a ∈ Z := fun a => Finset.mem_toList
  have hup : ∑ y, F c t u (A₂.map (fun w => z ++ w)) y * F c t u B₁ y ≤
      (A₂.map (fun w => z ++ w)).length * (B₁.length * (((k : ℝ) ^ 2 - 1) / (t : ℝ) ^ 2)) := by
    refine F_pair _ _ fun v hv w hw => ?_
    obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hv
    rw [W_pair h]
    obtain ⟨lv, nv, mv⟩ := hA.two v' hv'
    obtain ⟨lw, nw, mw⟩ := hB.one w hw
    refine hcon _ ?_ ?_
    · simp only [List.length_append, List.length_reverse, hz, Finset.length_toList, cZ, lw]
      omega
    · refine List.Nodup.append (List.nodup_reverse.2 nw)
        (List.Nodup.append (Finset.nodup_toList _) nv ?_) ?_
      · intro a ha ha'
        exact (mv a ha').2 (hB.sub (hZ ((hzm a).1 ha)))
      · intro a ha ha'
        have hw' := mw a (List.mem_reverse.1 ha)
        rcases List.mem_append.1 ha' with ha' | ha'
        · exact hw'.2 (hZ ((hzm a).1 ha'))
        · exact (mv a ha').2 hw'.1
  rw [List.length_map, hA.len_two, hB.len_one, Nat.cast_choose_two] at hup
  have hbig : (1200 : ℝ) ^ 2 * 1200 ^ 2 ≤ t := by
    have : 1200 ^ 2 * 1200 ^ 2 ≤ t :=
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left hk 2)).trans ht
    exact_mod_cast this
  have hlow := overlap (t := t) (f := F c t u (A₂.map (fun w => z ++ w)))
    (g := F c t u B₁)
    (A := s * (s - 1) / 2) (B := (3 * s : ℕ)) (ν := m + 1 / t)
    (a := 2 / (s * (s - 1)) + 1 / (m - s)) (b := 1 / (3 * s : ℕ) + 1 / (m - 1 - 4 * s))
    (by nlinarith) (by push_cast; linarith) ht0
    (by rw [F_sum h, List.length_map, hA.len_two, Nat.cast_choose_two])
    (by rw [F_sum h, hB.len_one])
    ((F_map_sq h z A₂).trans eA) eB
    (by rw [hV]; push_cast; field_simp) (by positivity)
    (by
      push_cast
      refine numeric rs rs1 rs2 ?_
      have : (1 : ℝ) / t ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith)
  have hAB : (0 : ℝ) < s * (s - 1) / 2 * (3 * s : ℕ) := by
    push_cast
    have : (0 : ℝ) < s * (s - 1) / 2 := by nlinarith
    positivity
  have h3 : 1 / 40 / (((m : ℝ) + 1 / t) * t) ≤ ((k : ℝ) ^ 2 - 1) / (t : ℝ) ^ 2 := by
    refine le_of_mul_le_mul_right (hlow.trans (hup.trans (le_of_eq ?_))) hAB
    ring
  have h4 : ((m : ℝ) + 1 / t) * t = m * t + 1 := by field_simp
  rw [h4, div_div, div_le_div_iff₀ (by positivity) (by positivity)] at h3
  have ht' : (m : ℝ) ^ 2 * k ^ 2 ≤ t := by exact_mod_cast ht
  have h5 : (m : ℝ) ^ 2 * k ^ 2 * t ≤ t * t := mul_le_mul_of_nonneg_right ht' ht0.le
  have h6 : 40 * ((m : ℝ) * t + 1) ≤ m ^ 2 * t := by
    have q1 : (1 : ℝ) * 1 ≤ m * t := mul_le_mul (by linarith) (by linarith) zero_le_one (by linarith)
    have q2 : (80 : ℝ) * (m * t) ≤ m * (m * t) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    calc 40 * ((m : ℝ) * t + 1) ≤ 80 * (m * t) := by linarith
      _ ≤ m * (m * t) := q2
      _ = m ^ 2 * t := by ring
  have h7 : ((k : ℝ) ^ 2 - 1) * (40 * (m * t + 1)) < k ^ 2 * (m ^ 2 * t) := by
    have : (0 : ℝ) < 40 * (m * t + 1) := by positivity
    nlinarith [sq_nonneg (k : ℝ)]
  nlinarith

omit [Fintype C] in
lemma sum_mid (h : Reg c t) (S : Finset C) (v z : List C) (y : V) :
    ∑ a ∈ S, W c t u (v ++ a :: z) y ≤ 1 / t := by
  induction v generalizing y with
  | nil =>
    refine (T_colors h S (W_nonneg z) y).trans ?_
    rw [W_sum h]
  | cons b v ih =>
    have : ∑ a ∈ S, W c t u ((b :: v) ++ a :: z) y =
        T c t b (fun x => ∑ a ∈ S, W c t u (v ++ a :: z) x) y := by
      simp only [List.cons_append, W, T]
      rw [← Finset.sum_div, Finset.sum_comm]
    rw [this]
    exact T_le h ih y

omit [Fintype C] in
lemma triple (S : Finset C) {H : C → C → C → ℝ} {κ : ℝ} (h0 : ∀ a b d, 0 ≤ H a b d)
    (hκ : 0 ≤ κ) (hd : ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, a ≠ b → a ≠ d → b ≠ d → H a b d ≤ κ) :
    ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, H a b d ≤
      ∑ b ∈ S, ∑ a ∈ S, H a b b + ∑ a ∈ S, ∑ d ∈ S, H a a d + ∑ a ∈ S, ∑ b ∈ S, H a b a +
        (S.card : ℝ) ^ 3 * κ := by
  have : ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, H a b d ≤ ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S,
      ((if b = d then H a b b else 0) + (if a = b then H a a d else 0) +
        (if a = d then H a b a else 0) + κ) := by
    refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => Finset.sum_le_sum
      fun d hd' => ?_
    have q1 : 0 ≤ (if b = d then H a b b else 0) := by split_ifs <;> simp [h0]
    have q2 : 0 ≤ (if a = b then H a a d else 0) := by split_ifs <;> simp [h0]
    have q3 : 0 ≤ (if a = d then H a b a else 0) := by split_ifs <;> simp [h0]
    by_cases e1 : b = d
    · subst e1
      simp only [ite_true] at q1 ⊢
      linarith
    · by_cases e2 : a = b
      · subst e2
        simp only [ite_true] at q2 ⊢
        linarith
      · by_cases e3 : a = d
        · subst e3
          simp only [ite_true] at q3 ⊢
          linarith
        · linarith [hd a ha b hb d hd' e2 e3 e1]
  refine this.trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have s1 : ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, (if b = d then H a b b else 0) =
      ∑ b ∈ S, ∑ a ∈ S, H a b b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left hb]
  have s2 : ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, (if a = b then H a a d else 0) =
      ∑ a ∈ S, ∑ d ∈ S, H a a d := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left ha]
  have s3 : ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, (if a = d then H a b a else 0) =
      ∑ a ∈ S, ∑ b ∈ S, H a b a := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left ha]
  rw [s1, s2, s3]
  ring

lemma many_colors (h : Reg c t) (u : V) {k m : ℕ} (hC : Fintype.card C = m)
    (hV : Fintype.card V = m * t + 1) (hk : 4 ≤ k) (h2 : 2 * k ≤ m + 2)
    (ht : m ^ 2 * k ^ 2 ≤ t) :
    ∃ w : List C, w.length = k ∧ w.Nodup ∧ ((k : ℝ) ^ 2 - 1) / (t : ℝ) ^ 2 < W c t u w u := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have ht0 : (0 : ℝ) < t := by exact_mod_cast h.pos
  have rk : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have rm : 2 * (k : ℝ) ≤ m + 2 := by exact_mod_cast h2
  obtain ⟨Z, -, cZ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset C)) (n := k - 3)
    (by rw [Finset.card_univ, hC]; omega)
  set z := Z.toList with hz
  have hzm : ∀ a, a ∈ z ↔ a ∈ Z := fun a => Finset.mem_toList
  set S := Zᶜ with hS
  have cS : S.card + k = m + 3 := by
    have := Finset.card_add_card_compl Z
    rw [hC, cZ, ← hS] at this
    omega
  have rS : (S.card : ℝ) = m + 3 - k := by
    have : (S.card : ℝ) + k = m + 3 := by exact_mod_cast cS
    linarith
  set r : ℝ := (S.card : ℝ) with hr
  set κ : ℝ := ((k : ℝ) ^ 2 - 1) / (t : ℝ) ^ 2 with hκ
  have hκ0 : 0 ≤ κ := div_nonneg (by nlinarith) (by positivity)
  have htri := triple S (H := fun a b d => W c t u (d :: b :: a :: z) u) (κ := κ)
    (fun a b d => W_nonneg _ _) hκ0 (by
      intro a ha b hb d hd hab had hbd
      have na : ∀ x ∈ S, x ∉ z := fun x hx hx' => Finset.mem_compl.1 hx ((hzm x).1 hx')
      refine hcon _ ?_ ?_
      · simp only [List.length_cons, hz, Finset.length_toList, cZ]
        omega
      · simp only [List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨hbd.symm, had.symm, na d hd⟩, ⟨hab.symm, na b hb⟩, na a ha,
          Finset.nodup_toList _⟩)
  have hsum : ∀ G : C → C → ℝ, (∀ b, ∑ a ∈ S, G b a ≤ 1 / t) →
      ∑ b ∈ S, ∑ a ∈ S, G b a ≤ r / t := by
    intro G hG
    calc _ ≤ ∑ _b ∈ S, (1 / t : ℝ) := Finset.sum_le_sum fun b _ => hG b
      _ = r / t := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have x1 := hsum (fun b a => W c t u (b :: b :: a :: z) u) fun b => sum_mid h S [b, b] z u
  have x2 := hsum (fun a d => W c t u (d :: a :: a :: z) u) fun a =>
    sum_mid h S [] (a :: a :: z) u
  have x3 := hsum (fun a b => W c t u (a :: b :: a :: z) u) fun a => sum_mid h S [a] (a :: z) u
  have hlow : ∀ a, (2 * r - m - 1 / t) / t ≤ ∑ b ∈ S, ∑ d ∈ S, W c t u (d :: b :: a :: z) u := by
    intro a
    set Q : V → ℝ := fun y => ∑ b ∈ S, W c t u (b :: a :: z) y with hQ
    have Q1 : ∀ y, Q y ≤ 1 / t := fun y => sum_mid h S [] (a :: z) y
    have Q2 : ∑ y, Q y = r := by
      rw [hQ, Finset.sum_comm]
      simp [W_sum h, hr]
    set N := S.biUnion fun d => nb c d u with hN
    have cN : (N.card : ℝ) = r * t := by
      rw [hN, Finset.card_biUnion]
      · simp [h.card, hr]
      · intro x _ y _ hxy
        refine Finset.disjoint_left.2 fun v hv hv' => hxy ?_
        rw [← (mem_nb.1 hv).2, ← (mem_nb.1 hv').2]
    have e1 : ∑ b ∈ S, ∑ d ∈ S, W c t u (d :: b :: a :: z) u = (∑ y ∈ N, Q y) / t := by
      rw [Finset.sum_comm, hN, Finset.sum_biUnion, Finset.sum_div]
      · refine Finset.sum_congr rfl fun d _ => ?_
        rw [hQ, Finset.sum_comm, Finset.sum_div]
        rfl
      · intro x _ y _ hxy
        refine Finset.disjoint_left.2 fun v hv hv' => hxy ?_
        rw [← (mem_nb.1 hv).2, ← (mem_nb.1 hv').2]
    have e2 : ∑ y ∈ Nᶜ, Q y ≤ m - r + 1 / t := by
      calc _ ≤ ∑ _y ∈ Nᶜ, (1 / t : ℝ) := Finset.sum_le_sum fun y _ => Q1 y
        _ = (Nᶜ.card : ℝ) / t := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ = _ := by
          have : (N.card : ℝ) + Nᶜ.card = m * t + 1 := by
            exact_mod_cast (Finset.card_add_card_compl N).trans hV
          have : (Nᶜ.card : ℝ) = m * t + 1 - r * t := by linarith
          rw [this]
          field_simp
          ring
    have e3 := Finset.sum_add_sum_compl N Q
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ ht0.le
    linarith
  have hlow' : r * ((2 * r - m - 1 / t) / t) ≤
      ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, W c t u (d :: b :: a :: z) u := by
    calc _ = ∑ _a ∈ S, (2 * r - m - 1 / t) / t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun a _ => hlow a
  have hr0 : 0 < r := by rw [rS]; linarith
  have h3 : r * ((2 * r - m - 1 / t) / t) ≤ 3 * (r / t) + r ^ 3 * κ := by linarith
  have h4 : (2 * r - m - 1 / t) / t ≤ 3 / t + r ^ 2 * κ := by
    refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) hr0
    ring
  have h5 : (2 * r - m - 1 / t) * t ≤ 3 * t + r ^ 2 * (k ^ 2 - 1) := by
    have := mul_le_mul_of_nonneg_right h4 (sq_nonneg (t : ℝ))
    rw [hκ] at this
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> field_simp
  have h6 : (2 * r - m - 1 / t) * t = (2 * r - m) * t - 1 := by field_simp
  rw [h6] at h5
  have ht' : (m : ℝ) ^ 2 * k ^ 2 ≤ t := by exact_mod_cast ht
  have h7 : (4 : ℝ) * t ≤ (2 * r - m) * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
  have h8 : r ≤ m - 1 := by linarith
  have h9 : r ^ 2 ≤ m ^ 2 - 1 := by nlinarith
  have h10 : r ^ 2 * (k ^ 2 - 1) ≤ (m ^ 2 - 1) * (k ^ 2 - 1) :=
    mul_le_mul_of_nonneg_right h9 (by nlinarith)
  nlinarith

lemma rainbow_cycle (h : Reg c t) (u : V) {k m : ℕ} (hC : Fintype.card C = m)
    (hV : Fintype.card V = m * t + 1) (hk : 1200 ≤ k) (h1 : k + 3 ≤ m)
    (ht : m ^ 2 * k ^ 2 ≤ t) :
    ∃ v : ℕ → V, (∀ i j, i < j → j < k → v i ≠ v j) ∧
      ∀ i j, i < j → j < k → c (v i) (v ((i + 1) % k)) ≠ c (v j) (v ((j + 1) % k)) := by
  obtain ⟨w, hl, hn, hW⟩ : ∃ w : List C, w.length = k ∧ w.Nodup ∧
      ((k : ℝ) ^ 2 - 1) / (t : ℝ) ^ 2 < W c t u w u := by
    rcases Nat.lt_or_ge (m + 2) (2 * k) with h2 | h2
    · exact few_colors h u hC hV hk h1 (by omega) ht
    · exact many_colors h u hC hV (by omega) h2 ht
  exact cycle_of_W h (by omega) hl hn hW

end Words

section Extend

lemma reg_of {n m t : ℕ} {c : Sym2 (Fin n) → Fin m} (hb : BalancedColouring c t) (ht : 0 < t) :
    Reg (fun x y => c s(x, y)) t where
  symm x y := by rw [Sym2.eq_swap]
  card a y := by
    rw [← hb y a]
    refine congrArg Finset.card (Finset.ext fun x => ?_)
    simp only [nb, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Sym2.eq_swap]
  pos := ht

variable {W : Type u} {H : SimpleGraph W}

lemma unique_nbr {v : W} {p : H.Walk v v}
    (hu : ∀ (w : W) (q : H.Walk w w), q.IsCycle → ∀ e ∈ q.edges, e ∈ p.edges) {U : Set W}
    (hp : ∀ x ∈ p.support, x ∈ U)
    (hU : ∀ a b : U, H.Reachable a b → (H.induce U).Reachable a b) {w a b : W} (hw : w ∉ U)
    (ha : a ∈ U) (hb : b ∈ U) (h1 : H.Adj w a) (h2 : H.Adj w b) : a = b := by
  by_contra hab
  obtain ⟨P, hP⟩ := (hU ⟨a, ha⟩ ⟨b, hb⟩ (h1.symm.reachable.trans h2.reachable)).exists_isPath
  set Q : H.Walk a b := P.map (SimpleGraph.Embedding.induce U).toHom with hQ
  have hQp : Q.IsPath := hP.map Subtype.val_injective
  have hQs : ∀ x ∈ Q.support, x ∈ U := by
    intro x hx
    have hs : Q.support = P.support.map (SimpleGraph.Embedding.induce U).toHom :=
      SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce U).toHom P
    rw [hs] at hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact y.2
  have hQc : (Q.concat h2.symm).IsPath := hQp.concat (fun h => hw (hQs w h)) h2.symm
  have hcyc : (SimpleGraph.Walk.cons h1 (Q.concat h2.symm)).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨hQc, fun he => ?_⟩
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at he
    rcases he with he | he
    · exact hw (hQs w (Q.fst_mem_support_of_mem_edges he))
    · rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨-, h⟩
      · exact h2.ne h
      · exact hab h
  have := hu w _ hcyc s(w, a) (by simp)
  exact hw (hp w (p.fst_mem_support_of_mem_edges this))

lemma grow_reach {U : Set W} (hU : ∀ a b : U, H.Reachable a b → (H.induce U).Reachable a b)
    {w : W} (hw : (∃ a ∈ U, H.Adj w a) ∨ ∀ x ∉ U, ∀ a ∈ U, ¬ H.Adj x a) (hwU : w ∉ U) :
    ∀ a b : (insert w U : Set W), H.Reachable a b →
      (H.induce (insert w U : Set W)).Reachable a b := by
  have hsub : U ⊆ insert w U := Set.subset_insert w U
  have lift : ∀ (a b : W) (ha : a ∈ U) (hb : b ∈ U), H.Reachable a b →
      (H.induce (insert w U : Set W)).Reachable ⟨a, hsub ha⟩ ⟨b, hsub hb⟩ := fun a b ha hb h =>
    (hU ⟨a, ha⟩ ⟨b, hb⟩ h).map (SimpleGraph.induceHomOfLE H hsub).toHom
  have main : ∀ (b : W) (hb : b ∈ U), H.Reachable w b →
      (H.induce (insert w U : Set W)).Reachable ⟨w, Set.mem_insert w U⟩ ⟨b, hsub hb⟩ := by
    intro b hb h
    rcases hw with ⟨a, ha, haw⟩ | hno
    · have h1 : (H.induce (insert w U : Set W)).Adj ⟨w, Set.mem_insert w U⟩ ⟨a, hsub ha⟩ := haw
      exact h1.reachable.trans (lift a b ha hb (haw.symm.reachable.trans h))
    · obtain ⟨P⟩ := h.symm
      obtain ⟨d, -, hd1, hd2⟩ := P.exists_boundary_dart U hb hwU
      exact absurd d.adj.symm (hno _ hd2 _ hd1)
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  rcases Set.mem_insert_iff.1 ha with rfl | ha'
  · rcases Set.mem_insert_iff.1 hb with rfl | hb'
    · exact SimpleGraph.Reachable.refl _
    · exact main b hb' h
  · rcases Set.mem_insert_iff.1 hb with rfl | hb'
    · exact (main a ha' h.symm).symm
    · exact lift a b ha' hb' h

lemma extend [Finite W] {n m t : ℕ} {c : Sym2 (Fin n) → Fin m} (hb : BalancedColouring c t)
    (hm : H.edgeSet.ncard = m) (hm0 : 0 < m) (ht : Nat.card W ≤ t) {v : W} {p : H.Walk v v}
    (hu : ∀ (w : W) (q : H.Walk w w), q.IsCycle → ∀ e ∈ q.edges, e ∈ p.edges) :
    ∀ (j : ℕ) (U : Set W), Uᶜ.ncard = j → (∀ x ∈ p.support, x ∈ U) →
      (∀ a b : U, H.Reachable a b → (H.induce U).Reachable a b) →
      ∀ f : W → Fin n, Set.InjOn f U →
        (∀ a ∈ U, ∀ b ∈ U, ∀ a' ∈ U, ∀ b' ∈ U, H.Adj a b → H.Adj a' b' →
          c s(f a, f b) = c s(f a', f b') → s(a, b) = s(a', b')) → RainbowCopy H c := by
  classical
  intro j
  induction j with
  | zero =>
    intro U hUc _ _ f hf hc
    have hU : U = Set.univ := by
      rw [← Set.compl_empty_iff, ← Set.ncard_eq_zero (Set.toFinite _)]
      exact hUc
    subst hU
    refine ⟨⟨f, Set.injOn_univ.1 hf⟩, ?_⟩
    intro e he e' he' h
    induction e with | h a b =>
    induction e' with | h a' b' =>
    exact hc a trivial b trivial a' trivial b' trivial he he' h
  | succ j ih =>
    intro U hUc hp hU f hf hc
    have hne : (Uᶜ).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]
      omega
    obtain ⟨w, hwU, hw⟩ : ∃ w, w ∉ U ∧
        ((∃ a ∈ U, H.Adj w a) ∨ ∀ x ∉ U, ∀ a ∈ U, ¬ H.Adj x a) := by
      by_cases h : ∃ x, x ∉ U ∧ ∃ a ∈ U, H.Adj x a
      · obtain ⟨x, hx, h⟩ := h
        exact ⟨x, hx, Or.inl h⟩
      · obtain ⟨x, hx⟩ := hne
        refine ⟨x, hx, Or.inr fun y hy a ha hya => h ⟨y, hy, a, ha, hya⟩⟩
    have hvU : v ∈ U := hp v p.start_mem_support
    have pick : ∀ (y : Fin n) (α : Fin m), ∃ x, x ∉ f '' U ∧ c s(y, x) = α := by
      intro y α
      have h1 : (f '' U).ncard < t := by
        refine lt_of_le_of_lt (Set.ncard_image_le (Set.toFinite _)) (lt_of_lt_of_le ?_ ht)
        rw [← Set.ncard_univ]
        exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.2 fun h => hwU (h ▸ trivial))
          (Set.toFinite _)
      by_contra hno
      push Not at hno
      have h2 := hb y α
      have h3 : (Finset.univ.filter fun x => x ≠ y ∧ c s(y, x) = α) ⊆ (f '' U).toFinset := by
        intro x hx
        rw [Set.mem_toFinset]
        by_contra hx'
        exact hno x hx' (Finset.mem_filter.1 hx).2.2
      have h4 := Finset.card_le_card h3
      rw [h2, ← Set.ncard_eq_toFinset_card'] at h4
      omega
    obtain ⟨x, hx, hxc⟩ : ∃ x, x ∉ f '' U ∧ ∀ a ∈ U, H.Adj w a →
        ∀ a' ∈ U, ∀ b' ∈ U, H.Adj a' b' → c s(f a, x) ≠ c s(f a', f b') := by
      rcases hw with ⟨a, ha, haw⟩ | hno
      · obtain ⟨α, hα⟩ : ∃ α : Fin m, ∀ a' ∈ U, ∀ b' ∈ U, H.Adj a' b' →
            c s(f a', f b') ≠ α := by
          by_contra hall
          push Not at hall
          choose g1 g2 g3 g4 g5 g6 using hall
          have hinj : Function.Injective fun α => s(g1 α, g3 α) := by
            intro α β h
            have := congrArg (fun e : Sym2 W => c (e.map f)) h
            simpa [Sym2.map_mk, g6] using this
          have hsub : Set.range (fun α => s(g1 α, g3 α)) ⊆ H.edgeSet \ {s(w, a)} := by
            rintro _ ⟨α, rfl⟩
            refine ⟨g5 α, fun h => ?_⟩
            rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 h) with ⟨h, -⟩ | ⟨-, h⟩
            · exact hwU (h ▸ g2 α)
            · exact hwU (h ▸ g4 α)
          have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
          have h2 := Set.ncard_sdiff_singleton_lt_of_mem (s := H.edgeSet) (a := s(w, a)) haw
            (Set.toFinite _)
          omega
        obtain ⟨x, hx, hxα⟩ := pick (f a) α
        refine ⟨x, hx, fun a₁ ha₁ hwa₁ a' ha' b' hb' hab => ?_⟩
        rw [unique_nbr hu hp hU hwU ha₁ ha hwa₁ haw, hxα]
        exact (hα a' ha' b' hb' hab).symm
      · obtain ⟨x, hx, -⟩ := pick (f v) ⟨0, hm0⟩
        exact ⟨x, hx, fun a ha hwa => absurd hwa (hno w hwU a ha)⟩
    have hfU : ∀ a ∈ U, Function.update f w x a = f a := by
      intro a ha
      refine Function.update_of_ne ?_ _ _
      rintro rfl
      exact hwU ha
    have hfw : Function.update f w x w = x := Function.update_self _ _ _
    refine ih (insert w U) ?_ (fun y hy => Set.mem_insert_of_mem _ (hp y hy))
      (grow_reach hU hw hwU) (Function.update f w x) ?_ ?_
    · have : (insert w U)ᶜ = Uᶜ \ {w} := by
        ext y
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, not_or, Set.mem_sdiff,
          Set.mem_singleton_iff]
        tauto
      rw [this, Set.ncard_sdiff_singleton_of_mem (show w ∈ Uᶜ from hwU), hUc]
      rfl
    · intro a ha b hb' hab
      rcases Set.mem_insert_iff.1 ha with rfl | ha'
      · rcases Set.mem_insert_iff.1 hb' with rfl | hb'
        · rfl
        · rw [hfw, hfU b hb'] at hab
          exact absurd ⟨b, hb', hab.symm⟩ hx
      · rcases Set.mem_insert_iff.1 hb' with rfl | hb'
        · rw [hfw, hfU a ha'] at hab
          exact absurd ⟨a, ha', hab⟩ hx
        · rw [hfU a ha', hfU b hb'] at hab
          exact hf ha' hb' hab
    · have key : ∀ a ∈ insert w U, ∀ b ∈ insert w U, H.Adj a b →
          (∃ a₁ ∈ U, ∃ b₁ ∈ U, H.Adj a₁ b₁ ∧ s(a, b) = s(a₁, b₁) ∧
            s(Function.update f w x a, Function.update f w x b) = s(f a₁, f b₁)) ∨
          (∃ a₁ ∈ U, H.Adj w a₁ ∧ s(a, b) = s(w, a₁) ∧
            s(Function.update f w x a, Function.update f w x b) = s(f a₁, x)) := by
        intro a ha b hb' hab
        rcases Set.mem_insert_iff.1 ha with rfl | ha'
        · rcases Set.mem_insert_iff.1 hb' with rfl | hb'
          · exact absurd hab (H.loopless.irrefl _)
          · exact Or.inr ⟨b, hb', hab, rfl, by rw [hfw, hfU b hb', Sym2.eq_swap]⟩
        · rcases Set.mem_insert_iff.1 hb' with rfl | hb'
          · exact Or.inr ⟨a, ha', hab.symm, Sym2.eq_swap, by rw [hfw, hfU a ha']⟩
          · exact Or.inl ⟨a, ha', b, hb', hab, rfl, by rw [hfU a ha', hfU b hb']⟩
      intro a ha b hb' a' ha' b' hb'' hab hab' hcol
      rcases key a ha b hb' hab with ⟨a₁, ha₁, b₁, hb₁, h1, e1, e2⟩ | ⟨a₁, ha₁, h1, e1, e2⟩ <;>
        rcases key a' ha' b' hb'' hab' with
          ⟨a₂, ha₂, b₂, hb₂, h2, e3, e4⟩ | ⟨a₂, ha₂, h2, e3, e4⟩ <;>
        rw [e2, e4] at hcol <;> rw [e1, e3]
      · exact hc a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ h1 h2 hcol
      · exact absurd hcol.symm (hxc a₂ ha₂ h2 a₁ ha₁ b₁ hb₁ h1)
      · exact absurd hcol (hxc a₁ ha₁ h1 a₂ ha₂ b₂ hb₂ h2)
      · rw [unique_nbr hu hp hU hwU ha₁ ha₂ h1 h2]

end Extend

theorem long_cycle :
    (∀ k m t : ℕ, 1200 ≤ k → k + 3 ≤ m → m ^ 2 * k ^ 2 ≤ t →
      ∀ c : Sym2 (Fin (m * t + 1)) → Fin m, BalancedColouring c t →
        RainbowCopy (SimpleGraph.cycleGraph k) c) ∧
    (∀ (W : Type u) [Finite W] (H : SimpleGraph W) (v : W) (p : H.Walk v v),
      p.IsCycle → 1200 ≤ p.length → p.length + 3 ≤ H.edgeSet.ncard →
      (∀ (w : W) (q : H.Walk w w), q.IsCycle → ∀ e ∈ q.edges, e ∈ p.edges) →
        RainbowProperty H) := by
  classical
  constructor
  · intro k m t hk hm ht c hb
    have ht0 : 0 < t := lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by omega))
      (Nat.pow_pos (by omega))) ht
    obtain ⟨v, hv, hcol⟩ := rainbow_cycle (reg_of hb ht0) 0 (Fintype.card_fin m)
      (Fintype.card_fin _) hk hm ht
    have hinj : ∀ i j, i < k → j < k → v i = v j → i = j := by
      intro i j hi hj h
      rcases lt_trichotomy i j with h1 | h1 | h1
      · exact absurd h (hv i j h1 hj)
      · exact h1
      · exact absurd h.symm (hv j i h1 hi)
    have hinj' : ∀ i j, i < k → j < k →
        c s(v i, v ((i + 1) % k)) = c s(v j, v ((j + 1) % k)) → i = j := by
      intro i j hi hj h
      rcases lt_trichotomy i j with h1 | h1 | h1
      · exact absurd h (hcol i j h1 hj)
      · exact h1
      · exact absurd h.symm (hcol j i h1 hi)
    refine ⟨⟨fun i => v i, fun i j h => Fin.ext (hinj i j i.2 j.2 h)⟩, ?_⟩
    have key : ∀ e ∈ (SimpleGraph.cycleGraph k).edgeSet, ∃ i j : Fin k,
        e = s(i, j) ∧ (j : ℕ) = ((i : ℕ) + 1) % k := by
      have aux : ∀ a b : Fin k, (b - a).val = 1 → (b : ℕ) = ((a : ℕ) + 1) % k := by
        intro a b h
        rw [Fin.val_sub] at h
        have ha := a.2
        have hb := b.2
        rcases Nat.lt_or_ge (k - a + b) k with h1 | h1
        · rw [Nat.mod_eq_of_lt h1] at h
          have : (a : ℕ) + 1 = k := by omega
          rw [this, Nat.mod_self]
          omega
        · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at h
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
      intro e he
      induction e with | h a b =>
      rcases SimpleGraph.cycleGraph_adj'.1 he with h | h
      · exact ⟨b, a, Sym2.eq_swap, aux b a h⟩
      · exact ⟨a, b, rfl, aux a b h⟩
    intro e he e' he' h
    obtain ⟨i, j, rfl, hj⟩ := key e he
    obtain ⟨i', j', rfl, hj'⟩ := key e' he'
    change c s(v i, v j) = c s(v i', v j') at h
    rw [hj, hj'] at h
    have hi : i = i' := Fin.ext (hinj' i i' i.2 i'.2 h)
    subst hi
    have : j = j' := Fin.ext (hj.trans hj'.symm)
    rw [this]
  · intro W _ H v p hp hk hm hu
    set k := p.length with hkd
    set m := H.edgeSet.ncard with hmd
    refine ⟨m * (m ^ 2 * k ^ 2 + Nat.card W) + 1, fun n hn hmod c hb => ?_⟩
    have hm0 : 0 < m := by omega
    obtain ⟨t, rfl⟩ : ∃ t, n = m * t + 1 := by
      obtain ⟨t, ht⟩ : ∃ t, n - 1 = m * t := (Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).1 hmod.symm
      exact ⟨t, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left t hm0] at hb
    have ht : m ^ 2 * k ^ 2 + Nat.card W ≤ t := Nat.le_of_mul_le_mul_left (by omega) hm0
    have ht0 : 0 < t := by
      have : 0 < m ^ 2 * k ^ 2 := Nat.mul_pos (Nat.pow_pos hm0) (Nat.pow_pos (by omega))
      omega
    obtain ⟨x, hx, hcol⟩ := rainbow_cycle (reg_of hb ht0) 0 (Fintype.card_fin m)
      (Fintype.card_fin _) hk hm (by omega)
    have hinj' : ∀ i j, i < k → j < k →
        c s(x i, x ((i + 1) % k)) = c s(x j, x ((j + 1) % k)) → i = j := by
      intro i j hi hj h
      rcases lt_trichotomy i j with h1 | h1 | h1
      · exact absurd h (hcol i j h1 hj)
      · exact h1
      · exact absurd h.symm (hcol j i h1 hi)
    have hidx : ∀ a ∈ p.support, ∃ i, i < k ∧ p.getVert i = a := by
      intro a ha
      obtain ⟨i, hi, hik⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 ha
      rcases Nat.lt_or_ge i k with h | h
      · exact ⟨i, h, hi⟩
      · have : i = p.length := by omega
        refine ⟨0, by omega, ?_⟩
        rw [← hi, this, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    have hgi : ∀ i j, i < k → j < k → p.getVert i = p.getVert j → i = j := by
      intro i j hi hj h
      exact hp.getVert_injOn' (show i ≤ p.length - 1 by omega) (show j ≤ p.length - 1 by omega) h
    let f : W → Fin (m * t + 1) := fun a =>
      if h : ∃ i, i < k ∧ p.getVert i = a then x h.choose else 0
    have hf : ∀ i, i < k → f (p.getVert i) = x i := by
      intro i hi
      have h : ∃ j, j < k ∧ p.getVert j = p.getVert i := ⟨i, hi, rfl⟩
      simp only [f, dite_eq_left h]
      rw [hgi _ _ h.choose_spec.1 hi h.choose_spec.2]
    have hedge : ∀ a ∈ p.support, ∀ b ∈ p.support, H.Adj a b →
        ∃ i, i < k ∧ s(a, b) = s(p.getVert i, p.getVert (i + 1)) ∧
          s(f a, f b) = s(x i, x ((i + 1) % k)) := by
      intro a ha b hb' hab
      have h1 : s(a, b) ∈ p.edges := by
        by_contra hno
        have hbr : H.IsBridge s(a, b) :=
          (SimpleGraph.isBridge_iff_forall_cycle_notMem hab).2 fun w q hq he =>
            hno (hu w q hq _ he)
        have := SimpleGraph.isBridge_iff_forall_walk_mem_edges.1 hbr
          ((p.takeUntil a ha).reverse.append (p.takeUntil b hb'))
        rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_reverse,
          List.mem_reverse] at this
        rcases this with h | h
        · exact hno (p.edges_takeUntil_subset_edges ha h)
        · exact hno (p.edges_takeUntil_subset_edges hb' h)
      obtain ⟨i, hi, he⟩ := p.mk_mem_edges_iff_exists.1 h1
      have hi1 : f (p.getVert (i + 1)) = x ((i + 1) % k) := by
        rcases Nat.lt_or_ge (i + 1) k with h | h
        · rw [Nat.mod_eq_of_lt h, hf _ h]
        · have h' : i + 1 = p.length := by omega
          rw [h', SimpleGraph.Walk.getVert_length, ← hkd, Nat.mod_self]
          have := hf 0 (by omega)
          rwa [SimpleGraph.Walk.getVert_zero] at this
      refine ⟨i, hi, he.symm, ?_⟩
      have := congrArg (Sym2.map f) he
      simp only [Sym2.map_mk] at this
      rw [← this, hf i hi, hi1]
    refine extend (H := H) hb hmd.symm hm0 (by omega) hu _ {a | a ∈ p.support} rfl
      (fun _ h => h) (fun a b _ => p.connected_induce_support.preconnected a b) f ?_ ?_
    · intro a ha b hb' h
      obtain ⟨i, hi, rfl⟩ := hidx a ha
      obtain ⟨j, hj, rfl⟩ := hidx b hb'
      rw [hf i hi, hf j hj] at h
      rcases lt_trichotomy i j with h1 | h1 | h1
      · exact absurd h (hx i j h1 hj)
      · rw [h1]
      · exact absurd h.symm (hx j i h1 hi)
    · intro a ha b hb' a' ha' b' hb'' hab hab' h
      obtain ⟨i, hi, e1, e2⟩ := hedge a ha b hb' hab
      obtain ⟨j, hj, e3, e4⟩ := hedge a' ha' b' hb'' hab'
      rw [e2, e4] at h
      rw [e1, e3, hinj' i j hi hj h]

end Erdos811.LongCycle
