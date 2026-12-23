import Mathlib

namespace Erdos1178.FixedSizeDensity

open Finset

def IsUniformFamily {n : ℕ} (H : Finset (Finset (Fin n))) (r : ℕ) : Prop :=
  ∀ e ∈ H, e.card = r

def HasSparseConfiguration {n : ℕ} (H : Finset (Finset (Fin n))) (r k : ℕ) : Prop :=
  ∃ F ⊆ H, F.card = k ∧ (F.biUnion id).card ≤ (r - 2) * k + 3

def edgesAt {n : ℕ} (H : Finset (Finset (Fin n))) (x : Fin n) : Finset (Finset (Fin n)) :=
  H.filter fun e => x ∈ e

noncomputable def pdeg {n : ℕ} (H : Finset (Finset (Fin n))) (x y : Fin n) : ℝ :=
  if x = y then 0 else ((H.filter fun e => x ∈ e ∧ y ∈ e).card : ℝ)

noncomputable def cross {n : ℕ} (H : Finset (Finset (Fin n))) (c : Fin n)
    (f g : Finset (Fin n)) : ℝ :=
  ∑ a ∈ f.erase c, ∑ b ∈ g.erase c, pdeg H a b

noncomputable def clash {n : ℕ} (H : Finset (Finset (Fin n))) (c : Fin n)
    (f g : Finset (Fin n)) : ℝ :=
  if ∃ h ∈ H, 2 ≤ (h ∩ f).card ∧ ∃ w ∈ h ∩ g, w ≠ c then 1 else 0

def spec_sum {n : ℕ} (u : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (x y : Fin n) : ℝ :=
  ∑ i, a i * u i x * u i y

theorem spec_sum_comm {n : ℕ} (u : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (x y : Fin n) :
    spec_sum u a x y = spec_sum u a y x :=
  sum_congr rfl fun _ _ => by ring

theorem spec_exists_sum {n : ℕ} (B : Fin n → Fin n → ℝ) (hB : ∀ x y, B x y = B y x) :
    ∃ (u : Fin n → Fin n → ℝ) (μ : Fin n → ℝ),
      (∀ i j, ∑ x, u i x * u j x = if i = j then 1 else 0) ∧
      (∀ x y, ∑ i, u i x * u i y = if x = y then 1 else 0) ∧
      ∀ x y, B x y = spec_sum u μ x y := by
  have hA : (Matrix.of B).IsHermitian := by
    ext x y
    simp [Matrix.conjTranspose_apply, hB x y]
  have h1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have h2 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have h3 := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h3
  refine ⟨fun i x => (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) x i, hA.eigenvalues,
    fun i j => ?_, fun x y => ?_, fun x y => ?_⟩
  · have := congrFun (congrFun h1 i) j
    simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] using this
  · have := congrFun (congrFun h2 x) y
    simpa only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, star_trivial,
      Matrix.one_apply] using this
  · have := congrFun (congrFun h3 x) y
    rw [Matrix.of_apply, Matrix.mul_apply] at this
    rw [this]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
    simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
    ring

section

variable {n : ℕ} {u : Fin n → Fin n → ℝ}
  (ho : ∀ i j, ∑ x, u i x * u j x = if i = j then 1 else 0)
  (hc : ∀ x y, ∑ i, u i x * u i y = if x = y then 1 else 0)

include ho in
theorem spec_sum_mul (a b : Fin n → ℝ) (x z : Fin n) :
    ∑ y, spec_sum u a x y * spec_sum u b y z = spec_sum u (fun i => a i * b i) x z := by
  simp only [spec_sum, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have : ∀ j, ∑ y, a i * u i x * u i y * (b j * u j y * u j z) =
      a i * u i x * b j * u j z * ∑ y, u i y * u j y := fun j => by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [this, ho, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  ring

include ho in
theorem spec_sum_trace (a : Fin n → ℝ) : ∑ x, spec_sum u a x x = ∑ i, a i := by
  simp only [spec_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have : ∑ x, u i x * u i x = 1 := by simp [ho]
  simp only [mul_assoc, ← mul_sum, this, mul_one]

include ho in
theorem spec_sum_sq (a : Fin n → ℝ) :
    ∑ x, ∑ y, spec_sum u a x y ^ 2 = ∑ i, a i ^ 2 := by
  simp only [sq]
  rw [← spec_sum_trace ho fun i => a i * a i]
  refine sum_congr rfl fun x _ => ?_
  rw [← spec_sum_mul ho]
  exact sum_congr rfl fun y _ => by rw [spec_sum_comm u a y x]

include ho in
theorem spec_sum_trace_three (a b c : Fin n → ℝ) :
    ∑ x, ∑ y, ∑ z, spec_sum u a x y * spec_sum u b y z * spec_sum u c z x =
      ∑ i, a i * b i * c i := by
  rw [← spec_sum_trace ho fun i => a i * b i * c i]
  refine sum_congr rfl fun x _ => ?_
  rw [← spec_sum_mul ho (fun i => a i * b i) c, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← spec_sum_mul ho, sum_mul]

include hc in
theorem spec_parseval (f : Fin n → ℝ) : ∑ i, (∑ x, u i x * f x) ^ 2 = ∑ x, f x ^ 2 := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  have : ∀ y, ∑ i, u i x * f x * (u i y * f y) = f x * f y * ∑ i, u i x * u i y := fun y => by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp [this, hc]

include hc in
theorem spec_abs_sum_le (a : Fin n → ℝ) (c : ℝ) (hc0 : 0 ≤ c) (ha : ∀ i, |a i| ≤ c)
    (f h : Fin n → ℝ) : |∑ x, ∑ y, f x * spec_sum u a x y * h y| ≤
      c * (√(∑ x, f x ^ 2) * √(∑ y, h y ^ 2)) := by
  have key : ∑ x, ∑ y, f x * spec_sum u a x y * h y =
      ∑ i, a i * ((∑ x, u i x * f x) * ∑ y, u i y * h y) := by
    simp only [spec_sum, mul_sum, sum_mul]
    rw [sum_comm]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring
  rw [key, ← spec_parseval hc f, ← spec_parseval hc h]
  calc _ ≤ ∑ i, |a i * ((∑ x, u i x * f x) * ∑ y, u i y * h y)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, c * (|∑ x, u i x * f x| * |∑ y, u i y * h y|) := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (ha i) (by positivity)
    _ ≤ _ := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hc0
        have := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => |∑ x, u i x * f x|)
          (fun i => |∑ y, u i y * h y|)
        simpa only [sq_abs] using this

end

theorem spec_round_partition {α ι : Type} [Fintype ι] (L T : ℕ)
    (hι : Fintype.card ι ≤ T) (q : α → ι → ℝ) (hq : ∀ x i, |q x i| ≤ L) :
    ∃ g : α → Fin ((2 * L + 1) ^ T), ∀ x x', g x = g x' → ∀ i, |q x i - q x' i| ≤ 1 := by
  classical
  have hb : ∀ x i, -(L : ℤ) ≤ ⌊q x i⌋ ∧ ⌊q x i⌋ ≤ L := fun x i => by
    have := abs_le.1 (hq x i)
    refine ⟨Int.le_floor.2 (by push_cast; exact this.1), ?_⟩
    have h := (Int.floor_le (q x i)).trans this.2
    exact_mod_cast h
  let f : α → ι → Fin (2 * L + 1) := fun x i =>
    ⟨(⌊q x i⌋ + L).toNat, by have := hb x i; omega⟩
  have hcard : Fintype.card (ι → Fin (2 * L + 1)) ≤ Fintype.card (Fin ((2 * L + 1) ^ T)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by omega) hι
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun x => e (f x), fun x x' h i => ?_⟩
  have h1 := congrArg Fin.val (congrFun (e.injective h) i)
  simp only [f] at h1
  have h2 : ⌊q x i⌋ = ⌊q x' i⌋ := by
    have := hb x i
    have := hb x' i
    omega
  exact (Int.abs_sub_lt_one_of_floor_eq_floor h2).le

theorem spec_small_gap (F : ℕ → ℝ) (J : ℕ) (c A : ℝ) (hJ : 0 < J) (h0 : F 0 ≤ A)
    (hF : 0 ≤ F J) (hA : A ≤ J * c) : ∃ j < J, F j - F (j + 1) ≤ c := by
  by_contra! h
  have h1 : ∑ _j ∈ range J, c < ∑ j ∈ range J, (F j - F (j + 1)) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.2 hJ.ne')
      fun j hj => h j (mem_range.1 hj)
  rw [sum_range_sub', sum_const, card_range, nsmul_eq_mul] at h1
  linarith

theorem spec_partition (K η θ : ℝ) (hη : 0 < η) (hη1 : η < 1) (hθ : 0 < θ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ) (u : Fin n → Fin n → ℝ) (w : Fin n → ℝ),
      ((univ.filter fun i => w i ≠ 0).card : ℝ) * θ ^ 2 ≤ K ^ 2 →
      (∀ x i, (w i * u i x) ^ 2 ≤ K ^ 2 * n) →
      ∃ g : Fin n → Fin M, ∀ x x', g x = g x' →
        ∑ i, (w i * (u i x - u i x')) ^ 2 ≤ η * n := by
  set T := ⌊K ^ 2 / θ ^ 2⌋₊
  have hT : (0 : ℝ) < T + 1 := by positivity
  set ρ := η / (T + 1)
  have hρ0 : 0 < ρ := by positivity
  refine ⟨(2 * ⌈|K| / ρ⌉₊ + 1) ^ T, by positivity, fun n u w hw hp => ?_⟩
  have hcard : (univ.filter fun i => w i ≠ 0).card ≤ T :=
    Nat.le_floor ((le_div_iff₀ (by positivity)).2 hw)
  obtain ⟨g, hg⟩ := spec_round_partition (α := Fin n) (ι := {i // w i ≠ 0}) ⌈|K| / ρ⌉₊ T
    (by rwa [Fintype.card_subtype]) (fun x i => w i * u i x / (ρ * √n)) (fun x i => by
      have hn : (0 : ℝ) < √n := Real.sqrt_pos.2 (Nat.cast_pos.2 x.pos)
      have h1 := Real.abs_le_sqrt (hp x i)
      rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq_eq_abs] at h1
      refine le_trans ?_ (Nat.le_ceil _)
      rw [abs_div, abs_of_pos (mul_pos hρ0 hn), div_le_div_iff₀ (mul_pos hρ0 hn) hρ0]
      nlinarith)
  refine ⟨g, fun x x' hx => ?_⟩
  have hn : (0 : ℝ) < √n := Real.sqrt_pos.2 (Nat.cast_pos.2 x.pos)
  have h1 : ∀ i, w i ≠ 0 → (w i * (u i x - u i x')) ^ 2 ≤ ρ ^ 2 * n := fun i hi => by
    have h2 := hg x x' hx ⟨i, hi⟩
    simp only at h2
    rw [← sub_div, ← mul_sub, abs_div, abs_of_pos (mul_pos hρ0 hn),
      div_le_one (mul_pos hρ0 hn)] at h2
    calc _ = |w i * (u i x - u i x')| ^ 2 := (sq_abs _).symm
      _ ≤ (ρ * √n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [← sum_filter_of_ne (p := fun i => w i ≠ 0) (fun i _ h hi => h (by rw [hi]; ring))]
  calc _ ≤ ∑ _i ∈ univ.filter (fun i => w i ≠ 0), ρ ^ 2 * n :=
        sum_le_sum fun i hi => h1 i (mem_filter.1 hi).2
    _ ≤ (T * ρ ^ 2) * n := by
        rw [sum_const, nsmul_eq_mul, ← mul_assoc]
        have : ((univ.filter fun i => w i ≠ 0).card : ℝ) ≤ T := by exact_mod_cast hcard
        gcongr
    _ ≤ η * n := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)
        have h3 : ρ * (T + 1) = η := div_mul_cancel₀ _ hT.ne'
        have h4 : ρ ≤ η := by nlinarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
        nlinarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]

theorem spectral_decomposition (K η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ M₀ : ℕ, ∀ (n : ℕ) (B : Fin n → Fin n → ℝ),
      (∀ x y, B x y = B y x) → (∀ x y, 0 ≤ B x y) → (∀ x y, B x y ≤ K) →
      ∃ (W E₁ E₂ : Fin n → Fin n → ℝ) (M : ℕ) (g : Fin n → Fin M),
        0 < M ∧ M ≤ M₀ ∧ (∀ x y, W x y = W y x) ∧
        (∀ x, ∑ y, W x y ^ 2 = ∑ y, B x y * W x y) ∧
        (∑ x, ∑ y, ∑ z, B x y * W y z * W z x ≤
          ∑ x, ∑ y, ∑ z, B x y * B y z * B z x + η * K ^ 2 * (n : ℝ) ^ 3) ∧
        (∀ u v : Fin n → ℝ, |∑ x, ∑ y, u x * (B x y - W x y) * v y| ≤
          η * n * (√(∑ x, u x ^ 2) * √(∑ y, v y ^ 2))) ∧
        (∀ x y, B x y - W x y = E₁ x y + E₂ x y) ∧
        (∑ x, ∑ y, E₁ x y ^ 2 ≤ η * (n : ℝ) ^ 2) ∧
        (∀ u v : Fin n → ℝ, |∑ x, ∑ y, u x * E₂ x y * v y| ≤
          η / M * n * (√(∑ x, u x ^ 2) * √(∑ y, v y ^ 2))) ∧
        (∀ x x', g x = g x' → ∑ y, (W x y - W x' y) ^ 2 ≤ η * n) := by
  choose! M hM0 hM using fun θ (hθ : 0 < θ) => spec_partition K η θ hη hη1 hθ
  let θ : ℕ → ℝ := fun j => Nat.rec η (fun _ t => η * t / M t) j
  have hθs : ∀ j, θ (j + 1) = η * θ j / M (θ j) := fun _ => rfl
  have hθ0 : ∀ j, 0 < θ j := fun j => by
    induction j with
    | zero => exact hη
    | succ j ih =>
      have : (0 : ℝ) < M (θ j) := Nat.cast_pos.2 (hM0 _ ih)
      rw [hθs]
      positivity
  have hθa : ∀ j, θ (j + 1) ≤ θ j := fun j => by
    have h1 : (1 : ℝ) ≤ M (θ j) := by exact_mod_cast hM0 _ (hθ0 j)
    have h2 := hθ0 j
    rw [hθs]
    exact (div_le_self (by positivity) h1).trans (by nlinarith)
  have hθη : ∀ j, θ j ≤ η := fun j => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (hθa j).trans ih
  refine ⟨∑ j ∈ range (⌈K ^ 2 / η⌉₊ + 1), M (θ j), fun n B hs h0 hK => ?_⟩
  obtain ⟨u, μ, ho, hc, hB⟩ := spec_exists_sum B hs
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hK2 : ∀ x, ∑ y, B x y ^ 2 ≤ K ^ 2 * n := fun x => by
    calc _ ≤ ∑ _y : Fin n, K ^ 2 := sum_le_sum fun y _ => pow_le_pow_left₀ (h0 x y) (hK x y) 2
      _ = _ := by simp [mul_comm]
  have hμ : ∑ i, μ i ^ 2 ≤ K ^ 2 * (n : ℝ) ^ 2 := by
    rw [← spec_sum_sq ho]
    simp only [← hB]
    calc _ ≤ ∑ _x : Fin n, K ^ 2 * n := sum_le_sum fun x _ => hK2 x
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hθn : ∀ j, θ (j + 1) * n ≤ θ j * n := fun j => mul_le_mul_of_nonneg_right (hθa j) hn
  obtain ⟨j, hj, hgap⟩ := spec_small_gap (fun j => ∑ i, if |μ i| < θ j * n then μ i ^ 2 else 0)
    (⌈K ^ 2 / η⌉₊ + 1) (η * (n : ℝ) ^ 2) (K ^ 2 * (n : ℝ) ^ 2) (by omega)
    ((sum_le_sum fun i _ => by split_ifs <;> nlinarith [sq_nonneg (μ i)]).trans hμ)
    (sum_nonneg fun i _ => by split_ifs <;> positivity) (by
      have h1 := (div_le_iff₀ hη).1 (Nat.le_ceil (K ^ 2 / η))
      push_cast
      nlinarith [sq_nonneg (n : ℝ), mul_nonneg hη.le (sq_nonneg (n : ℝ)),
        mul_le_mul_of_nonneg_right h1 (sq_nonneg (n : ℝ))])
  have hMj : (0 : ℝ) < M (θ j) := Nat.cast_pos.2 (hM0 _ (hθ0 j))
  let w : Fin n → ℝ := fun i => if |μ i| < θ j * n then 0 else μ i
  let e₁ : Fin n → ℝ := fun i => if |μ i| < θ j * n then
    if |μ i| < θ (j + 1) * n then 0 else μ i else 0
  let e₂ : Fin n → ℝ := fun i => if |μ i| < θ (j + 1) * n then μ i else 0
  have hww : ∀ i, w i * w i = μ i * w i := fun i => by simp only [w]; split_ifs <;> ring
  have hw2 : ∀ i, w i ^ 2 ≤ μ i ^ 2 := fun i => by
    simp only [w]; split_ifs <;> nlinarith [sq_nonneg (μ i)]
  have hdiff : ∀ i, |μ i - w i| ≤ θ j * n := fun i => by
    have := mul_nonneg (hθ0 j).le hn
    simp only [w]; split_ifs with h
    · simpa using h.le
    · simpa using this
  have hBW : ∀ x y, B x y - spec_sum u w x y = spec_sum u (fun i => μ i - w i) x y :=
    fun x y => by
      rw [hB, spec_sum, spec_sum, spec_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
  have hrow : ∀ (a b : Fin n → ℝ) x x', ∑ y, spec_sum u a x y * spec_sum u b x' y =
      spec_sum u (fun i => a i * b i) x x' := fun a b x x' => by
    rw [← spec_sum_mul ho]
    exact sum_congr rfl fun y _ => by rw [spec_sum_comm u b x' y]
  have hcard : ((univ.filter fun i => w i ≠ 0).card : ℝ) * θ j ^ 2 ≤ K ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simpa using sq_nonneg K
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    refine le_of_mul_le_mul_right (le_trans ?_ hμ) hn2
    calc _ = ∑ _i ∈ univ.filter (fun i => w i ≠ 0), (θ j * n) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ univ.filter (fun i => w i ≠ 0), μ i ^ 2 := by
          refine sum_le_sum fun i hi => ?_
          have h1 := (mem_filter.1 hi).2
          simp only [w] at h1
          have h2 : θ j * n ≤ |μ i| := by
            by_contra h
            exact h1 (by rw [ite_eq_left (not_le.1 h)])
          rw [← sq_abs (μ i)]
          exact pow_le_pow_left₀ (mul_nonneg (hθ0 j).le hn) h2 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun i _ _ => sq_nonneg _
  obtain ⟨g, hg⟩ := hM (θ j) (hθ0 j) n u w hcard fun x i => by
    calc _ ≤ μ i * μ i * u i x * u i x := by nlinarith [hw2 i, sq_nonneg (u i x)]
      _ ≤ ∑ i, μ i * μ i * u i x * u i x :=
          single_le_sum (f := fun i => μ i * μ i * u i x * u i x)
            (fun i _ => by nlinarith [sq_nonneg (μ i * u i x)]) (mem_univ i)
      _ = ∑ y, B x y ^ 2 := by
          have := hrow μ μ x x
          simp only [← hB] at this
          simp only [sq, this, spec_sum]
      _ ≤ _ := hK2 x
  refine ⟨spec_sum u w, spec_sum u e₁, spec_sum u e₂, M (θ j), g, hM0 _ (hθ0 j),
    single_le_sum (f := fun j => M (θ j)) (fun _ _ => Nat.zero_le _) (mem_range.2 hj),
    spec_sum_comm u w, fun x => ?_, ?_, fun f h => ?_, fun x y => ?_, ?_, fun f h => ?_, fun x x' hx => ?_⟩
  · simp only [sq, hB, hrow, hww]
  · simp only [hB, spec_sum_trace_three ho]
    have h1 : θ j * n * ∑ i, μ i ^ 2 ≤ η * K ^ 2 * (n : ℝ) ^ 3 := by
      calc _ ≤ η * n * (K ^ 2 * (n : ℝ) ^ 2) := by
            have := hθη j
            have := sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (μ i)
            gcongr
        _ = _ := by ring
    refine le_trans ?_ (add_le_add_right h1 _)
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h2 := mul_nonneg (mul_nonneg (hθ0 j).le hn) (sq_nonneg (μ i))
    simp only [w]
    split_ifs with h
    · have h3 := (abs_lt.1 h).1
      nlinarith [sq_nonneg (μ i)]
    · linarith
  · simp only [hBW]
    exact spec_abs_sum_le hc _ _ (mul_nonneg hη.le hn)
      (fun i => (hdiff i).trans (mul_le_mul_of_nonneg_right (hθη j) hn)) f h
  · rw [hBW, spec_sum, spec_sum, spec_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := hθn j
    simp only [w, e₁, e₂]
    split_ifs <;> first | ring1 | (exfalso; linarith)
  · rw [spec_sum_sq ho]
    refine le_trans (le_of_eq ?_) hgap
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := hθn j
    simp only [e₁]
    split_ifs <;> first | ring1 | (exfalso; linarith)
  · refine spec_abs_sum_le hc _ _ (by positivity) (fun i => ?_) f h
    have h1 : θ (j + 1) * n ≤ η / M (θ j) * n := by
      rw [hθs]
      have := (hθη j).trans hη1.le
      have := hθ0 j
      gcongr
      nlinarith
    have h2 := mul_nonneg (hθ0 (j + 1)).le hn
    simp only [e₂]
    split_ifs with h
    · exact h.le.trans h1
    · simpa using h2.trans h1
  · refine le_trans (le_of_eq ?_) (hg x x' hx)
    have h1 : ∀ y, (spec_sum u w x y - spec_sum u w x' y) ^ 2 =
        spec_sum u w x y * spec_sum u w x y - 2 * (spec_sum u w x y * spec_sum u w x' y)
          + spec_sum u w x' y * spec_sum u w x' y := fun y => by ring
    simp only [h1]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hrow, hrow, hrow]
    simp only [spec_sum]
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring

variable {n : ℕ} {H : Finset (Finset (Fin n))} {r k : ℕ} {K q : ℝ}

theorem sum_edges (F : Finset (Fin n) → Fin n → ℝ) :
    ∑ e ∈ H, ∑ x ∈ e, F e x = ∑ x, ∑ e ∈ edgesAt H x, F e x := by
  apply Finset.sum_comm'
  intro e x
  simp [edgesAt]

theorem sum_pdeg_mul (x : Fin n) (F : Fin n → ℝ) :
    ∑ y, pdeg H x y * F y = ∑ f ∈ edgesAt H x, ∑ y ∈ f.erase x, F y := by
  rw [Finset.sum_comm' (t' := univ)
    (s' := fun y => if x = y then ∅ else H.filter fun e => x ∈ e ∧ y ∈ e)]
  · refine sum_congr rfl fun y _ => ?_
    unfold pdeg
    split_ifs <;> simp
  · intro f y
    by_cases h : x = y
    · simp [h]
    · simp [h, edgesAt, Ne.symm h, and_assoc]

theorem pdeg_nonneg (x y : Fin n) : 0 ≤ pdeg H x y := by
  unfold pdeg
  split_ifs <;> positivity

theorem pdeg_comm (x y : Fin n) : pdeg H x y = pdeg H y x := by
  unfold pdeg
  by_cases h : x = y
  · simp [h]
  · simp [h, Ne.symm h, and_comm]

theorem clash_nonneg (c : Fin n) (f g : Finset (Fin n)) : 0 ≤ clash H c f g := by
  unfold clash
  split_ifs <;> norm_num

theorem cover_card (F : Finset (Finset (Fin n))) (U : Finset (Fin n))
    (h : ∀ e ∈ F, e.card = r ∧ 2 ≤ (e ∩ U).card) :
    (U ∪ F.biUnion id).card ≤ U.card + F.card * (r - 2) := by
  have h1 : U ∪ F.biUnion id ⊆ U ∪ F.biUnion (fun e => e \ U) := by
    intro x hx
    by_cases hxU : x ∈ U
    · simp [hxU]
    · simp only [mem_union, mem_biUnion, id, mem_sdiff] at hx ⊢
      rcases hx with hx | ⟨e, he, hxe⟩
      · exact Or.inl hx
      · exact Or.inr ⟨e, he, hxe, hxU⟩
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  gcongr
  refine card_biUnion_le_card_mul _ _ _ fun e he => ?_
  have h2 := h e he
  have h3 := card_sdiff_add_card_inter e U
  omega

theorem pdeg_le (hk : 4 ≤ k) (hU : IsUniformFamily H r)
    (hN : ¬ HasSparseConfiguration H r k) (x y : Fin n) : pdeg H x y ≤ (k : ℝ) - 1 := by
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [← hk1]
  unfold pdeg
  split_ifs with hxy
  · positivity
  · by_contra hlt
    rw [not_le, Nat.cast_lt] at hlt
    obtain ⟨F, hF, hFk⟩ := exists_subset_card_eq
      (show k ≤ (H.filter fun e => x ∈ e ∧ y ∈ e).card by omega)
    apply hN
    refine ⟨F, hF.trans (filter_subset _ _), hFk, ?_⟩
    have h0 := cover_card (r := r) F {x, y} (fun e he => by
      have h1 := mem_filter.mp (hF he)
      refine ⟨hU e h1.1, ?_⟩
      rw [← card_pair hxy]
      apply card_le_card
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [h1.2])
    have h2 : (F.biUnion id).card ≤ ({x, y} ∪ F.biUnion id).card :=
      card_le_card subset_union_right
    rw [card_pair hxy, hFk] at h0
    have h3 : k * (r - 2) = (r - 2) * k := mul_comm _ _
    omega

theorem cross_le_of_not (hr : 3 ≤ r) (hk : 4 ≤ k) (hU : IsUniformFamily H r)
    (hN : ¬ HasSparseConfiguration H r k) {c : Fin n} {f g : Finset (Fin n)}
    (hf : f ∈ edgesAt H c) (hg : g ∈ edgesAt H c)
    (h1 : ¬ ∃ h ∈ H, 2 ≤ (h ∩ f).card ∧ ∃ w ∈ h ∩ g, w ≠ c)
    (h2 : ¬ ∃ h ∈ H, 2 ≤ (h ∩ g).card ∧ ∃ w ∈ h ∩ f, w ≠ c) :
    cross H c f g ≤ (k : ℝ) - 3 := by
  obtain ⟨hfH, hcf⟩ := mem_filter.mp hf
  obtain ⟨hgH, hcg⟩ := mem_filter.mp hg
  have hfr := hU f hfH
  have hgr := hU g hgH
  have hfg : ∀ w ∈ f, w ∈ g → w = c := by
    intro w hwf hwg
    by_contra hne
    exact h1 ⟨f, hfH, by rw [inter_self]; omega, w, mem_inter.mpr ⟨hwf, hwg⟩, hne⟩
  set X := H.filter fun h => (h ∩ f.erase c).Nonempty ∧ (h ∩ g.erase c).Nonempty with hX
  have hX1 : cross H c f g ≤ X.card := by
    have e1 : cross H c f g = ∑ h ∈ H,
        (((h ∩ f.erase c).card : ℝ) * ((h ∩ g.erase c).card : ℝ)) := by
      unfold cross
      have e2 : ∀ a ∈ f.erase c, ∀ b ∈ g.erase c, pdeg H a b =
          ∑ h ∈ H, (if a ∈ h then (1 : ℝ) else 0) * (if b ∈ h then (1 : ℝ) else 0) := by
        intro a ha b hb
        have hab : a ≠ b := by
          rintro rfl
          exact (mem_erase.mp ha).1 (hfg a (mem_erase.mp ha).2 (mem_erase.mp hb).2)
        rw [pdeg, ite_eq_right hab, ← Finset.sum_boole]
        refine sum_congr rfl fun h _ => ?_
        by_cases ha' : a ∈ h <;> by_cases hb' : b ∈ h <;> simp [ha', hb']
      rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => e2 a ha b hb]
      rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
      refine sum_congr rfl fun h _ => ?_
      rw [← sum_mul_sum, Finset.sum_boole, Finset.sum_boole, filter_mem_eq_inter,
        filter_mem_eq_inter, inter_comm, inter_comm (g.erase c)]
    rw [e1, hX, Finset.card_filter, Nat.cast_sum]
    refine sum_le_sum fun h hh => ?_
    by_cases hc : (h ∩ f.erase c).Nonempty ∧ (h ∩ g.erase c).Nonempty
    · obtain ⟨a, ha⟩ := hc.1
      obtain ⟨b, hb⟩ := hc.2
      simp only [mem_inter, mem_erase] at ha hb
      have q1 : (h ∩ f.erase c).card ≤ 1 := by
        by_contra hlt
        refine h1 ⟨h, hh, ?_, b, mem_inter.mpr ⟨hb.1, hb.2.2⟩, hb.2.1⟩
        have := card_le_card (inter_subset_inter_left (s := h) (erase_subset c f))
        omega
      have q2 : (h ∩ g.erase c).card ≤ 1 := by
        by_contra hlt
        refine h2 ⟨h, hh, ?_, a, mem_inter.mpr ⟨ha.1, ha.2.2⟩, ha.2.1⟩
        have := card_le_card (inter_subset_inter_left (s := h) (erase_subset c g))
        omega
      rw [ite_eq_left hc]
      exact_mod_cast Nat.mul_le_mul q1 q2
    · rw [ite_eq_right hc]
      rw [not_and_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at hc
      rcases hc with hc | hc <;> simp [hc]
  refine hX1.trans ?_
  have hk3 : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [← hk3, Nat.cast_le]
  by_contra hlt
  obtain ⟨F, hF, hFk⟩ := exists_subset_card_eq (show k - 2 ≤ X.card by omega)
  have hfX : f ∉ F := by
    intro h
    obtain ⟨b, hb⟩ := (mem_filter.mp (hF h)).2.2
    simp only [mem_inter, mem_erase] at hb
    exact hb.2.1 (hfg b hb.1 hb.2.2)
  have hgX : g ∉ F := by
    intro h
    obtain ⟨b, hb⟩ := (mem_filter.mp (hF h)).2.1
    simp only [mem_inter, mem_erase] at hb
    exact hb.2.1 (hfg b hb.2.2 hb.1)
  have hne : f ≠ g := by
    rintro rfl
    have : f ⊆ {c} := fun w hw => mem_singleton.mpr (hfg w hw hw)
    have := card_le_card this
    simp only [card_singleton] at this
    omega
  have hint : f ∩ g = {c} := by
    ext w
    simp only [mem_inter, mem_singleton]
    exact ⟨fun h => hfg w h.1 h.2, by rintro rfl; exact ⟨hcf, hcg⟩⟩
  have hcu : (f ∪ g).card + 1 = 2 * r := by
    have := card_union_add_card_inter f g
    rw [hint, card_singleton] at this
    omega
  apply hN
  refine ⟨insert f (insert g F), ?_, ?_, ?_⟩
  · intro h hh
    simp only [mem_insert] at hh
    rcases hh with rfl | rfl | hh
    · exact hfH
    · exact hgH
    · exact (mem_filter.mp (hF hh)).1
  · rw [card_insert_of_notMem (by simp [hne, hfX]), card_insert_of_notMem hgX, hFk]
    omega
  · have h0 := cover_card (r := r) F (f ∪ g) (fun e he => by
      obtain ⟨heH, ⟨a, ha⟩, ⟨b, hb⟩⟩ := mem_filter.mp (hF he)
      simp only [mem_inter, mem_erase] at ha hb
      refine ⟨hU e heH, ?_⟩
      have hab : a ≠ b := by
        rintro rfl
        exact ha.2.1 (hfg a ha.2.2 hb.2.2)
      rw [← card_pair hab]
      apply card_le_card
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · simp [ha.1, ha.2.2]
      · simp [hb.1, hb.2.2])
    have h3 : (insert f (insert g F)).biUnion id = (f ∪ g) ∪ F.biUnion id := by
      rw [biUnion_insert, biUnion_insert, union_assoc]
      rfl
    rw [h3]
    refine h0.trans ?_
    rw [hFk]
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith

theorem card_edge_erase (hU : IsUniformFamily H r) {c : Fin n} {f : Finset (Fin n)}
    (hf : f ∈ edgesAt H c) : (f.erase c).card + 1 = r := by
  obtain ⟨hfH, hcf⟩ := mem_filter.mp hf
  rw [card_erase_add_one hcf, hU f hfH]

theorem cross_le (hr : 3 ≤ r) (hk : 4 ≤ k) (hU : IsUniformFamily H r)
    (hN : ¬ HasSparseConfiguration H r k) {c : Fin n} {f g : Finset (Fin n)}
    (hf : f ∈ edgesAt H c) (hg : g ∈ edgesAt H c) :
    cross H c f g ≤ ((k : ℝ) - 3) +
      (r : ℝ) ^ 2 * ((k : ℝ) - 1) * (clash H c f g + clash H c g f) := by
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hb : cross H c f g ≤ (r : ℝ) ^ 2 * ((k : ℝ) - 1) := by
    have h1 : cross H c f g ≤ ∑ a ∈ f.erase c, ∑ b ∈ g.erase c, ((k : ℝ) - 1) :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => pdeg_le hk hU hN a b
    simp only [sum_const, nsmul_eq_mul] at h1
    have h2 : ((f.erase c).card : ℝ) ≤ r := by
      have := card_edge_erase hU hf
      exact_mod_cast (show (f.erase c).card ≤ r by omega)
    have h3 : ((g.erase c).card : ℝ) ≤ r := by
      have := card_edge_erase hU hg
      exact_mod_cast (show (g.erase c).card ≤ r by omega)
    refine h1.trans ?_
    rw [pow_two, mul_assoc]
    have : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    gcongr
  have hp : 0 ≤ (r : ℝ) ^ 2 * ((k : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
  by_cases h1 : ∃ h ∈ H, 2 ≤ (h ∩ f).card ∧ ∃ w ∈ h ∩ g, w ≠ c
  · have e1 : clash H c f g = 1 := ite_eq_left h1
    have := mul_nonneg hp (clash_nonneg (H := H) c g f)
    rw [e1]
    nlinarith
  · by_cases h2 : ∃ h ∈ H, 2 ≤ (h ∩ g).card ∧ ∃ w ∈ h ∩ f, w ≠ c
    · have e1 : clash H c g f = 1 := ite_eq_left h2
      have := mul_nonneg hp (clash_nonneg (H := H) c f g)
      rw [e1]
      nlinarith
    · have e1 : clash H c f g = 0 := ite_eq_right h1
      have e2 : clash H c g f = 0 := ite_eq_right h2
      rw [e1, e2]
      have := cross_le_of_not hr hk hU hN hf hg h1 h2
      linarith

theorem clash_sum_le (hU : IsUniformFamily H r) (hK0 : 0 ≤ K)
    (hK : ∀ x y, pdeg H x y ≤ K) {c : Fin n} {f : Finset (Fin n)} (hf : f ∈ edgesAt H c) :
    ∑ g ∈ edgesAt H c, clash H c f g ≤ (r : ℝ) ^ 3 * K ^ 2 := by
  have hfr : f.card = r := hU f (mem_filter.mp hf).1
  have s1 : ∀ g ∈ edgesAt H c, clash H c f g ≤
      ∑ h ∈ H, (if 2 ≤ (h ∩ f).card then (1 : ℝ) else 0) *
        ∑ w ∈ h.erase c, if w ∈ g then (1 : ℝ) else 0 := by
    intro g _
    have hnn : ∀ h ∈ H, 0 ≤ (if 2 ≤ (h ∩ f).card then (1 : ℝ) else 0) *
        ∑ w ∈ h.erase c, if w ∈ g then (1 : ℝ) else 0 := by
      intro h _
      refine mul_nonneg (by split_ifs <;> norm_num) (sum_nonneg fun w _ => ?_)
      split_ifs <;> norm_num
    unfold clash
    split_ifs with hc
    · obtain ⟨h, hh, h2, w, hw, hwc⟩ := hc
      refine le_trans ?_ (single_le_sum hnn hh)
      rw [ite_eq_left h2, one_mul]
      have hw' := mem_inter.mp hw
      refine le_trans ?_ (single_le_sum (f := fun w => if w ∈ g then (1 : ℝ) else 0)
        (fun w _ => by split_ifs <;> norm_num) (mem_erase.mpr ⟨hwc, hw'.1⟩))
      simp [hw'.2]
    · exact sum_nonneg hnn
  have s2 : ∀ h ∈ H, ∑ g ∈ edgesAt H c, ∑ w ∈ h.erase c, (if w ∈ g then (1 : ℝ) else 0) ≤
      r * K := by
    intro h hh
    rw [sum_comm]
    have : ∀ w ∈ h.erase c, ∑ g ∈ edgesAt H c, (if w ∈ g then (1 : ℝ) else 0) ≤ K := by
      intro w hw
      refine le_trans (le_of_eq ?_) (hK c w)
      rw [Finset.sum_boole, pdeg, ite_eq_right (mem_erase.mp hw).1.symm, edgesAt, filter_filter]
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have : ((h.erase c).card : ℝ) ≤ r := by
      rw [← hU h hh]
      exact_mod_cast card_le_card (erase_subset c h)
    gcongr
  have s3 : ∑ h ∈ H, (if 2 ≤ (h ∩ f).card then (1 : ℝ) else 0) ≤ r ^ 2 * K := by
    have t1 : ∀ h ∈ H, (if 2 ≤ (h ∩ f).card then (1 : ℝ) else 0) ≤
        ∑ a ∈ f, ∑ b ∈ f.erase a, if a ∈ h ∧ b ∈ h then (1 : ℝ) else 0 := by
      intro h _
      have hnn : ∀ a ∈ f, 0 ≤ ∑ b ∈ f.erase a, if a ∈ h ∧ b ∈ h then (1 : ℝ) else 0 :=
        fun a _ => sum_nonneg fun b _ => by split_ifs <;> norm_num
      split_ifs with h2
      · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h2
        rw [mem_inter] at ha hb
        refine le_trans ?_ (single_le_sum hnn ha.2)
        refine le_trans ?_ (single_le_sum (f := fun b => if a ∈ h ∧ b ∈ h then (1 : ℝ) else 0)
          (fun b _ => by split_ifs <;> norm_num)
          (mem_erase.mpr ⟨hab.symm, hb.2⟩))
        simp [ha.1, hb.1]
      · exact sum_nonneg hnn
    refine (sum_le_sum t1).trans ?_
    rw [sum_comm]
    have t2 : ∀ a ∈ f, ∑ h ∈ H, ∑ b ∈ f.erase a, (if a ∈ h ∧ b ∈ h then (1 : ℝ) else 0) ≤
        r * K := by
      intro a ha
      rw [sum_comm]
      have : ∀ b ∈ f.erase a, ∑ h ∈ H, (if a ∈ h ∧ b ∈ h then (1 : ℝ) else 0) ≤ K := by
        intro b hb
        refine le_trans (le_of_eq ?_) (hK a b)
        rw [Finset.sum_boole, pdeg, ite_eq_right (mem_erase.mp hb).1.symm]
      refine (sum_le_sum this).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have : ((f.erase a).card : ℝ) ≤ r := by
        rw [← hfr]
        exact_mod_cast card_le_card (erase_subset a f)
      gcongr
    refine (sum_le_sum t2).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, hfr]
    ring
  calc ∑ g ∈ edgesAt H c, clash H c f g
      ≤ ∑ g ∈ edgesAt H c, ∑ h ∈ H, (if 2 ≤ (h ∩ f).card then (1 : ℝ) else 0) *
        ∑ w ∈ h.erase c, (if w ∈ g then (1 : ℝ) else 0) := sum_le_sum s1
    _ = ∑ h ∈ H, (if 2 ≤ (h ∩ f).card then (1 : ℝ) else 0) *
        ∑ g ∈ edgesAt H c, ∑ w ∈ h.erase c, (if w ∈ g then (1 : ℝ) else 0) := by
        rw [sum_comm]
        exact sum_congr rfl fun h _ => by rw [mul_sum]
    _ ≤ ∑ h ∈ H, (if 2 ≤ (h ∩ f).card then (1 : ℝ) else 0) * (r * K) := by
        refine sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (s2 h hh) ?_
        split_ifs <;> norm_num
    _ ≤ (r ^ 2 * K) * (r * K) := by
        rw [← sum_mul]
        gcongr
    _ = (r : ℝ) ^ 3 * K ^ 2 := by ring

def flags {n : ℕ} (H : Finset (Finset (Fin n))) (c : Fin n) :
    Finset ((_ : Finset (Fin n)) × Fin n) :=
  (edgesAt H c).sigma fun f => f.erase c

noncomputable def half {n : ℕ} (W : Fin n → Fin n → ℝ) (c : Fin n)
    (p : (_ : Finset (Fin n)) × Fin n) (x : Fin n) : ℝ :=
  ∑ y ∈ (p.1.erase c).erase p.2, W x y

theorem sum_flags (c : Fin n) (φ : Fin n → ℝ) :
    ∑ p ∈ flags H c, φ p.2 = ∑ x, pdeg H c x * φ x := by
  rw [sum_pdeg_mul, flags, sum_sigma]

theorem flag_sum (hU : IsUniformFamily H r) (A : Fin n → Fin n → ℝ) :
    ∑ c, ∑ p ∈ flags H c, half A c p p.2 =
      ((r : ℝ) - 2) * ∑ x, ∑ y, pdeg H x y * A x y := by
  have e1 : ∑ c, ∑ p ∈ flags H c, half A c p p.2 =
      ∑ f ∈ H, ∑ c ∈ f, ∑ x ∈ f.erase c, ∑ y ∈ (f.erase c).erase x, A x y := by
    rw [sum_edges]
    refine sum_congr rfl fun c _ => ?_
    rw [flags, sum_sigma]
    rfl
  have e2 : ∑ x, ∑ y, pdeg H x y * A x y =
      ∑ f ∈ H, ∑ x ∈ f, ∑ y ∈ f.erase x, A x y := by
    rw [sum_edges]
    exact sum_congr rfl fun x _ => sum_pdeg_mul x _
  rw [e1, e2, mul_sum]
  refine sum_congr rfl fun f hf => ?_
  rw [sum_comm' (t' := f) (s' := fun x => f.erase x), mul_sum]
  · refine sum_congr rfl fun x hx => ?_
    rw [sum_comm' (t' := f.erase x) (s' := fun y => (f.erase x).erase y), mul_sum]
    · refine sum_congr rfl fun y hy => ?_
      rw [sum_const, nsmul_eq_mul]
      have h1 := card_erase_add_one hx
      have h2 := card_erase_add_one hy
      rw [hU f hf] at h1
      have h3 : (((f.erase x).erase y).card : ℝ) + 1 + 1 = r := by
        rw [← h1, ← h2]
        push_cast
        ring
      rw [← h3]
      ring
    · intro c y
      simp only [mem_erase, ne_eq]
      tauto
  · intro c x
    simp only [mem_erase, ne_eq]
    tauto

theorem sum_pdeg (hU : IsUniformFamily H r) (x : Fin n) :
    ∑ y, pdeg H x y = ((r : ℝ) - 1) * (edgesAt H x).card := by
  have h := sum_pdeg_mul (H := H) x (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at h
  rw [h, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun f hf => ?_
  have := card_edge_erase hU hf
  rw [← this]
  push_cast
  ring

theorem deg_le (hr : 3 ≤ r) (hU : IsUniformFamily H r) (hK : ∀ x y, pdeg H x y ≤ K)
    (x : Fin n) : ((edgesAt H x).card : ℝ) ≤ K * n := by
  have h1 := sum_pdeg hU x
  have h2 : ∑ y, pdeg H x y ≤ ∑ _y : Fin n, K := sum_le_sum fun y _ => hK x y
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h4 : (0 : ℝ) ≤ (edgesAt H x).card := by positivity
  nlinarith

theorem trace_le (hr : 3 ≤ r) (hU : IsUniformFamily H r) (hK0 : 0 ≤ K)
    (hK : ∀ x y, pdeg H x y ≤ K)
    (hC : ∀ c f g, f ∈ edgesAt H c → g ∈ edgesAt H c →
      cross H c f g ≤ q + (r : ℝ) ^ 2 * K * (clash H c f g + clash H c g f)) :
    ∑ x, ∑ y, ∑ z, pdeg H x y * pdeg H y z * pdeg H z x ≤
      q * ∑ x, ((edgesAt H x).card : ℝ) ^ 2 + 2 * (r : ℝ) ^ 5 * K ^ 4 * (n : ℝ) ^ 2 := by
  have h1 : ∀ c, ∑ y, ∑ z, pdeg H c y * pdeg H y z * pdeg H z c ≤
      q * ((edgesAt H c).card : ℝ) ^ 2 + 2 * (r : ℝ) ^ 5 * K ^ 4 * n := by
    intro c
    have e1 : ∑ y, ∑ z, pdeg H c y * pdeg H y z * pdeg H z c =
        ∑ f ∈ edgesAt H c, ∑ g ∈ edgesAt H c, cross H c f g := by
      have : ∀ y, ∑ z, pdeg H c y * pdeg H y z * pdeg H z c =
          pdeg H c y * ∑ g ∈ edgesAt H c, ∑ z ∈ g.erase c, pdeg H y z := by
        intro y
        rw [← sum_pdeg_mul, mul_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [pdeg_comm z c]
        ring
      rw [sum_congr rfl fun y _ => this y, sum_pdeg_mul]
      refine sum_congr rfl fun f _ => ?_
      rw [sum_comm]
      rfl
    rw [e1]
    have h2 : ∑ f ∈ edgesAt H c, ∑ g ∈ edgesAt H c, cross H c f g ≤
        ∑ f ∈ edgesAt H c, ∑ g ∈ edgesAt H c,
          (q + (r : ℝ) ^ 2 * K * (clash H c f g + clash H c g f)) :=
      sum_le_sum fun f hf => sum_le_sum fun g hg => hC c f g hf hg
    refine h2.trans ?_
    have h3 : ∑ f ∈ edgesAt H c, ∑ g ∈ edgesAt H c, clash H c f g ≤
        (K * n) * ((r : ℝ) ^ 3 * K ^ 2) := by
      refine (sum_le_sum fun f hf => clash_sum_le hU hK0 hK hf).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have := deg_le hr hU hK c
      gcongr
    have h4 : ∑ f ∈ edgesAt H c, ∑ g ∈ edgesAt H c, clash H c g f =
        ∑ f ∈ edgesAt H c, ∑ g ∈ edgesAt H c, clash H c f g := sum_comm
    simp only [sum_add_distrib, ← mul_sum, h4, sum_const, nsmul_eq_mul]
    have h5 : 0 ≤ (r : ℝ) ^ 2 * K := by positivity
    have h6 := mul_le_mul_of_nonneg_left h3 h5
    nlinarith
  refine (sum_le_sum fun c _ => h1 c).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem pair_sym {c : Fin n} {p p' : (_ : Finset (Fin n)) × Fin n}
    (hp : p ∈ flags H c) (hp' : p' ∈ flags H c) :
    half (pdeg H) c p' p.2 + half (pdeg H) c p p'.2 ≤ cross H c p.1 p'.1 := by
  have h1 := (mem_sigma.mp hp).2
  have h2 := (mem_sigma.mp hp').2
  have e1 : cross H c p.1 p'.1 = ∑ a ∈ p.1.erase c, pdeg H a p'.2 +
      ∑ a ∈ p.1.erase c, half (pdeg H) c p' a := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => (add_sum_erase _ _ h2).symm
  have h3 : half (pdeg H) c p' p.2 ≤ ∑ a ∈ p.1.erase c, half (pdeg H) c p' a :=
    single_le_sum (f := fun a => half (pdeg H) c p' a)
      (fun a _ => sum_nonneg fun y _ => pdeg_nonneg a y) h1
  have h4 : half (pdeg H) c p p'.2 ≤ ∑ a ∈ p.1.erase c, pdeg H a p'.2 := by
    unfold half
    simp only [pdeg_comm p'.2]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun a _ _ => pdeg_nonneg a _
  linarith

theorem sum_group_le (hK : ∀ x y, pdeg H x y ≤ K) {c : Fin n}
    {G : Finset ((_ : Finset (Fin n)) × Fin n)} {I : Finset (Fin n)}
    (hG : G ⊆ flags H c) (hI : ∀ p ∈ G, p.2 ∈ I) (φ : Fin n → ℝ) (hφ : ∀ x, 0 ≤ φ x) :
    ∑ p ∈ G, φ p.2 ≤ K * ∑ x ∈ I, φ x := by
  have h1 : ∑ p ∈ G, φ p.2 = ∑ p ∈ G, if p.2 ∈ I then φ p.2 else 0 :=
    sum_congr rfl fun p hp => by rw [ite_eq_left (hI p hp)]
  have hnn : ∀ x, 0 ≤ if x ∈ I then φ x else 0 := fun x => by
    split_ifs
    · exact hφ x
    · exact le_rfl
  rw [h1]
  refine (sum_le_sum_of_subset_of_nonneg hG fun p _ _ => hnn p.2).trans ?_
  rw [sum_flags c fun x => if x ∈ I then φ x else 0]
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hK c x) (hnn x)).trans
    (le_of_eq ?_)
  rw [← mul_sum, sum_ite_mem, univ_inter]

theorem card_group_le (hK : ∀ x y, pdeg H x y ≤ K) {c : Fin n}
    {G : Finset ((_ : Finset (Fin n)) × Fin n)} {I : Finset (Fin n)}
    (hG : G ⊆ flags H c) (hI : ∀ p ∈ G, p.2 ∈ I) : (G.card : ℝ) ≤ K * I.card := by
  have h := sum_group_le hK hG hI (fun _ => 1) fun _ => zero_le_one
  simpa using h

theorem count_le (hr : 3 ≤ r) (hU : IsUniformFamily H r) (hK0 : 0 ≤ K)
    (hK : ∀ x y, pdeg H x y ≤ K)
    {G : Fin n → Finset ((_ : Finset (Fin n)) × Fin n)} {I : Finset (Fin n)}
    (hG : ∀ c, G c ⊆ flags H c) (hI : ∀ c, ∀ p ∈ G c, p.2 ∈ I)
    (F : Fin n → Fin n → Fin n → ℝ) (hF : ∀ x x' y, 0 ≤ F x x' y) :
    ∑ c, ∑ p ∈ G c, ∑ p' ∈ G c, half (F p.2) c p' p'.2 ≤
      r * K ^ 2 * ∑ x ∈ I, ∑ x' ∈ I, ∑ y, F x x' y := by
  set A : Fin n → Fin n → ℝ := fun x' y =>
    if x' ∈ I then K * ∑ x ∈ I, F x x' y else 0 with hA
  have hAnn : ∀ x' y, 0 ≤ A x' y := by
    intro x' y
    simp only [hA]
    split_ifs
    · exact mul_nonneg hK0 (sum_nonneg fun x _ => hF x x' y)
    · exact le_rfl
  have h1 : ∀ c, ∑ p ∈ G c, ∑ p' ∈ G c, half (F p.2) c p' p'.2 ≤
      ∑ p' ∈ flags H c, half A c p' p'.2 := by
    intro c
    rw [sum_comm]
    refine le_trans (sum_le_sum fun p' hp' => ?_)
      (sum_le_sum_of_subset_of_nonneg (hG c) fun p' _ _ => sum_nonneg fun y _ => hAnn _ _)
    unfold half
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    simp only [hA]
    rw [ite_eq_left (hI c p' hp')]
    exact sum_group_le hK (hG c) (hI c) (fun x => F x p'.2 y) fun x => hF x _ y
  refine (sum_le_sum fun c _ => h1 c).trans ?_
  rw [flag_sum hU]
  have h2 : ∑ x, ∑ y, pdeg H x y * A x y ≤ K * ∑ x, ∑ y, A x y := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hK x y) (hAnn x y)
  have h3 : ∑ x, ∑ y, A x y = K * ∑ x ∈ I, ∑ x' ∈ I, ∑ y, F x x' y := by
    have : ∀ x', ∑ y, A x' y = if x' ∈ I then K * ∑ x ∈ I, ∑ y, F x x' y else 0 := by
      intro x'
      simp only [hA]
      split_ifs
      · rw [← mul_sum, sum_comm]
      · simp
    rw [sum_congr rfl fun x' _ => this x', sum_ite_mem, univ_inter, ← mul_sum, sum_comm]
  rw [h3] at h2
  have h4 : 0 ≤ ∑ x ∈ I, ∑ x' ∈ I, ∑ y, F x x' y :=
    sum_nonneg fun x _ => sum_nonneg fun x' _ => sum_nonneg fun y _ => hF x x' y
  have h5 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h6 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ r - 2 by linarith)
  refine h6.trans ?_
  have h7 : 0 ≤ K * (K * ∑ x ∈ I, ∑ x' ∈ I, ∑ y, F x x' y) := by positivity
  nlinarith

theorem group_alpha (hU : IsUniformFamily H r) (hK0 : 0 ≤ K)
    (hK : ∀ x y, pdeg H x y ≤ K)
    (hC : ∀ c f g, f ∈ edgesAt H c → g ∈ edgesAt H c →
      cross H c f g ≤ q + (r : ℝ) ^ 2 * K * (clash H c f g + clash H c g f))
    {G : Fin n → Finset ((_ : Finset (Fin n)) × Fin n)} {I : Finset (Fin n)}
    (hG : ∀ c, G c ⊆ flags H c) (hI : ∀ c, ∀ p ∈ G c, p.2 ∈ I) :
    2 * ∑ c, ∑ p ∈ G c, ∑ p' ∈ G c, half (pdeg H) c p' p.2 ≤
      q * ∑ c, ((G c).card : ℝ) ^ 2 + 2 * (r : ℝ) ^ 6 * K ^ 4 * I.card * n := by
  have h1 : ∀ c, 2 * ∑ p ∈ G c, ∑ p' ∈ G c, half (pdeg H) c p' p.2 ≤
      q * ((G c).card : ℝ) ^ 2 + 2 * (r : ℝ) ^ 6 * K ^ 4 * I.card := by
    intro c
    have e1 : 2 * ∑ p ∈ G c, ∑ p' ∈ G c, half (pdeg H) c p' p.2 =
        ∑ p ∈ G c, ∑ p' ∈ G c, (half (pdeg H) c p' p.2 + half (pdeg H) c p p'.2) := by
      simp only [sum_add_distrib]
      rw [two_mul]
      congr 1
      exact sum_comm
    have h2 : ∑ p ∈ G c, ∑ p' ∈ G c, (half (pdeg H) c p' p.2 + half (pdeg H) c p p'.2) ≤
        ∑ p ∈ G c, ∑ p' ∈ G c,
          (q + (r : ℝ) ^ 2 * K * (clash H c p.1 p'.1 + clash H c p'.1 p.1)) := by
      refine sum_le_sum fun p hp => sum_le_sum fun p' hp' => ?_
      exact (pair_sym (hG c hp) (hG c hp')).trans
        (hC c _ _ (mem_sigma.mp (hG c hp)).1 (mem_sigma.mp (hG c hp')).1)
    have h3 : ∑ p ∈ G c, ∑ p' ∈ G c, clash H c p.1 p'.1 ≤
        (K * I.card) * (r * ((r : ℝ) ^ 3 * K ^ 2)) := by
      have : ∀ p ∈ G c, ∑ p' ∈ G c, clash H c p.1 p'.1 ≤ r * ((r : ℝ) ^ 3 * K ^ 2) := by
        intro p hp
        refine (sum_le_sum_of_subset_of_nonneg (hG c)
          fun p' _ _ => clash_nonneg c p.1 p'.1).trans ?_
        rw [flags, sum_sigma]
        have h4 := clash_sum_le hU hK0 hK (mem_sigma.mp (hG c hp)).1
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg r))
        rw [mul_sum]
        refine sum_le_sum fun g hg => ?_
        dsimp only
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (clash_nonneg _ _ _)
        have := card_edge_erase hU hg
        exact_mod_cast (show (g.erase c).card ≤ r by omega)
      refine (sum_le_sum this).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have := card_group_le hK (hG c) (hI c)
      gcongr
    have h4 : ∑ p ∈ G c, ∑ p' ∈ G c, clash H c p'.1 p.1 =
        ∑ p ∈ G c, ∑ p' ∈ G c, clash H c p.1 p'.1 := sum_comm
    rw [e1]
    refine h2.trans ?_
    simp only [sum_add_distrib, ← mul_sum, h4, sum_const, nsmul_eq_mul]
    have h5 : 0 ≤ (r : ℝ) ^ 2 * K := by positivity
    have h6 := mul_le_mul_of_nonneg_left h3 h5
    nlinarith
  rw [mul_sum]
  refine (sum_le_sum fun c _ => h1 c).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem group_form (hU : IsUniformFamily H r) (hK0 : 0 ≤ K)
    (hK : ∀ x y, pdeg H x y ≤ K) {E : Fin n → Fin n → ℝ} {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hE : ∀ u v : Fin n → ℝ, |∑ x, ∑ y, u x * E x y * v y| ≤
      ζ * (√(∑ x, u x ^ 2) * √(∑ y, v y ^ 2))) {c : Fin n}
    {G : Finset ((_ : Finset (Fin n)) × Fin n)} {I : Finset (Fin n)}
    (hG : G ⊆ flags H c) (hI : ∀ p ∈ G, p.2 ∈ I) :
    |∑ p ∈ G, ∑ p' ∈ G, half E c p' p.2| ≤ ζ * (r * K ^ 2 * I.card) := by
  set u : Fin n → ℝ := fun x => ∑ p ∈ G, if p.2 = x then (1 : ℝ) else 0 with hu
  set v : Fin n → ℝ := fun y => ∑ p ∈ G,
    if y ∈ (p.1.erase c).erase p.2 then (1 : ℝ) else 0 with hv
  have hcard := card_group_le hK hG hI
  have e1 : ∑ p ∈ G, ∑ p' ∈ G, half E c p' p.2 = ∑ x, ∑ y, u x * E x y * v y := by
    have a1 : ∀ x, ∑ y, E x y * v y = ∑ p' ∈ G, half E c p' x := by
      intro x
      simp only [hv, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun p' _ => ?_
      simp only [mul_ite, mul_one, mul_zero]
      rw [sum_ite_mem, univ_inter]
      rfl
    have a2 : ∀ x, ∑ y, u x * E x y * v y = ∑ p ∈ G,
        if p.2 = x then ∑ p' ∈ G, half E c p' x else 0 := by
      intro x
      simp only [mul_assoc]
      rw [← mul_sum, a1]
      simp only [hu, sum_mul, ite_mul, one_mul, zero_mul]
    simp only [a2]; refine Eq.trans ?_ sum_comm
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  have hu0 : ∀ x, 0 ≤ u x := fun x => sum_nonneg fun p _ => by split_ifs <;> norm_num
  have hv0 : ∀ y, 0 ≤ v y := fun y => sum_nonneg fun p _ => by split_ifs <;> norm_num
  have hu1 : ∀ x, u x ≤ K := by
    intro x
    have h1 : u x ≤ ∑ p ∈ flags H c, if p.2 = x then (1 : ℝ) else 0 :=
      sum_le_sum_of_subset_of_nonneg hG fun p _ _ => by split_ifs <;> norm_num
    rw [sum_flags c fun z => if z = x then (1 : ℝ) else 0] at h1
    refine h1.trans (le_trans (le_of_eq ?_) (hK c x))
    simp
  have hv1 : ∀ y, v y ≤ r * K := by
    intro y
    have h1 : v y ≤ ∑ p ∈ flags H c,
        if y ∈ (p.1.erase c).erase p.2 then (1 : ℝ) else 0 :=
      sum_le_sum_of_subset_of_nonneg hG fun p _ _ => by split_ifs <;> norm_num
    refine h1.trans ?_
    rw [flags, sum_sigma]
    have h2 : ∀ f ∈ edgesAt H c, ∑ x ∈ f.erase c,
        (if y ∈ (f.erase c).erase x then (1 : ℝ) else 0) ≤
        r * ∑ x ∈ f.erase c, if x = y then (1 : ℝ) else 0 := by
      intro f hf
      have h3 : ∑ x ∈ f.erase c, (if y ∈ (f.erase c).erase x then (1 : ℝ) else 0) ≤
          ∑ _x ∈ f.erase c, if y ∈ f.erase c then (1 : ℝ) else 0 := by
        refine sum_le_sum fun x _ => ?_
        by_cases hy : y ∈ f.erase c
        · rw [ite_eq_left hy]
          split_ifs <;> norm_num
        · rw [ite_eq_right hy, ite_eq_right fun h => hy (mem_of_mem_erase h)]
      refine h3.trans ?_
      rw [sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
      have := card_edge_erase hU hf
      have h4 : ((f.erase c).card : ℝ) ≤ r := by
        exact_mod_cast (show (f.erase c).card ≤ r by omega)
      refine mul_le_mul_of_nonneg_right h4 ?_
      split_ifs <;> norm_num
    refine (sum_le_sum h2).trans ?_
    rw [← mul_sum, ← sum_pdeg_mul c fun x => if x = y then (1 : ℝ) else 0]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (hK c y)) (Nat.cast_nonneg r)
    simp
  have hus : ∑ x, u x = G.card := by
    simp only [hu]
    rw [sum_comm]
    simp
  have hvs : ∑ y, v y ≤ r * G.card := by
    simp only [hv]
    rw [sum_comm]
    have : ∀ p ∈ G, ∑ y, (if y ∈ (p.1.erase c).erase p.2 then (1 : ℝ) else 0) ≤ r := by
      intro p hp
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
      have h1 := card_edge_erase hU (mem_sigma.mp (hG hp)).1
      have h2 := card_le_card (erase_subset p.2 (p.1.erase c))
      exact_mod_cast (show ((p.1.erase c).erase p.2).card ≤ r by omega)
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, mul_comm]
  have hu2 : ∑ x, u x ^ 2 ≤ K * (K * I.card) := by
    calc ∑ x, u x ^ 2 ≤ ∑ x, K * u x := sum_le_sum fun x _ => by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (hu1 x) (hu0 x)
      _ = K * G.card := by rw [← mul_sum, hus]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcard hK0
  have hrK : 0 ≤ (r : ℝ) * K := by positivity
  have hv2 : ∑ y, v y ^ 2 ≤ (r * K) * (r * (K * I.card)) := by
    calc ∑ y, v y ^ 2 ≤ ∑ y, (r * K) * v y := sum_le_sum fun y _ => by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (hv1 y) (hv0 y)
      _ ≤ (r * K) * (r * G.card) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left hvs hrK
      _ ≤ _ := by gcongr
  rw [e1]
  refine (hE u v).trans (mul_le_mul_of_nonneg_left ?_ hζ)
  rw [← Real.sqrt_mul (sum_nonneg fun x _ => sq_nonneg _)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  refine (mul_le_mul hu2 hv2 (sum_nonneg fun y _ => sq_nonneg _) (by positivity)).trans
    (le_of_eq ?_)
  ring

theorem group_le (hr : 3 ≤ r) (hU : IsUniformFamily H r) (hK0 : 0 ≤ K)
    (hK : ∀ x y, pdeg H x y ≤ K)
    (hC : ∀ c f g, f ∈ edgesAt H c → g ∈ edgesAt H c →
      cross H c f g ≤ q + (r : ℝ) ^ 2 * K * (clash H c f g + clash H c g f))
    {W E₁ E₂ : Fin n → Fin n → ℝ} {δ σ ζ : ℝ} (hζ : 0 ≤ ζ)
    (hdec : ∀ x y, pdeg H x y - W x y = E₁ x y + E₂ x y)
    (hE : ∀ u v : Fin n → ℝ, |∑ x, ∑ y, u x * E₂ x y * v y| ≤
      ζ * (√(∑ x, u x ^ 2) * √(∑ y, v y ^ 2)))
    {G : Fin n → Finset ((_ : Finset (Fin n)) × Fin n)} {I : Finset (Fin n)}
    (hG : ∀ c, G c ⊆ flags H c) (hI : ∀ c, ∀ p ∈ G c, p.2 ∈ I)
    (hW : ∀ x ∈ I, ∀ x' ∈ I, ∑ y, |W x y - W x' y| ≤ σ * n)
    (hbad : ∀ c, ∀ p ∈ G c, q / 2 + δ ≤ half W c p p.2) :
    2 * δ * ∑ c, ((G c).card : ℝ) ^ 2 ≤
      I.card * (2 * (r : ℝ) ^ 6 * K ^ 4 * n + 2 * (r * K ^ 2) *
        (σ * I.card * n + ∑ x ∈ I, ∑ y, |E₁ x y| + ζ * n)) := by
  have h0 := group_alpha hU hK0 hK hC hG hI
  have e1 : ∀ c, ∀ p ∈ G c, ∀ p' ∈ G c, half (pdeg H) c p' p.2 = half W c p' p'.2 +
      half (fun x y => W p.2 y - W x y) c p' p'.2 + half (fun _ y => E₁ p.2 y) c p' p'.2 +
      half E₂ c p' p.2 := by
    intro c p _ p' _
    unfold half
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    have := hdec p.2 y
    linarith
  have h1 : ∀ c, (q / 2 + δ) * ((G c).card : ℝ) ^ 2 ≤
      ∑ p ∈ G c, ∑ p' ∈ G c, half W c p' p'.2 := by
    intro c
    have : ∑ _p ∈ G c, ∑ _p' ∈ G c, (q / 2 + δ) ≤
        ∑ p ∈ G c, ∑ p' ∈ G c, half W c p' p'.2 :=
      sum_le_sum fun p _ => sum_le_sum fun p' hp' => hbad c p' hp'
    refine le_trans (le_of_eq ?_) this
    simp only [sum_const, nsmul_eq_mul]
    ring
  have h2 := count_le hr hU hK0 hK hG hI (fun x x' y => |W x y - W x' y|)
    fun _ _ _ => abs_nonneg _
  have h3 := count_le hr hU hK0 hK hG hI (fun x _ y => |E₁ x y|) fun _ _ _ => abs_nonneg _
  have h4 : ∑ x ∈ I, ∑ x' ∈ I, ∑ y, |W x y - W x' y| ≤ I.card * (I.card * (σ * n)) := by
    refine (sum_le_sum fun x hx => sum_le_sum fun x' hx' => hW x hx x' hx').trans
      (le_of_eq ?_)
    simp only [sum_const, nsmul_eq_mul]
  have h5 : ∑ x ∈ I, ∑ _x' ∈ I, ∑ y, |E₁ x y| = I.card * ∑ x ∈ I, ∑ y, |E₁ x y| := by
    simp only [sum_const, nsmul_eq_mul, mul_sum]
  have h6 : ∀ c, |∑ p ∈ G c, ∑ p' ∈ G c, half E₂ c p' p.2| ≤ ζ * (r * K ^ 2 * I.card) :=
    fun c => group_form hU hK0 hK hζ hE (hG c) (hI c)
  have h7 : -(n * (ζ * (r * K ^ 2 * I.card))) ≤
      ∑ c, ∑ p ∈ G c, ∑ p' ∈ G c, half E₂ c p' p.2 := by
    have : ∑ _c : Fin n, -(ζ * (r * K ^ 2 * I.card)) ≤
        ∑ c, ∑ p ∈ G c, ∑ p' ∈ G c, half E₂ c p' p.2 :=
      sum_le_sum fun c _ => (abs_le.mp (h6 c)).1
    refine le_trans (le_of_eq ?_) this
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hneg : ∀ (F : Fin n → Fin n → ℝ) (c : Fin n) (p : (_ : Finset (Fin n)) × Fin n)
      (x : Fin n), -half (fun x y => |F x y|) c p x ≤ half F c p x := by
    intro F c p x
    unfold half
    rw [← sum_neg_distrib]
    exact sum_le_sum fun y _ => neg_abs_le _
  have h8 : -∑ c, ∑ p ∈ G c, ∑ p' ∈ G c, half (fun x y => |W p.2 y - W x y|) c p' p'.2 ≤
      ∑ c, ∑ p ∈ G c, ∑ p' ∈ G c, half (fun x y => W p.2 y - W x y) c p' p'.2 := by
    simp only [← sum_neg_distrib]
    exact sum_le_sum fun c _ => sum_le_sum fun p _ => sum_le_sum fun p' _ =>
      hneg (fun x y => W p.2 y - W x y) c p' p'.2
  have h9 : -∑ c, ∑ p ∈ G c, ∑ p' ∈ G c, half (fun _ y => |E₁ p.2 y|) c p' p'.2 ≤
      ∑ c, ∑ p ∈ G c, ∑ p' ∈ G c, half (fun _ y => E₁ p.2 y) c p' p'.2 := by
    simp only [← sum_neg_distrib]
    exact sum_le_sum fun c _ => sum_le_sum fun p _ => sum_le_sum fun p' _ =>
      hneg (fun _ y => E₁ p.2 y) c p' p'.2
  have h10 : (q / 2 + δ) * ∑ c, ((G c).card : ℝ) ^ 2 ≤
      ∑ c, ∑ p ∈ G c, ∑ p' ∈ G c, half W c p' p'.2 := by
    rw [mul_sum]
    exact sum_le_sum fun c _ => h1 c
  have e2 : ∑ c, ∑ p ∈ G c, ∑ p' ∈ G c, half (pdeg H) c p' p.2 =
      ∑ c, ∑ p ∈ G c, ∑ p' ∈ G c, half W c p' p'.2 +
      ∑ c, ∑ p ∈ G c, ∑ p' ∈ G c, half (fun x y => W p.2 y - W x y) c p' p'.2 +
      ∑ c, ∑ p ∈ G c, ∑ p' ∈ G c, half (fun _ y => E₁ p.2 y) c p' p'.2 +
      ∑ c, ∑ p ∈ G c, ∑ p' ∈ G c, half E₂ c p' p.2 := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun c _ => sum_congr rfl fun p hp => sum_congr rfl fun p' hp' =>
      e1 c p hp p' hp'
  rw [e2] at h0
  rw [h5] at h3
  have hrK : 0 ≤ (r : ℝ) * K ^ 2 := by positivity
  have h11 := mul_le_mul_of_nonneg_left h4 hrK
  have h12 := h2.trans h11
  nlinarith

noncomputable def bad {n : ℕ} (H : Finset (Finset (Fin n))) (W : Fin n → Fin n → ℝ) (t : ℝ)
    (c : Fin n) : Finset ((_ : Finset (Fin n)) × Fin n) :=
  (flags H c).filter fun p => t < half W c p p.2

theorem sum_abs_le {ι : Type} (s : Finset ι) (f : ι → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (h : (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 ≤ t ^ 2) : ∑ i ∈ s, |f i| ≤ t := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => |f i|)
  simp only [sq_abs] at h1
  exact (pow_le_pow_iff_left₀ (sum_nonneg fun i _ => abs_nonneg _) ht two_ne_zero).mp
    (h1.trans h)

theorem bad_le (hr : 3 ≤ r) (hU : IsUniformFamily H r) (hK0 : 0 ≤ K)
    (hK : ∀ x y, pdeg H x y ≤ K)
    (hC : ∀ c f g, f ∈ edgesAt H c → g ∈ edgesAt H c →
      cross H c f g ≤ q + (r : ℝ) ^ 2 * K * (clash H c f g + clash H c g f))
    {W E₁ E₂ : Fin n → Fin n → ℝ} {δ σ : ℝ} {M : ℕ} (hM : 0 < M) (g : Fin n → Fin M)
    (hδ : 0 < δ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hdec : ∀ x y, pdeg H x y - W x y = E₁ x y + E₂ x y)
    (hE : ∀ u v : Fin n → ℝ, |∑ x, ∑ y, u x * E₂ x y * v y| ≤
      σ ^ 2 / M * n * (√(∑ x, u x ^ 2) * √(∑ y, v y ^ 2)))
    (hE1 : ∑ x, ∑ y, E₁ x y ^ 2 ≤ σ ^ 2 * (n : ℝ) ^ 2)
    (hW : ∀ x x', g x = g x' → ∑ y, (W x y - W x' y) ^ 2 ≤ σ ^ 2 * n) :
    2 * δ * (∑ c, ((bad H W (q / 2 + δ) c).card : ℝ)) ^ 2 ≤
      (n : ℝ) ^ 3 * (2 * (r : ℝ) ^ 6 * K ^ 4 * M + 6 * r * K ^ 2 * σ * n) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set I : Fin M → Finset (Fin n) := fun i => univ.filter fun x => g x = i with hIdef
  set G : Fin M → Fin n → Finset ((_ : Finset (Fin n)) × Fin n) := fun i c =>
    (bad H W (q / 2 + δ) c).filter fun p => g p.2 = i with hGdef
  set R : Fin M → ℝ := fun i => 2 * (r : ℝ) ^ 6 * K ^ 4 * n + 2 * (r * K ^ 2) *
    (σ * (I i).card * n + ∑ x ∈ I i, ∑ y, |E₁ x y| + (σ ^ 2 / M * n) * n) with hRdef
  have hgr : ∀ i, 2 * δ * ∑ c, ((G i c).card : ℝ) ^ 2 ≤ (I i).card * R i := by
    intro i
    refine group_le hr hU hK0 hK hC (by positivity) hdec hE ?_ ?_ ?_ ?_
    · exact fun c => (filter_subset _ _).trans (filter_subset _ _)
    · exact fun c p hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
    · intro x hx x' hx'
      refine sum_abs_le univ (fun y => W x y - W x' y) (by positivity) ?_
      have := hW x x' ((mem_filter.mp hx).2.trans (mem_filter.mp hx').2.symm)
      rw [card_univ, Fintype.card_fin]
      calc (n : ℝ) * ∑ y, (W x y - W x' y) ^ 2 ≤ n * (σ ^ 2 * n) := by gcongr
        _ = _ := by ring
    · exact fun c p hp => (mem_filter.mp (mem_filter.mp hp).1).2.le
  have hfib : ∀ F : Fin n → ℝ, ∑ i, ∑ x ∈ I i, F x = ∑ x, F x := fun F =>
    sum_fiberwise univ g F
  have hIsum : ∑ i, ((I i).card : ℝ) = n := by
    have := hfib fun _ => 1
    simpa using this
  have hb : ∑ c, ((bad H W (q / 2 + δ) c).card : ℝ) = ∑ i, ∑ c, ((G i c).card : ℝ) := by
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [card_eq_sum_card_fiberwise (f := fun p => g p.2) (t := univ)
      (fun _ _ => by simp)]
    push_cast
    rfl
  have hR0 : ∀ i, 0 ≤ R i := by
    intro i
    have : 0 ≤ ∑ x ∈ I i, ∑ y, |E₁ x y| := sum_nonneg fun x _ => sum_nonneg fun y _ => abs_nonneg _
    simp only [hRdef]
    positivity
  have hE1' : ∑ x, ∑ y, |E₁ x y| ≤ σ * (n : ℝ) ^ 2 := by
    rw [← sum_product']
    refine sum_abs_le (univ ×ˢ univ) (fun p : Fin n × Fin n => E₁ p.1 p.2) (by positivity) ?_
    rw [card_product, card_univ, Fintype.card_fin, sum_product]
    push_cast
    calc (n : ℝ) * n * ∑ x, ∑ y, E₁ x y ^ 2 ≤ n * n * (σ ^ 2 * (n : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  have hRsum : ∑ i, R i ≤ n * (2 * (r : ℝ) ^ 6 * K ^ 4 * M + 6 * r * K ^ 2 * σ * n) := by
    have e1 : ∑ i, R i = 2 * (r : ℝ) ^ 6 * K ^ 4 * n * M + 2 * (r * K ^ 2) *
        (σ * n * n + ∑ x, ∑ y, |E₁ x y| + σ ^ 2 * n * n) := by
      simp only [hRdef, sum_add_distrib, ← mul_sum, ← sum_mul, hIsum, hfib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [e1]
    have h1 : σ ^ 2 * n * n ≤ σ * (n : ℝ) ^ 2 := by
      have : σ ^ 2 ≤ σ := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (n : ℝ))]
    have h2 : 0 ≤ (r : ℝ) * K ^ 2 := by positivity
    have h3 : σ * n * n + ∑ x, ∑ y, |E₁ x y| + σ ^ 2 * n * n ≤ 3 * (σ * (n : ℝ) ^ 2) := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 h2]
  have hcs : (∑ i, ∑ c, ((G i c).card : ℝ)) ^ 2 ≤
      (∑ i, ((I i).card : ℝ)) * ∑ i, n * R i / (2 * δ) := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => Nat.cast_nonneg _)
      (fun i _ => div_nonneg (mul_nonneg hn (hR0 i)) (by linarith)) fun i _ => ?_
    have h1 := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun c => ((G i c).card : ℝ))
    rw [card_univ, Fintype.card_fin] at h1
    have h2 := mul_le_mul_of_nonneg_left (hgr i) hn
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    nlinarith
  rw [hIsum, ← sum_div, ← mul_sum] at hcs
  rw [hb]
  refine (mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * δ by linarith)).trans ?_
  have e3 : 2 * δ * (n * (n * (∑ i, R i) / (2 * δ))) = (n : ℝ) ^ 2 * ∑ i, R i := by
    field_simp
  rw [e3]
  refine (mul_le_mul_of_nonneg_left hRsum (sq_nonneg (n : ℝ))).trans (le_of_eq ?_)
  ring

theorem weighted_le (hr : 3 ≤ r) (hU : IsUniformFamily H r) (hK0 : 0 ≤ K)
    (hK : ∀ x y, pdeg H x y ≤ K) {W : Fin n → Fin n → ℝ}
    (hi : ∀ x, ∑ y, W x y ^ 2 = ∑ y, pdeg H x y * W x y) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 < τ)
    (hb : ∑ c, ((bad H W t c).card : ℝ) ≤ τ ^ 2 * (n : ℝ) ^ 2) :
    ((r : ℝ) - 2) * ∑ x, ((edgesAt H x).card : ℝ) * ∑ y, W x y ^ 2 ≤
      t * ((r : ℝ) - 1) * ∑ x, ((edgesAt H x).card : ℝ) ^ 2 +
        K * τ * ((r : ℝ) ^ 2 * K ^ 3 + 1) * (n : ℝ) ^ 3 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  set d : Fin n → ℝ := fun x => ((edgesAt H x).card : ℝ) with hd
  have hd0 : ∀ x, 0 ≤ d x := fun x => Nat.cast_nonneg _
  have hdn : ∀ x, d x ≤ K * n := deg_le hr hU hK
  have e1 : ((r : ℝ) - 2) * ∑ x, d x * ∑ y, W x y ^ 2 =
      ∑ c, ∑ p ∈ flags H c, d p.2 * half W c p p.2 := by
    have h1 := flag_sum hU fun x y => d x * W x y
    have h2 : ∀ x, ∑ y, pdeg H x y * (d x * W x y) = d x * ∑ y, W x y ^ 2 := by
      intro x
      rw [hi, mul_sum]
      exact sum_congr rfl fun y _ => by ring
    simp only [h2] at h1
    rw [← h1]
    refine sum_congr rfl fun c _ => sum_congr rfl fun p _ => ?_
    rw [half, half, mul_sum]
  have hW2 : ∀ x, ∑ y, W x y ^ 2 ≤ n * K ^ 2 := by
    intro x
    have h1 : 2 * ∑ y, pdeg H x y * W x y ≤ ∑ y, pdeg H x y ^ 2 + ∑ y, W x y ^ 2 := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun y _ => by nlinarith [sq_nonneg (pdeg H x y - W x y)]
    have h2 : ∑ y, pdeg H x y ^ 2 ≤ ∑ _y : Fin n, K ^ 2 :=
      sum_le_sum fun y _ => pow_le_pow_left₀ (pdeg_nonneg x y) (hK x y) 2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have := hi x
    linarith
  have hPhi : ∑ c, ∑ p ∈ flags H c, half W c p p.2 ^ 2 ≤ (r : ℝ) ^ 2 * K ^ 3 * (n : ℝ) ^ 2 := by
    have h1 : ∑ c, ∑ p ∈ flags H c, half W c p p.2 ^ 2 ≤
        ∑ c, ∑ p ∈ flags H c, r * half (fun x y => W x y ^ 2) c p p.2 := by
      refine sum_le_sum fun c _ => sum_le_sum fun p hp => ?_
      have h2 := sq_sum_le_card_mul_sum_sq (s := (p.1.erase c).erase p.2)
        (f := fun y => W p.2 y)
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun y _ => sq_nonneg _))
      have h3 := card_edge_erase hU (mem_sigma.mp hp).1
      have h4 := card_le_card (erase_subset p.2 (p.1.erase c))
      exact_mod_cast (show ((p.1.erase c).erase p.2).card ≤ r by omega)
    refine h1.trans ?_
    simp only [← mul_sum]
    rw [flag_sum hU]
    have h5 : ∑ x, ∑ y, pdeg H x y * W x y ^ 2 ≤ K * (n * (n * K ^ 2)) := by
      calc ∑ x, ∑ y, pdeg H x y * W x y ^ 2 ≤ ∑ x, ∑ y, K * W x y ^ 2 :=
            sum_le_sum fun x _ => sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_right (hK x y) (sq_nonneg _)
        _ = K * ∑ x, ∑ y, W x y ^ 2 := by simp only [mul_sum]
        _ ≤ K * ∑ _x : Fin n, (n * K ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hW2 x) hK0
        _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h6 : 0 ≤ K * (n * (n * K ^ 2)) := by positivity
    have h7 : ((r : ℝ) - 2) * ∑ x, ∑ y, pdeg H x y * W x y ^ 2 ≤ r * (K * (n * (n * K ^ 2))) :=
      (mul_le_mul_of_nonneg_left h5 (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith) h6)
    refine (mul_le_mul_of_nonneg_left h7 (by linarith)).trans (le_of_eq ?_)
    ring
  have hpt : ∀ c, ∀ p ∈ flags H c, d p.2 * half W c p p.2 ≤ t * d p.2 +
      K * n * ((if t < half W c p p.2 then 1 / τ else 0) + τ * half W c p p.2 ^ 2) := by
    intro c p _
    have hKn : 0 ≤ K * n := by positivity
    have h1 := hd0 p.2
    have h2 := hdn p.2
    split_ifs with hc
    · have h3 : 0 ≤ half W c p p.2 := ht.trans hc.le
      have h4 : half W c p p.2 ≤ 1 / τ + τ * half W c p p.2 ^ 2 := by
        rw [← sub_nonneg]
        have h5 : 1 / τ + τ * half W c p p.2 ^ 2 - half W c p p.2 =
            ((τ * half W c p p.2 - 1) ^ 2 + τ * half W c p p.2) / τ := by
          field_simp
          ring
        rw [h5]
        positivity
      have h7 := mul_nonneg ht h1
      calc d p.2 * half W c p p.2 ≤ K * n * half W c p p.2 := by gcongr
        _ ≤ K * n * (1 / τ + τ * half W c p p.2 ^ 2) := by gcongr
        _ ≤ _ := by linarith
    · have h3 := mul_le_mul_of_nonneg_left (not_lt.mp hc) h1
      have h4 : 0 ≤ K * n * (0 + τ * half W c p p.2 ^ 2) := by positivity
      linarith
  have hsum := sum_le_sum fun c (_ : c ∈ univ) => sum_le_sum (hpt c)
  have e2 : ∑ c, ∑ p ∈ flags H c, t * d p.2 = t * ((r : ℝ) - 1) * ∑ x, d x ^ 2 := by
    have h1 : ∀ c, ∑ p ∈ flags H c, t * d p.2 = ∑ x, t * (pdeg H x c * d x) := by
      intro c
      rw [sum_flags c fun x => t * d x]
      exact sum_congr rfl fun x _ => by rw [pdeg_comm c x]; ring
    rw [sum_congr rfl fun c _ => h1 c, sum_comm, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum, ← sum_mul, sum_pdeg hU]
    simp only [hd]
    ring
  have e3 : ∑ c, ∑ p ∈ flags H c, (if t < half W c p p.2 then 1 / τ else 0) =
      (∑ c, ((bad H W t c).card : ℝ)) * (1 / τ) := by
    rw [sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  simp only [sum_add_distrib, ← mul_sum] at hsum e2
  rw [e1]
  refine hsum.trans ?_
  rw [e2, e3]
  have h8 : (∑ c, ((bad H W t c).card : ℝ)) * (1 / τ) ≤ τ * (n : ℝ) ^ 2 := by
    rw [mul_one_div, div_le_iff₀ hτ]
    refine hb.trans (le_of_eq ?_)
    ring
  have h9 := mul_le_mul_of_nonneg_left hPhi hτ.le
  have h10 : 0 ≤ K * n := by positivity
  have h11 := mul_le_mul_of_nonneg_left (add_le_add h8 h9) h10
  nlinarith

theorem sum_edges_const (φ : Fin n → ℝ) :
    ∑ e ∈ H, ∑ x ∈ e, φ x = ∑ x, ((edgesAt H x).card : ℝ) * φ x := by
  rw [sum_edges]
  exact sum_congr rfl fun x _ => by rw [sum_const, nsmul_eq_mul]

theorem quad_nonneg {W : Fin n → Fin n → ℝ} (hs : ∀ x y, W x y = W y x) (L : ℝ) :
    0 ≤ ∑ x, ((edgesAt H x).card : ℝ) * ∑ y, W x y ^ 2 +
      ∑ x, ∑ y, ∑ z, pdeg H x y * W y z * W z x -
      2 * L * ∑ x, ((edgesAt H x).card : ℝ) * ∑ y, W x y + L ^ 2 * H.card * n := by
  have e1 : ∀ e ∈ H, ∑ z, (∑ x ∈ e, W x z - L) ^ 2 =
      ∑ x ∈ e, ∑ z, W x z ^ 2 + ∑ x ∈ e, ∑ y ∈ e.erase x, ∑ z, W y z * W z x -
        2 * L * ∑ x ∈ e, ∑ z, W x z + L ^ 2 * n := by
    intro e _
    have h1 : ∀ z, (∑ x ∈ e, W x z - L) ^ 2 =
        ∑ x ∈ e, W x z ^ 2 + ∑ x ∈ e, ∑ y ∈ e.erase x, W y z * W z x -
          2 * L * ∑ x ∈ e, W x z + L ^ 2 := by
      intro z
      have h2 : (∑ x ∈ e, W x z) ^ 2 =
          ∑ x ∈ e, W x z ^ 2 + ∑ x ∈ e, ∑ y ∈ e.erase x, W y z * W z x := by
        rw [pow_two, sum_mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun x hx => ?_
        rw [← add_sum_erase _ _ hx, pow_two]
        congr 1
        exact sum_congr rfl fun y _ => by rw [hs z x]; ring
      rw [← h2]
      ring
    rw [sum_congr rfl fun z _ => h1 z, sum_add_distrib, sum_sub_distrib, sum_add_distrib]
    congr 1
    · congr 1
      · congr 1
        · exact sum_comm
        · rw [sum_comm]
          exact sum_congr rfl fun x _ => sum_comm
      · rw [← mul_sum, sum_comm]
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have h3 : 0 ≤ ∑ e ∈ H, ∑ z, (∑ x ∈ e, W x z - L) ^ 2 :=
    sum_nonneg fun e _ => sum_nonneg fun z _ => sq_nonneg _
  rw [sum_congr rfl e1, sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_edges_const, sum_edges_const, sum_const, nsmul_eq_mul, sum_edges] at h3
  have e2 : ∑ x, ∑ y, ∑ z, pdeg H x y * W y z * W z x =
      ∑ x, ∑ e ∈ edgesAt H x, ∑ y ∈ e.erase x, ∑ z, W y z * W z x := by
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_pdeg_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun z _ => by ring
  rw [e2]
  linarith

theorem deg_sq_le (hr : 3 ≤ r) (hU : IsUniformFamily H r) (hK : ∀ x y, pdeg H x y ≤ K) :
    ∑ x, ((edgesAt H x).card : ℝ) ^ 2 ≤ K ^ 2 * (n : ℝ) ^ 3 := by
  have h1 : ∑ x, ((edgesAt H x).card : ℝ) ^ 2 ≤ ∑ _x : Fin n, (K * n) ^ 2 :=
    sum_le_sum fun x _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (deg_le hr hU hK x) 2
  refine h1.trans (le_of_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem deg_form_ge (hr : 3 ≤ r) (hU : IsUniformFamily H r) (hK0 : 0 ≤ K)
    (hK : ∀ x y, pdeg H x y ≤ K) {W : Fin n → Fin n → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hiii : ∀ u v : Fin n → ℝ, |∑ x, ∑ y, u x * (pdeg H x y - W x y) * v y| ≤
      η * n * (√(∑ x, u x ^ 2) * √(∑ y, v y ^ 2))) :
    ((r : ℝ) - 1) * ∑ x, ((edgesAt H x).card : ℝ) ^ 2 - η * K * (n : ℝ) ^ 3 ≤
      ∑ x, ((edgesAt H x).card : ℝ) * ∑ y, W x y := by
  have h5 := (abs_le.mp (hiii (fun x => ((edgesAt H x).card : ℝ)) fun _ => 1)).2
  have e1 : ∑ x, ∑ y, ((edgesAt H x).card : ℝ) * (pdeg H x y - W x y) * 1 =
      ((r : ℝ) - 1) * ∑ x, ((edgesAt H x).card : ℝ) ^ 2 -
        ∑ x, ((edgesAt H x).card : ℝ) * ∑ y, W x y := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_one]
    rw [← mul_sum, sum_sub_distrib, sum_pdeg hU]
    ring
  rw [e1] at h5
  have h6 : √(∑ x, ((edgesAt H x).card : ℝ) ^ 2) * √(∑ _y : Fin n, (1 : ℝ) ^ 2) ≤
      K * (n : ℝ) ^ 2 := by
    rw [← Real.sqrt_mul (sum_nonneg fun x _ => sq_nonneg _)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    simp only [one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    refine (mul_le_mul_of_nonneg_right (deg_sq_le hr hU hK) (Nat.cast_nonneg n)).trans
      (le_of_eq ?_)
    ring
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ η * (n : ℝ) by positivity)
  have h8 : η * n * (K * (n : ℝ) ^ 2) = η * K * (n : ℝ) ^ 3 := by ring
  linarith

theorem master_arith {a q K L δ σ D X Y Z T P N E C : ℝ} (ha : 3 ≤ a) (hK : 0 ≤ K)
    (hL0 : 0 ≤ L) (hδ : 0 ≤ δ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hD0 : 0 ≤ D) (hN : 0 ≤ N)
    (hE : 0 ≤ E) (hL : 2 * (a - 1) * (a - 2) * L = q * (3 * a - 5))
    (h1 : 0 ≤ X + Y - 2 * L * Z + P) (h2 : Y ≤ T + σ ^ 2 * K ^ 2 * N) (h3 : T ≤ q * D + C)
    (h4 : (a - 2) * X ≤ (q / 2 + δ) * (a - 1) * D + E * N)
    (h5 : (a - 1) * D - σ ^ 2 * K * N ≤ Z) (h6 : D ≤ K ^ 2 * N) :
    (a - 1) * L * D ≤ P + (2 * δ * K ^ 2 + E + σ * (K ^ 2 + 2 * L * K)) * N + C := by
  have hX1 : X ≤ ((a - 1) * L - q) * D + 2 * δ * D + E * N := by
    refine le_of_mul_le_mul_left (h4.trans ?_) (show 0 < a - 2 by linarith)
    have e1 : (a - 2) * (((a - 1) * L - q) * D) = q / 2 * (a - 1) * D := by
      linear_combination D / 2 * hL
    have h8 := mul_nonneg (mul_nonneg hδ hD0) (show 0 ≤ a - 3 by linarith)
    have h9 := mul_nonneg (mul_nonneg hE hN) (show 0 ≤ a - 3 by linarith)
    linarith
  have h10 : σ ^ 2 ≤ σ := by nlinarith
  have h11 := mul_le_mul_of_nonneg_right h10 (show 0 ≤ K ^ 2 * N by positivity)
  have h12 := mul_le_mul_of_nonneg_right h10 (show 0 ≤ 2 * L * K * N by positivity)
  have h13 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * L by linarith)
  have h14 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * δ by linarith)
  linarith

theorem master (hr : 3 ≤ r) (hU : IsUniformFamily H r) (hK0 : 0 ≤ K)
    (hK : ∀ x y, pdeg H x y ≤ K)
    (hC : ∀ c f g, f ∈ edgesAt H c → g ∈ edgesAt H c →
      cross H c f g ≤ q + (r : ℝ) ^ 2 * K * (clash H c f g + clash H c g f))
    {W : Fin n → Fin n → ℝ} {δ σ τ L : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hτ : 0 < τ) (hL0 : 0 ≤ L)
    (hL : 2 * ((r : ℝ) - 1) * (r - 2) * L = q * (3 * r - 5))
    (hs : ∀ x y, W x y = W y x)
    (hi : ∀ x, ∑ y, W x y ^ 2 = ∑ y, pdeg H x y * W x y)
    (hii : ∑ x, ∑ y, ∑ z, pdeg H x y * W y z * W z x ≤
      ∑ x, ∑ y, ∑ z, pdeg H x y * pdeg H y z * pdeg H z x + σ ^ 2 * K ^ 2 * (n : ℝ) ^ 3)
    (hiii : ∀ u v : Fin n → ℝ, |∑ x, ∑ y, u x * (pdeg H x y - W x y) * v y| ≤
      σ ^ 2 * n * (√(∑ x, u x ^ 2) * √(∑ y, v y ^ 2)))
    (hb : ∑ c, ((bad H W (q / 2 + δ) c).card : ℝ) ≤ τ ^ 2 * (n : ℝ) ^ 2) :
    ((r : ℝ) - 1) * L * ∑ x, ((edgesAt H x).card : ℝ) ^ 2 ≤ L ^ 2 * H.card * n +
      (2 * δ * K ^ 2 + K * τ * ((r : ℝ) ^ 2 * K ^ 3 + 1) + σ * (K ^ 2 + 2 * L * K)) *
        (n : ℝ) ^ 3 + 2 * (r : ℝ) ^ 5 * K ^ 4 * (n : ℝ) ^ 2 :=
  master_arith (by exact_mod_cast hr) hK0 hL0 hδ hσ0 hσ1 (sum_nonneg fun x _ => sq_nonneg _)
    (by positivity) (by positivity) hL (quad_nonneg hs L) hii (trace_le hr hU hK0 hK hC)
    (weighted_le hr hU hK0 hK hi (add_nonneg (by linarith : 0 ≤ q / 2) hδ) hτ hb)
    (deg_form_ge hr hU hK0 hK (sq_nonneg σ) hiii) (deg_sq_le hr hU hK)

theorem final_arith {b L ε e D m N a : ℝ} (hb : 3 ≤ b) (hL0 : 0 < L) (hε : 0 < ε) (ha0 : 0 < a)
    (hN : 0 < N) (he : e = L * ε ^ 2) (haL : b ^ 2 * (b - 1) * a = L)
    (hcs : (b * m) ^ 2 ≤ N * D) (herr : (b - 1) * L * D ≤ L ^ 2 * m * N + e * N ^ 3) :
    m ≤ (a + ε) * N ^ 2 := by
  by_contra hlt
  rw [not_le] at hlt
  have hb1 : 0 < b - 1 := by linarith
  have h1 : (b - 1) * L * (b * m) ^ 2 ≤ L ^ 2 * m * N ^ 2 + e * N ^ 4 := by
    have h2 := mul_le_mul_of_nonneg_left hcs (show 0 ≤ (b - 1) * L by positivity)
    have h3 := mul_le_mul_of_nonneg_left herr hN.le
    linarith
  have h4 : (b - 1) * b ^ 2 * (L * (m * (m - a * N ^ 2))) ≤ e * N ^ 4 := by
    have h2 : L ^ 2 * m * N ^ 2 = L * (b ^ 2 * (b - 1) * a) * m * N ^ 2 := by
      rw [haL]
      ring
    rw [h2] at h1
    linarith
  have h5 : ε * N ^ 2 < m - a * N ^ 2 := by linarith
  have hN2 : 0 < a * N ^ 2 := by positivity
  have h6 : ε * N ^ 2 < m := by linarith
  have hN3 : 0 < ε * N ^ 2 := by positivity
  have h7 : (ε * N ^ 2) * (ε * N ^ 2) < m * (m - a * N ^ 2) :=
    mul_lt_mul'' h6 h5 hN3.le hN3.le
  have h8 : 1 ≤ (b - 1) * b ^ 2 := by nlinarith
  have h9 : 0 < m * (m - a * N ^ 2) := (mul_pos hN3 hN3).trans h7
  have h10 := le_mul_of_one_le_left (mul_pos hL0 h9).le h8
  have h11 := mul_lt_mul_of_pos_left h7 hL0
  have h12 : e * N ^ 4 = L * ((ε * N ^ 2) * (ε * N ^ 2)) := by
    rw [he]
    ring
  linarith

theorem exists_small (a : ℝ) {b : ℝ} (hb : 0 < b) : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ a * s ≤ b := by
  have ha : 0 < |a| + 1 := by positivity
  refine ⟨min (1 / 2) (b / (|a| + 1)), by positivity, (min_le_left _ _).trans_lt (by norm_num),
    ?_⟩
  have h1 : 0 < min (1 / 2) (b / (|a| + 1)) := by positivity
  calc a * min (1 / 2) (b / (|a| + 1)) ≤ (|a| + 1) * (b / (|a| + 1)) :=
        mul_le_mul (by linarith [le_abs_self a]) (min_le_right _ _) h1.le ha.le
    _ = b := by field_simp

theorem eventually_card_le_of_not_hasSparseConfiguration
    (r k : ℕ) (hr : 3 ≤ r) (hk : 4 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ H : Finset (Finset (Fin n)),
      IsUniformFamily H r → ¬ HasSparseConfiguration H r k →
      (H.card : ℝ) ≤
        (((k : ℝ) - 3) * (3 * (r : ℝ) - 5) /
            (2 * (r : ℝ) ^ 2 * ((r : ℝ) - 1) ^ 2 * ((r : ℝ) - 2)) + ε) * (n : ℝ) ^ 2 := by
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  set K : ℝ := (k : ℝ) - 1 with hKdef
  set q : ℝ := (k : ℝ) - 3 with hqdef
  have hK0 : 0 < K := by linarith
  have hq0 : 0 < q := by linarith
  have ha1 : (0 : ℝ) < r - 1 := by linarith
  have ha2 : (0 : ℝ) < r - 2 := by linarith
  have ha3 : (0 : ℝ) < 3 * r - 5 := by linarith
  have hr0 : (0 : ℝ) < r := by linarith
  set L : ℝ := q * (3 * r - 5) / (2 * (r - 1) * (r - 2)) with hLdef
  have hL0 : 0 < L := by positivity
  have hL : 2 * ((r : ℝ) - 1) * (r - 2) * L = q * (3 * r - 5) := by
    rw [hLdef]
    field_simp
  set e : ℝ := L * ε ^ 2 with hedef
  have he : 0 < e := by positivity
  obtain ⟨δ, hδ0, -, hδ⟩ := exists_small (2 * K ^ 2) (show 0 < e / 4 by positivity)
  obtain ⟨τ, hτ0, -, hτ⟩ := exists_small (K * ((r : ℝ) ^ 2 * K ^ 3 + 1))
    (show 0 < e / 4 by positivity)
  obtain ⟨σ₁, hσ10, hσ11, hσ1⟩ := exists_small (K ^ 2 + 2 * L * K) (show 0 < e / 4 by positivity)
  obtain ⟨σ₂, hσ20, hσ21, hσ2⟩ := exists_small (6 * r * K ^ 2) (show 0 < δ * τ ^ 4 by positivity)
  set σ : ℝ := min σ₁ σ₂ with hσdef
  have hσ0 : 0 < σ := lt_min hσ10 hσ20
  have hσlt : σ < 1 := (min_le_left _ _).trans_lt hσ11
  have hσa : (K ^ 2 + 2 * L * K) * σ ≤ e / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans hσ1
  have hσb : (6 * r * K ^ 2) * σ ≤ δ * τ ^ 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans hσ2
  obtain ⟨M₀, hM₀⟩ := spectral_decomposition K (σ ^ 2) (by positivity) (by nlinarith)
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (2 * (r : ℝ) ^ 6 * K ^ 4 * M₀ / (δ * τ ^ 4))
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (2 * (r : ℝ) ^ 5 * K ^ 4 / (e / 4))
  refine ⟨max (max n₁ n₂) 1, fun n hn H hU hN => ?_⟩
  have hnn : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hn1 : 2 * (r : ℝ) ^ 6 * K ^ 4 * M₀ ≤ δ * τ ^ 4 * n := by
    have h1 : (n₁ : ℝ) ≤ n := by
      exact_mod_cast ((le_max_left _ _).trans (le_max_left _ _)).trans hn
    have h2 := (div_le_iff₀ (by positivity)).mp (hn₁.trans h1)
    linarith
  have hn2 : 2 * (r : ℝ) ^ 5 * K ^ 4 ≤ e / 4 * n := by
    have h1 : (n₂ : ℝ) ≤ n := by
      exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hn
    have h2 := (div_le_iff₀ (by positivity)).mp (hn₂.trans h1)
    linarith
  have hK := pdeg_le hk hU hN
  have hC : ∀ c f g, f ∈ edgesAt H c → g ∈ edgesAt H c →
      cross H c f g ≤ q + (r : ℝ) ^ 2 * K * (clash H c f g + clash H c g f) :=
    fun c f g hf hg => cross_le hr hk hU hN hf hg
  obtain ⟨W, E₁, E₂, M, g, hM, hMM, hs, hi, hii, hiii, hdec, hE1, hE2, hW⟩ :=
    hM₀ n (pdeg H) pdeg_comm pdeg_nonneg hK
  have hbad := bad_le hr hU hK0.le hK hC hM g hδ0 hσ0.le hσlt.le hdec hE2 hE1 hW
  have hb : ∑ c, ((bad H W (q / 2 + δ) c).card : ℝ) ≤ τ ^ 2 * (n : ℝ) ^ 2 := by
    refine (pow_le_pow_iff_left₀ (sum_nonneg fun c _ => Nat.cast_nonneg _) (by positivity)
      two_ne_zero).mp ?_
    refine le_of_mul_le_mul_left (hbad.trans ?_) (show 0 < 2 * δ by positivity)
    have h1 : (M : ℝ) ≤ M₀ := by exact_mod_cast hMM
    have h2 : 2 * (r : ℝ) ^ 6 * K ^ 4 * M ≤ 2 * (r : ℝ) ^ 6 * K ^ 4 * M₀ := by gcongr
    have h3 : 6 * r * K ^ 2 * σ * n ≤ δ * τ ^ 4 * n := by gcongr
    refine (mul_le_mul_of_nonneg_left (add_le_add (h2.trans hn1) h3)
      (show 0 ≤ (n : ℝ) ^ 3 by positivity)).trans (le_of_eq ?_)
    ring
  have hmain := master hr hU hK0.le hK hC hq0.le hδ0.le hσ0.le hσlt.le hτ0 hL0.le hL hs hi hii
    hiii hb
  have hdeg : (∑ x, ((edgesAt H x).card : ℝ)) = r * H.card := by
    have h1 := sum_edges_const (H := H) fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at h1
    rw [← h1, sum_congr rfl fun f hf => by rw [hU f hf], sum_const, nsmul_eq_mul, mul_comm]
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun x => ((edgesAt H x).card : ℝ))
  rw [hdeg, card_univ, Fintype.card_fin] at hcs
  set D := ∑ x, ((edgesAt H x).card : ℝ) ^ 2 with hD
  set m : ℝ := (H.card : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set a : ℝ := q * (3 * r - 5) / (2 * (r : ℝ) ^ 2 * (r - 1) ^ 2 * (r - 2)) with hadef
  have ha0 : 0 < a := by positivity
  have haL : (r : ℝ) ^ 2 * (r - 1) * a = L := by
    rw [hadef, hLdef]
    field_simp
  have herr : (r - 1) * L * D ≤ L ^ 2 * m * n + e * (n : ℝ) ^ 3 := by
    refine hmain.trans ?_
    have h1 : 2 * δ * K ^ 2 + K * τ * ((r : ℝ) ^ 2 * K ^ 3 + 1) + σ * (K ^ 2 + 2 * L * K) ≤
        3 * (e / 4) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (n : ℝ) ^ 3 by positivity)
    have h3 := mul_le_mul_of_nonneg_right hn2 (show 0 ≤ (n : ℝ) ^ 2 by positivity)
    linarith
  exact final_arith hr3 hL0 hε ha0 (by linarith) hedef haL hcs herr

end Erdos1178.FixedSizeDensity
