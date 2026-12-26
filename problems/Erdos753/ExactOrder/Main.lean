import Mathlib

namespace Erdos753.ExactOrder

open Finset SimpleGraph

universe u

def IsKChoosable {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v

noncomputable def listChromaticNumber {V : Type u} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsKChoosable G k}

def Listable {V : Type u} (G : SimpleGraph V) (x : ℝ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, x ≤ ((L v).card : ℝ)) → ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v

def IsDecomposition {V : Type u} {k : ℕ} (F : Fin k → SimpleGraph V) : Prop :=
  ∀ u v, u ≠ v → ∃! j, (F j).Adj u v

theorem Listable.number_le {V : Type u} {G : SimpleGraph V} {x : ℝ} {k : ℕ}
    (h : Listable G x) (hk : x ≤ k) : listChromaticNumber G ≤ k :=
  Nat.sInf_le fun L hL => h L fun v => by rw [hL v]; exact hk

theorem Listable.comap {V W : Type u} {G : SimpleGraph V} {x : ℝ} (h : Listable G x)
    (f : W ↪ V) : Listable (G.comap f) x := by
  intro L hL
  obtain ⟨C, hC⟩ := h (Function.extend f L fun _ => range ⌈x⌉₊) (by
    intro v
    by_cases hv : ∃ w, f w = v
    · obtain ⟨w, rfl⟩ := hv
      rw [f.injective.extend_apply]
      exact hL w
    · rw [Function.extend_apply' _ _ _ hv, card_range]
      exact Nat.le_ceil x)
  refine ⟨Coloring.mk (fun w => C (f w)) fun hab => C.valid hab, fun w => ?_⟩
  have := hC (f w)
  rw [f.injective.extend_apply] at this
  exact this

theorem isKChoosable_card {V : Type u} [Fintype V] (G : SimpleGraph V) :
    IsKChoosable G (Fintype.card V) := by
  classical
  intro L hL
  obtain ⟨f, hf, hfL⟩ := (all_card_le_biUnion_card_iff_exists_injective L).1 (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp
    · calc #s ≤ Fintype.card V := card_le_univ s
        _ = #(L v) := (hL v).symm
        _ ≤ _ := card_le_card (subset_biUnion_of_mem L hv))
  exact ⟨Coloring.mk f fun hab => hf.ne hab.ne, hfL⟩

theorem colorable_number {V : Type u} [Fintype V] (G : SimpleGraph V) :
    G.Colorable (listChromaticNumber G) := by
  have h : IsKChoosable G (listChromaticNumber G) :=
    Nat.sInf_mem (s := {k : ℕ | IsKChoosable G k}) ⟨_, isKChoosable_card G⟩
  obtain ⟨C, hC⟩ := h (fun _ => range (listChromaticNumber G)) fun _ => card_range _
  exact (colorable_iff_exists_bdd_nat_coloring _).2 ⟨C, fun v => mem_range.1 (hC v)⟩

theorem sum_weight_le (S L : Finset ℕ) (hL : L ⊆ S) (t : ℝ) :
    ∑ T ∈ S.powerset, Real.exp (t * (#L - 2 * #(L ∩ T))) ≤
      2 ^ #S * Real.exp (t ^ 2 / 2 * #L) := by
  classical
  have h1 : ∀ T ∈ S.powerset, Real.exp (t * (#L - 2 * #(L ∩ T))) =
      (∏ c ∈ T, Real.exp (if c ∈ L then -t else 0)) *
        ∏ c ∈ S \ T, Real.exp (if c ∈ L then t else 0) := by
    intro T hT
    have hc : #L = #(L ∩ T) + #((S \ T) ∩ L) := by
      have : (S \ T) ∩ L = L \ T := by
        ext c
        simp only [mem_inter, mem_sdiff]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hL h.1, h.2⟩, h.1⟩⟩
      rw [this, card_inter_add_card_sdiff]
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, sum_ite_mem, sum_ite_mem, sum_const,
      sum_const, nsmul_eq_mul, nsmul_eq_mul, inter_comm T L]
    congr 1
    have hc' : (#L : ℝ) = #(L ∩ T) + #((S \ T) ∩ L) := by exact_mod_cast hc
    rw [hc']
    ring
  rw [sum_congr rfl h1, ← prod_add]
  calc _ ≤ ∏ c ∈ S, 2 * Real.exp (if c ∈ L then t ^ 2 / 2 else 0) := by
        refine prod_le_prod₀ (fun c _ => by positivity) fun c _ => ?_
        split_ifs
        · have := Real.cosh_le_exp_half_sq t
          rw [Real.cosh_eq] at this
          linarith
        · norm_num
    _ = _ := by
        rw [prod_mul_distrib, prod_const, ← Real.exp_sum, sum_ite_mem, sum_const, nsmul_eq_mul,
          inter_eq_right.2 hL, mul_comm (#L : ℝ)]

theorem card_bad_le (S L : Finset ℕ) (hL : L ⊆ S) {x K : ℝ} (hx : 0 ≤ x) (hK : 2 * x < K)
    (hc : K ≤ #L) :
    (#{T ∈ S.powerset | (#(L ∩ T) : ℝ) < x} : ℝ) ≤
      2 ^ #S * Real.exp (-((K - 2 * x) ^ 2 / (2 * K))) := by
  have hK0 : 0 < K := by linarith
  set t := (K - 2 * x) / K with ht
  have ht0 : 0 < t := div_pos (by linarith) hK0
  have ht1 : t ≤ 1 := (div_le_one hK0).2 (by linarith)
  have htK : t * K = K - 2 * x := div_mul_cancel₀ _ hK0.ne'
  have hq : (K - 2 * x) ^ 2 / (2 * K) = t ^ 2 * K / 2 := by
    rw [← htK]
    field_simp
  have h1 : (#{T ∈ S.powerset | (#(L ∩ T) : ℝ) < x} : ℝ) * Real.exp (t * (#L - 2 * x)) ≤
      2 ^ #S * Real.exp (t ^ 2 / 2 * #L) := by
    refine le_trans ?_ (sum_weight_le S L hL t)
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum fun T hT => ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le)
    have := (mem_filter.1 hT).2
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) ht0.le)
  rw [← le_div_iff₀ (Real.exp_pos _), mul_div_assoc, ← Real.exp_sub] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  rw [hq]
  have h2 : 0 ≤ t * (#L - K) * (1 - t / 2) :=
    mul_nonneg (mul_nonneg ht0.le (by linarith)) (by linarith)
  have h3 : 2 * x = K - t * K := by linarith
  rw [h3]
  nlinarith [h2]

theorem exists_split {ι : Type u} [Fintype ι] (L : ι → Finset ℕ) (e : ι → Bool) {x K : ℝ}
    (hx : 0 ≤ x) (hK : 2 * x < K) (hL : ∀ i, K ≤ #(L i))
    (hN : Fintype.card ι * Real.exp (-((K - 2 * x) ^ 2 / (2 * K))) < 1) :
    ∃ T : Finset ℕ, ∀ i, x ≤ (#(if e i then L i ∩ T else L i \ T) : ℝ) := by
  classical
  set q := Real.exp (-((K - 2 * x) ^ 2 / (2 * K))) with hq
  set S := univ.biUnion L with hS
  have hLS : ∀ i, L i ⊆ S := fun i => subset_biUnion_of_mem L (mem_univ i)
  let B : ι → Finset (Finset ℕ) := fun i =>
    {T ∈ S.powerset | (#(if e i then L i ∩ T else L i \ T) : ℝ) < x}
  have hB : ∀ i, (#(B i) : ℝ) ≤ 2 ^ #S * q := by
    intro i
    refine le_trans ?_ (card_bad_le S (L i) (hLS i) hx hK (hL i))
    rw [Nat.cast_le]
    by_cases he : e i
    · simp [B, he]
    · refine card_le_card_of_injOn (fun T => S \ T) ?_ ?_
      · intro T hT
        simp only [B, he, Bool.false_eq_true, ite_false, coe_filter, mem_powerset,
          Set.mem_ofPred_eq] at hT ⊢
        refine ⟨sdiff_subset, ?_⟩
        have : L i ∩ (S \ T) = L i \ T := by
          ext c
          simp only [mem_inter, mem_sdiff]
          exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hLS i h.1, h.2⟩⟩
        rw [this]
        exact hT.2
      · intro T hT U hU h
        simp only [B, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hT hU
        have h' : S \ T = S \ U := h
        rw [← Finset.sdiff_sdiff_eq_self hT.1, h', Finset.sdiff_sdiff_eq_self hU.1]
  have hU : #(univ.biUnion B) < #S.powerset := by
    have h1 : (#(univ.biUnion B) : ℝ) ≤ Fintype.card ι * (2 ^ #S * q) := by
      calc (#(univ.biUnion B) : ℝ) ≤ ∑ i, (#(B i) : ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ _i : ι, 2 ^ #S * q := sum_le_sum fun i _ => hB i
        _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]
    have h2 : (Fintype.card ι : ℝ) * (2 ^ #S * q) < 2 ^ #S := by
      have h3 : (0 : ℝ) < 2 ^ #S := by positivity
      nlinarith
    rw [card_powerset]
    exact_mod_cast h1.trans_lt h2
  obtain ⟨T, hT, hTB⟩ := exists_mem_notMem_of_card_lt_card hU
  refine ⟨T, fun i => ?_⟩
  by_contra hlt
  exact hTB (mem_biUnion.2 ⟨i, mem_univ i, mem_filter.2 ⟨hT, not_le.1 hlt⟩⟩)

def double {V : Type u} {k : ℕ} (F : Fin k → SimpleGraph V) (r j : Fin k) :
    SimpleGraph (V × Bool) where
  Adj p q := (p.2 = q.2 ∧ (F j).Adj p.1 q.1) ∨ (p.2 ≠ q.2 ∧ j = r)
  symm := ⟨fun _ _ h => h.imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun h => ⟨h.1.symm, h.2⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2.ne rfl) fun h => h.1 rfl⟩

theorem double_isDecomposition {V : Type u} {k : ℕ} {F : Fin k → SimpleGraph V}
    (hF : IsDecomposition F) (r : Fin k) : IsDecomposition (double F r) := by
  rintro ⟨u, a⟩ ⟨v, b⟩ huv
  by_cases hab : a = b
  · subst hab
    obtain ⟨j, hj, hj'⟩ := hF u v fun h => huv (by rw [h])
    exact ⟨j, Or.inl ⟨rfl, hj⟩, fun i hi => hj' i (hi.elim (fun h => h.2) fun h => absurd rfl h.1)⟩
  · exact ⟨r, Or.inr ⟨hab, rfl⟩, fun i hi => hi.elim (fun h => absurd h.1 hab) fun h => h.2⟩

theorem double_listable_other {V : Type u} {k : ℕ} {F : Fin k → SimpleGraph V} {r j : Fin k}
    {x : ℝ} (hj : j ≠ r) (h : Listable (F j) x) : Listable (double F r j) x := by
  intro L hL
  choose C hC using fun b : Bool => h (fun v => L (v, b)) fun v => hL (v, b)
  refine ⟨Coloring.mk (fun p => C p.2 p.1) ?_, fun p => hC p.2 p.1⟩
  rintro ⟨u, a⟩ ⟨v, b⟩ (⟨hab, huv⟩ | ⟨-, h⟩)
  · obtain rfl : a = b := hab
    exact (C a).valid huv
  · exact absurd h hj

theorem double_listable_self {V : Type u} [Fintype V] {k : ℕ} {F : Fin k → SimpleGraph V}
    {r : Fin k} {x K : ℝ} (h : Listable (F r) x) (hx : 0 ≤ x) (hK : 2 * x < K)
    (hN : 2 * Fintype.card V * Real.exp (-((K - 2 * x) ^ 2 / (2 * K))) < 1) :
    Listable (double F r r) K := by
  intro L hL
  obtain ⟨T, hT⟩ := exists_split L (fun p => p.2) hx hK hL (by
    rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, mul_comm (Fintype.card V : ℝ)]
    exact_mod_cast hN)
  choose C hC using fun b : Bool =>
    h (fun v => if b then L (v, b) ∩ T else L (v, b) \ T) fun v => hT (v, b)
  have hmem : ∀ v b, C b v ∈ L (v, b) ∧ (C b v ∈ T ↔ b = true) := by
    intro v b
    have := hC b v
    cases b <;> simp_all
  refine ⟨Coloring.mk (fun p => C p.2 p.1) ?_, fun p => (hmem p.1 p.2).1⟩
  rintro ⟨u, a⟩ ⟨v, b⟩ (⟨hab, huv⟩ | ⟨hab, -⟩) heq
  · obtain rfl : a = b := hab
    exact (C a).valid huv heq
  · have h1 := (hmem u a).2
    have h2 := (hmem v b).2
    have h3 : C a u = C b v := heq
    rw [h3, h2] at h1
    exact hab (Bool.eq_iff_iff.2 h1.symm)

theorem one_round {V : Type} [Fintype V] {k : ℕ} {F : Fin k → SimpleGraph V}
    (hF : IsDecomposition F) {x K : ℝ} (hx : 0 ≤ x) (hK : 2 * x < K)
    (h : ∀ j, Listable (F j) x)
    (hN : 2 ^ k * Fintype.card V * Real.exp (-((K - 2 * x) ^ 2 / (2 * K))) < 1) :
    ∀ r ≤ k, ∃ (W : Type) (_ : Fintype W) (H : Fin k → SimpleGraph W),
      Fintype.card W = 2 ^ r * Fintype.card V ∧ IsDecomposition H ∧
        ∀ j : Fin k, Listable (H j) (if j.val < r then K else x) := by
  intro r
  induction r with
  | zero => exact fun _ => ⟨V, inferInstance, F, by simp, hF, by simpa using h⟩
  | succ r ih =>
    intro hr
    obtain ⟨W, _, H, hW, hH, hl⟩ := ih (by omega)
    refine ⟨W × Bool, inferInstance, double H ⟨r, hr⟩, ?_, double_isDecomposition hH _, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_bool, hW]
      ring
    · intro j
      by_cases hj : j = ⟨r, hr⟩
      · subst hj
        have h0 := hl ⟨r, hr⟩
        simp only [lt_irrefl, ite_false] at h0
        simp only [Nat.lt_succ_self, ite_true]
        refine double_listable_self h0 hx hK (lt_of_le_of_lt ?_ hN)
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [hW, Nat.cast_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have : (2 : ℝ) ^ (r + 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hr
        push_cast
        rw [pow_succ] at this
        linarith
      · have hne : j.val ≠ r := fun h => hj (Fin.ext h)
        have h0 := double_listable_other hj (hl j)
        have : (j.val < r + 1) = (j.val < r) := propext (by omega)
        rwa [if_congr (iff_of_eq this) rfl rfl]

noncomputable def size (k i : ℕ) : ℝ := (62 * k + 2) * 2 ^ i - (62 * k + 1) * (8 / 5) ^ i

theorem size_nonneg (k i : ℕ) : 0 ≤ size k i := by
  have h : ((8 : ℝ) / 5) ^ i ≤ 2 ^ i := pow_le_pow_left₀ (by norm_num) (by norm_num) i
  have h1 : (0 : ℝ) ≤ (8 / 5) ^ i := by positivity
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold size
  nlinarith

theorem size_gap (k i : ℕ) :
    size k (i + 1) - 2 * size k i = 2 / 5 * (62 * k + 1) * (8 / 5) ^ i := by
  unfold size
  ring

theorem size_cond {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    2 ^ k * ((2 ^ (k * i) : ℕ) : ℝ) *
      Real.exp (-((size k (i + 1) - 2 * size k i) ^ 2 / (2 * size k (i + 1)))) < 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < (8 / 5) ^ i := by positivity
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  have hb : 1 + (i : ℝ) * (7 / 25) ≤ (32 / 25) ^ i := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 7 / 25 by norm_num) i
    norm_num at this ⊢
    linarith
  have hsq : ((8 : ℝ) / 5) ^ i * (8 / 5) ^ i = 2 ^ i * (32 / 25) ^ i := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  have hs : 0 < size k (i + 1) := by
    have := size_gap k i
    have := size_nonneg k i
    have : (0 : ℝ) < 2 / 5 * (62 * k + 1) * (8 / 5) ^ i := by positivity
    linarith
  have hs' : size k (i + 1) ≤ (62 * k + 2) * (2 * 2 ^ i) := by
    have : (0 : ℝ) ≤ (62 * k + 1) * (8 / 5) ^ (i + 1) := by positivity
    unfold size
    rw [pow_succ (2 : ℝ)]
    linarith
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hmain : Real.log 2 * (k * (i + 1)) <
      (size k (i + 1) - 2 * size k i) ^ 2 / (2 * size k (i + 1)) := by
    rw [size_gap, lt_div_iff₀ (by positivity)]
    have hlog := Real.log_two_lt_d9
    have hlog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hki : (0 : ℝ) < k * (i + 1) := by positivity
    calc Real.log 2 * (k * (i + 1)) * (2 * size k (i + 1))
        ≤ Real.log 2 * (k * (i + 1)) * (2 * ((62 * k + 2) * (2 * 2 ^ i))) := by gcongr
      _ < 0.6944 * (k * (i + 1)) * (2 * ((62 * k + 2) * (2 * 2 ^ i))) := by
          gcongr
          linarith
      _ = 4 / 25 * (62 * k * (62 * k + 2)) * (2 ^ i * (7 / 25 * (i + 1))) := by ring
      _ ≤ 4 / 25 * (62 * k + 1) ^ 2 * (2 ^ i * (32 / 25) ^ i) := by
          gcongr
          · nlinarith
          · linarith
      _ = (2 / 5 * (62 * k + 1) * (8 / 5) ^ i) ^ 2 := by rw [← hsq]; ring
  have hexp : 2 ^ k * ((2 ^ (k * i) : ℕ) : ℝ) = Real.exp (Real.log 2 * (k * (i + 1))) := by
    have : Real.log 2 * (k * (i + 1)) = ((k * (i + 1) : ℕ) : ℝ) * Real.log 2 := by
      push_cast
      ring
    rw [this, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    push_cast
    rw [mul_add, mul_one, pow_add]
    ring
  rw [hexp, ← Real.exp_add, Real.exp_lt_one_iff]
  linarith

theorem build {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (F : Fin k → SimpleGraph V),
      Fintype.card V = 2 ^ (k * i) ∧ IsDecomposition F ∧ ∀ j, Listable (F j) (size k i) := by
  induction i with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => ⊥, by simp, fun u v h => absurd rfl h, fun j L hL => ?_⟩
    have h : ∀ v, (L v).Nonempty := by
      intro v
      have := hL v
      unfold size at this
      rw [← card_pos]
      have h1 : (1 : ℝ) ≤ #(L v) := by
        rw [pow_zero, pow_zero] at this
        linarith
      exact_mod_cast h1
    choose f hf using h
    exact ⟨Coloring.mk f fun hab => absurd hab (by simp), hf⟩
  | succ i ih =>
    obtain ⟨V, _, F, hV, hF, hl⟩ := ih
    have hgap := size_gap k i
    have hpos : (0 : ℝ) < 2 / 5 * (62 * k + 1) * (8 / 5) ^ i := by positivity
    obtain ⟨W, hW, H, hc, hH, hl'⟩ := one_round hF (size_nonneg k i) (K := size k (i + 1))
      (by linarith) hl (by rw [hV]; exact size_cond hk i) k le_rfl
    refine ⟨W, hW, H, ?_, hH, fun j => by simpa using hl' j⟩
    rw [hc, hV]
    ring

theorem exists_decomposition {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ F : Fin k → SimpleGraph (Fin n), IsDecomposition F ∧
      ∑ j, (listChromaticNumber (F j) : ℝ) ≤ 128 * k ^ 2 * (n : ℝ) ^ (1 / k : ℝ) := by
  have hb : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  obtain ⟨i, hi, hi'⟩ : ∃ i, n ≤ 2 ^ (k * i) ∧ 2 ^ (k * i) ≤ 2 ^ k * n := by
    refine ⟨Nat.clog (2 ^ k) n, by rw [pow_mul]; exact Nat.le_pow_clog hb n, ?_⟩
    rcases hn.eq_or_lt with rfl | h1
    · simpa using hb.le
    · have h2 := Nat.pow_pred_clog_lt_self hb h1
      have h3 : 0 < Nat.clog (2 ^ k) n := Nat.clog_pos hb h1
      rw [pow_mul]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h3.ne'
      rw [hm] at h2 ⊢
      rw [Nat.pred_succ] at h2
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ h2.le
  obtain ⟨V, _, F, hV, hF, hl⟩ := build hk i
  obtain ⟨f⟩ : Nonempty (Fin n ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by rw [hV, Fintype.card_fin]; exact hi)
  refine ⟨fun j => (F j).comap f, fun u v huv => hF (f u) (f v) (f.injective.ne huv), ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set y := (n : ℝ) ^ (1 / k : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  have hyk : y ^ k = n := by
    rw [hy, one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (by omega)]
  have h2i : (2 : ℝ) ^ i ≤ 2 * y := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show k ≠ 0 by omega)).1 ?_
    rw [mul_pow, hyk, ← pow_mul, mul_comm i k]
    exact_mod_cast hi'
  have hone : ∀ j, (listChromaticNumber ((F j).comap f) : ℝ) ≤ (62 * k + 2) * 2 ^ i := by
    intro j
    have h1 := ((hl j).comap f).number_le (Nat.le_ceil _)
    have h2 := Nat.ceil_lt_add_one (size_nonneg k i)
    have h3 : (1 : ℝ) ≤ (8 / 5) ^ i := one_le_pow₀ (by norm_num)
    have h4 : (listChromaticNumber ((F j).comap f) : ℝ) ≤ ⌈size k i⌉₊ := by exact_mod_cast h1
    have h5 : size k i + 1 ≤ (62 * k + 2) * 2 ^ i := by
      unfold size
      nlinarith
    linarith
  calc ∑ j, (listChromaticNumber ((F j).comap f) : ℝ)
      ≤ ∑ _j : Fin k, (62 * (k : ℝ) + 2) * 2 ^ i := sum_le_sum fun j _ => hone j
    _ = k * ((62 * k + 2) * 2 ^ i) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ k * ((62 * k + 2) * (2 * y)) := by gcongr
    _ ≤ k * ((64 * k) * (2 * y)) := by
        gcongr
        linarith
    _ = 128 * k ^ 2 * y := by ring

theorem le_sum_of_isDecomposition {n k : ℕ} (hk : 1 ≤ k) {F : Fin k → SimpleGraph (Fin n)}
    (hF : IsDecomposition F) :
    k * (n : ℝ) ^ (1 / k : ℝ) ≤ ∑ j, (listChromaticNumber (F j) : ℝ) := by
  have hcard : n ≤ ∏ j, listChromaticNumber (F j) := by
    let C := fun j => (colorable_number (F j)).some
    have hinj : Function.Injective fun v j => C j v := by
      intro u v huv
      by_contra hne
      obtain ⟨j, hj, -⟩ := hF u v hne
      exact (C j).valid hj (congrFun huv j)
    simpa using Fintype.card_le_of_injective _ hinj
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have ham := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin k => (1 / k : ℝ))
    (fun j => (listChromaticNumber (F j) : ℝ)) (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
    fun _ _ => Nat.cast_nonneg _
  rw [Real.finsetProd_rpow _ _ fun _ _ => Nat.cast_nonneg _, ← mul_sum] at ham
  have h1 : (n : ℝ) ^ (1 / k : ℝ) ≤ (∏ j, (listChromaticNumber (F j) : ℝ)) ^ (1 / k : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hcard) (by positivity)
  have h2 := h1.trans ham
  rw [one_div_mul_eq_div, le_div_iff₀ hk0] at h2
  linarith

theorem listChromaticNumber_add_compl (n : ℕ) (hn : 1 ≤ n) :
    (∃ G : SimpleGraph (Fin n),
      (listChromaticNumber G : ℝ) + listChromaticNumber Gᶜ ≤ 512 * √n) ∧
    ∀ G : SimpleGraph (Fin n),
      2 * √n ≤ (listChromaticNumber G : ℝ) + listChromaticNumber Gᶜ := by
  constructor
  · obtain ⟨F, hF, h⟩ := exists_decomposition hn (show 1 ≤ 2 by norm_num)
    have hc : (F 0)ᶜ = F 1 := by
      ext u v
      rw [compl_adj]
      constructor
      · rintro ⟨huv, h0⟩
        obtain ⟨j, hj, -⟩ := hF u v huv
        fin_cases j
        · exact absurd hj h0
        · exact hj
      · intro h1
        refine ⟨h1.ne, fun h0 => ?_⟩
        have := (hF u v h1.ne).unique h0 h1
        exact absurd this (by decide)
    refine ⟨F 0, ?_⟩
    rw [Fin.sum_univ_two] at h
    rw [hc, Real.sqrt_eq_rpow]
    norm_num at h ⊢
    exact h
  · intro G
    have hF : IsDecomposition ![G, Gᶜ] := by
      intro u v huv
      by_cases h : G.Adj u v
      · refine ⟨0, h, fun j hj => ?_⟩
        fin_cases j
        · rfl
        · exact absurd h ((compl_adj G u v).1 hj).2
      · refine ⟨1, (compl_adj G u v).2 ⟨huv, h⟩, fun j hj => ?_⟩
        fin_cases j
        · exact absurd hj h
        · rfl
    have h := le_sum_of_isDecomposition (show 1 ≤ 2 by norm_num) hF
    rw [Fin.sum_univ_two] at h
    rw [Real.sqrt_eq_rpow]
    simpa using h

end Erdos753.ExactOrder
