import Mathlib

namespace Erdos1104.MinimumDegree

def Kneser (N m : ℕ) : SimpleGraph {s : Finset (Fin N) // s.card = m} where
  Adj s t := s ≠ t ∧ Disjoint s.1 t.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma cliqueFree_three {V : Type*} (G : SimpleGraph V)
    (h : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → False) : G.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
  exact h a b c hab hac hbc

lemma no_triangle {V : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  classical
  exact hG {a, b, c} (SimpleGraph.is3Clique_iff.2 ⟨a, b, c, hab, hac, hbc, rfl⟩)

def pairGraph {A B : Type*} (R : SimpleGraph B) (F : SimpleGraph A) : SimpleGraph (B × A) where
  Adj p q := R.Adj p.1 q.1 ∧ F.Adj p.2 q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma pair_not_colorable {A B : Type*} [Fintype A] (R : SimpleGraph B) (F : SimpleGraph A)
    (k : ℕ) (hF : ¬ F.Colorable k)
    (hR : ¬ R.Colorable (Fintype.card A * (Fintype.card A * k))) :
    ¬ (pairGraph R F).Colorable k := by
  rintro ⟨c⟩
  have h : ∀ r : B, ∃ u v : A, F.Adj u v ∧ c (r, u) = c (r, v) := by
    intro r
    by_contra hcon
    push Not at hcon
    exact hF ⟨SimpleGraph.Coloring.mk (fun u => c (r, u)) (fun {u v} huv => hcon u v huv)⟩
  choose u v huv hc using h
  apply hR
  have C : R.Coloring (A × A × Fin k) :=
    SimpleGraph.Coloring.mk (fun r => (u r, v r, c (r, u r))) (by
      intro r r' hrr' heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨-, h2, h3⟩ := heq
      have hadj : (pairGraph R F).Adj (r, u r) (r', v r') := by
        refine ⟨hrr', ?_⟩
        change F.Adj (u r) (v r')
        rw [← h2]
        exact huv r
      exact c.valid hadj (h3.trans (hc r')))
  have := C.colorable
  simpa [Fintype.card_prod] using this

lemma exact_part {V : Type*} [Finite V] (R : SimpleGraph V) (q : ℕ) (hq : 1 ≤ q)
    (h : ¬ R.Colorable (q - 1)) :
    ∃ s : Set V, Nonempty ((R.induce s).Coloring (Fin q)) ∧ ¬ (R.induce s).Colorable (q - 1) := by
  classical
  have hex : ∃ p, R.Colorable p := by
    have := Fintype.ofFinite V
    exact ⟨_, R.colorable_of_fintype⟩
  have hp := Nat.find_spec hex
  have hmin : ∀ p, p < Nat.find hex → ¬ R.Colorable p := fun p hp => Nat.find_min hex hp
  set p := Nat.find hex with hpdef
  have hqp : q ≤ p := by
    by_contra hlt
    exact h (hp.mono (by omega))
  obtain ⟨c⟩ := hp
  refine ⟨{v | (c v : ℕ) < q}, ⟨SimpleGraph.Coloring.mk (fun v => ⟨c v.1, v.2⟩) ?_⟩, ?_⟩
  · intro v w hvw heq
    have h1 : R.Adj v.1 w.1 := hvw
    apply c.valid h1
    simpa [Fin.ext_iff] using heq
  · rintro ⟨c'⟩
    have C : R.Coloring (Fin (q - 1) ⊕ Fin (p - q)) :=
      SimpleGraph.Coloring.mk
        (fun v => if hv : (c v : ℕ) < q then Sum.inl (c' ⟨v, hv⟩)
          else Sum.inr ⟨(c v : ℕ) - q, by have := (c v).2; omega⟩) (by
        intro v w hvw heq
        by_cases hv : (c v : ℕ) < q
        · by_cases hw : (c w : ℕ) < q
          · simp only [hv, hw, dite_true, Sum.inl.injEq] at heq
            have : (R.induce {v | (c v : ℕ) < q}).Adj ⟨v, hv⟩ ⟨w, hw⟩ := hvw
            exact c'.valid this heq
          · simp [hv, hw] at heq
        · by_cases hw : (c w : ℕ) < q
          · simp [hv, hw] at heq
          · simp only [hv, hw, dite_false, Sum.inr.injEq, Fin.mk.injEq] at heq
            exact c.valid hvw (Fin.ext (by omega)))
    have h2 := C.colorable
    simp only [Fintype.card_sum, Fintype.card_fin] at h2
    exact hmin _ (by omega) h2

def glueAdj {W : Type*} {N b c : ℕ} (H : SimpleGraph W) (S : W → Finset (Fin N)) :
    W ⊕ ((Fin N × Fin b) ⊕ Fin c) → W ⊕ ((Fin N × Fin b) ⊕ Fin c) → Prop
  | .inl w, .inl w' => H.Adj w w'
  | .inl w, .inr (.inl p) => p.1 ∈ S w
  | .inr (.inl p), .inl w => p.1 ∈ S w
  | .inr (.inl _), .inr (.inr _) => True
  | .inr (.inr _), .inr (.inl _) => True
  | .inl _, .inr (.inr _) => False
  | .inr (.inr _), .inl _ => False
  | .inr (.inl _), .inr (.inl _) => False
  | .inr (.inr _), .inr (.inr _) => False

def glue {W : Type*} {N b c : ℕ} (H : SimpleGraph W) (S : W → Finset (Fin N)) :
    SimpleGraph (W ⊕ ((Fin N × Fin b) ⊕ Fin c)) where
  Adj := glueAdj H S
  symm := ⟨by
    rintro (w | p | j) (w' | p' | j') h <;> simp only [glueAdj] at h ⊢
    · exact h.symm
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (w | p | j) h <;> simp only [glueAdj] at h
    exact h.ne rfl⟩

lemma card_le_ncard {ι V : Type*} [Finite V] (f : ι → V) (hf : Function.Injective f)
    (s : Finset ι) (T : Set V) (h : ∀ i ∈ s, f i ∈ T) : s.card ≤ T.ncard := by
  rw [← Set.ncard_coe_finset s, ← Set.ncard_image_of_injective _ hf]
  apply Set.ncard_le_ncard _ (Set.toFinite T)
  rintro _ ⟨i, hi, rfl⟩
  exact h i hi

lemma glue_exists {W : Type*} [Fintype W] {N b m d n : ℕ} (H : SimpleGraph W)
    (S : W → Finset (Fin N)) (hH : H.CliqueFree 3)
    (hS : ∀ w w', H.Adj w w' → Disjoint (S w) (S w')) (hm : ∀ w, m ≤ (S w).card)
    (hmN : m ≤ N) (hd : d ≤ m * b) (hcard : Fintype.card W + N * b + d ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ (∀ v, d ≤ (G.neighborSet v).ncard) ∧
      ∀ k : ℕ, G.Colorable k → H.Colorable k := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, n = Fintype.card W + (N * b + c) :=
    ⟨n - Fintype.card W - N * b, by omega⟩
  have hdc : d ≤ c := by omega
  let e : (W ⊕ ((Fin N × Fin b) ⊕ Fin c)) ≃ Fin n := Fintype.equivFinOfCardEq (by
    simp [Fintype.card_sum, Fintype.card_prod, hc])
  let G : SimpleGraph (Fin n) := (glue H S).comap e.symm
  have hadj : ∀ x y, (glue H S).Adj x y → G.Adj (e x) (e y) := by
    intro x y hxy
    change (glue H S).Adj (e.symm (e x)) (e.symm (e y))
    simpa using hxy
  refine ⟨G, ?_, ?_, ?_⟩
  · apply cliqueFree_three
    intro x y z hxy hxz hyz
    change (glue H S).Adj _ _ at hxy hxz hyz
    generalize e.symm x = x' at hxy hxz
    generalize e.symm y = y' at hxy hyz
    generalize e.symm z = z' at hxz hyz
    change glueAdj H S _ _ at hxy hxz hyz
    rcases x' with w | p | j <;> rcases y' with w' | p' | j' <;> rcases z' with w'' | p'' | j'' <;>
      simp only [glueAdj] at hxy hxz hyz
    · exact no_triangle hH hxy hxz hyz
    · exact Finset.disjoint_left.1 (hS _ _ hxy) hxz hyz
    · exact Finset.disjoint_left.1 (hS _ _ hxz) hxy hyz
    · exact Finset.disjoint_left.1 (hS _ _ hyz) hxy hxz
  · intro v
    obtain ⟨x, rfl⟩ := e.surjective v
    rcases x with w | p | j
    · have h1 := card_le_ncard (fun p : Fin N × Fin b => e (Sum.inr (Sum.inl p)))
        (fun p p' h => by simpa using h) (S w ×ˢ (Finset.univ : Finset (Fin b)))
        (G.neighborSet (e (Sum.inl w))) (by
          intro p hp
          apply hadj
          change p.1 ∈ S w
          exact (Finset.mem_product.1 hp).1)
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
      exact (hd.trans (Nat.mul_le_mul_right b (hm w))).trans h1
    · have h1 := card_le_ncard (fun j : Fin c => e (Sum.inr (Sum.inr j)))
        (fun p p' h => by simpa using h) Finset.univ
        (G.neighborSet (e (Sum.inr (Sum.inl p)))) (by
          intro j _
          apply hadj
          trivial)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      exact hdc.trans h1
    · have h1 := card_le_ncard (fun p : Fin N × Fin b => e (Sum.inr (Sum.inl p)))
        (fun p p' h => by simpa using h) Finset.univ
        (G.neighborSet (e (Sum.inr (Sum.inr j)))) (by
          intro j _
          apply hadj
          trivial)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
      exact (hd.trans (Nat.mul_le_mul_right b hmN)).trans h1
  · intro k hk
    refine hk.of_hom (G' := G) ⟨fun w => e (Sum.inl w), ?_⟩
    intro w w' hww
    exact hadj _ _ hww

lemma ev (c K : ℝ) (hc : 0 < c) : ∀ᶠ L : ℝ in Filter.atTop, K * L ≤ Real.exp (c * L) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 1 hc).def (c := 1 / (|K| + 1)) (by positivity)
  filter_upwards [h, Filter.eventually_ge_atTop (0 : ℝ)] with L hL hL0
  rw [pow_one, Real.norm_of_nonneg hL0, Real.norm_of_nonneg (Real.exp_pos _).le] at hL
  have hK : 0 < |K| + 1 := by positivity
  have h1 : (|K| + 1) * L ≤ Real.exp (c * L) := by
    have := mul_le_mul_of_nonneg_left hL hK.le
    rwa [← mul_assoc, mul_one_div_cancel hK.ne', one_mul] at this
  nlinarith [le_abs_self K]

lemma key_slope (δ t : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 3 + δ ≤ t) :
    δ / 128 * t * (63 / 2) ≤ t - 3 - δ / 100 := by
  nlinarith [mul_nonneg hδ.le (sub_nonneg.2 hδ1), mul_nonneg (sub_nonneg.2 hδ1) (sub_nonneg.2 ht)]

lemma case_large
    (L t l : ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n d : ℕ) (n₁ : ℕ)
    (kim : ∀ n : ℕ, n₁ ≤ n → ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      ∀ k : ℕ, G.Colorable k → 1 / 10 * √(n / Real.log n) ≤ k)
    (hn : (n : ℝ) = Real.exp L) (hL : 2000 ≤ L)
    (h125 : 125 * L ≤ Real.exp (1 / 2 * L))
    (hn₁ : 5 * (n₁ : ℝ) ≤ n) (hnbig : 100 ≤ (n : ℝ))
    (hLdef : L = Real.log n) (ht : t = n / d) (hl : l = Real.log t)
    (hdpos : 0 < (d : ℝ)) (hd : (n : ℝ) * L ≤ (d : ℝ) ^ 2)
    (hℓ : L / 64 ≤ l) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ (∀ v, d ≤ (G.neighborSet v).ncard) ∧
      ∀ k : ℕ, G.Colorable k → δ / 128 * t * (L / l) ≤ k := by
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < l := by linarith
  have ht0 : 0 < t := by rw [ht]; positivity
  have htd : t * d = n := by rw [ht]; field_simp
  have htexp : t = Real.exp l := by rw [hl, Real.exp_log ht0]
  have ht16 : 16 ≤ t := by
    rw [htexp]
    have := Real.add_one_le_exp l
    linarith
  have ht2 : t ^ 2 * L ≤ n := by
    have h1 : t ^ 2 * (n * L) ≤ t ^ 2 * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hd (by positivity)
    have h2 : t ^ 2 * (d : ℝ) ^ 2 = n * n := by rw [← mul_pow, htd]; ring
    have h3 : (n : ℝ) * (t ^ 2 * L) ≤ n * n := by linarith
    exact le_of_mul_le_mul_left h3 (by linarith)
  obtain ⟨r, hr⟩ : ∃ r', r' = L / l := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr64 : r ≤ 64 := by
    rw [hr, div_le_iff₀ hl0]
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q', Q' = δ / 128 * t * r := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  have hQr : Q ≤ t * r / 128 := by
    have h1 : δ * (t * r / 128) ≤ t * r / 128 := mul_le_of_le_one_left (by positivity) hδ1
    have h2 : Q = δ * (t * r / 128) := by rw [hQ]; ring
    linarith
  have hQt : Q ≤ t / 2 := by
    have := mul_le_mul_of_nonneg_left hr64 ht0.le
    linarith
  obtain ⟨q, hq⟩ : ∃ q', q' = ⌈Q⌉₊ := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by rw [hq]; exact Nat.ceil_pos.2 hQ0
  have hqQ : (q : ℝ) < Q + 1 := by rw [hq]; exact Nat.ceil_lt_add_one hQ0.le
  obtain ⟨w, hw⟩ : ∃ w', w' = n / 4 := ⟨_, rfl⟩
  have hw4 : (w : ℝ) ≤ n / 4 := by
    have h1 : 4 * w ≤ n := by omega
    have h2 : 4 * (w : ℝ) ≤ n := by exact_mod_cast h1
    linarith
  have hw5 : (n : ℝ) / 5 ≤ w := by
    have h1 : n < 4 * w + 4 := by omega
    have h2 : (n : ℝ) < 4 * w + 4 := by exact_mod_cast h1
    linarith
  have hwn₁ : n₁ ≤ w := by
    have : (n₁ : ℝ) ≤ w := by linarith
    exact_mod_cast this
  obtain ⟨R, hR3, hRc⟩ := kim w hwn₁
  have hw1 : 1 < (w : ℝ) := by linarith
  have hlogw : 0 < Real.log w := Real.log_pos hw1
  have hlogwL : Real.log w ≤ L := by
    rw [hLdef]
    exact Real.log_le_log (by linarith) (by linarith)
  have hQ2 : Q ^ 2 * (500 * L) ≤ n := by
    by_cases h4 : L / 4 ≤ l
    · have hr4 : r ≤ 4 := by
        rw [hr, div_le_iff₀ hl0]
        linarith
      have h1 : Q ≤ t / 32 := by
        have := mul_le_mul_of_nonneg_left hr4 ht0.le
        linarith
      have h2 : Q ^ 2 ≤ (t / 32) ^ 2 := pow_le_pow_left₀ hQ0.le h1 2
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 500 * L)
      have h5 : (t / 32) ^ 2 * (500 * L) = 500 / 1024 * (t ^ 2 * L) := by ring
      linarith
    · push Not at h4
      have h1 : t ≤ Real.exp (L / 4) := by
        rw [htexp]
        exact Real.exp_le_exp.2 h4.le
      have h2 : Q ^ 2 ≤ (Real.exp (L / 4) / 2) ^ 2 := pow_le_pow_left₀ hQ0.le (by linarith) 2
      have h3 : Real.exp (L / 4) ^ 2 = Real.exp (1 / 2 * L) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have h4 : (n : ℝ) = Real.exp (1 / 2 * L) * Real.exp (1 / 2 * L) := by
        rw [← Real.exp_add]
        refine hn.trans ?_
        congr 1
        ring
      have h5 : 0 < Real.exp (1 / 2 * L) := Real.exp_pos _
      have h6 : Q ^ 2 ≤ Real.exp (1 / 2 * L) / 4 := by
        have : (Real.exp (L / 4) / 2) ^ 2 = Real.exp (L / 4) ^ 2 / 4 := by ring
        rw [this, h3] at h2
        exact h2
      calc Q ^ 2 * (500 * L) ≤ Real.exp (1 / 2 * L) / 4 * (500 * L) :=
            mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = Real.exp (1 / 2 * L) * (125 * L) := by ring
        _ ≤ Real.exp (1 / 2 * L) * Real.exp (1 / 2 * L) := mul_le_mul_of_nonneg_left h125 h5.le
        _ = n := h4.symm
  have hnc : ¬ R.Colorable (q - 1) := by
    intro hcol
    have h1 := hRc _ hcol
    rw [Nat.cast_sub hq1, Nat.cast_one] at h1
    have h2 : 10 * Q ≤ √(w / Real.log w) := by
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ hlogw]
      have : (10 * Q) ^ 2 * Real.log w ≤ (10 * Q) ^ 2 * L :=
        mul_le_mul_of_nonneg_left hlogwL (by positivity)
      have h3 : (10 * Q) ^ 2 * L = Q ^ 2 * (500 * L) / 5 := by ring
      linarith
    linarith
  obtain ⟨s, ⟨c⟩, hs⟩ := exact_part R q hq1 hnc
  have : Fintype s := Fintype.ofFinite s
  have hscard : Fintype.card s ≤ w := by
    have := Fintype.card_le_of_injective (fun v : s => v.1) Subtype.val_injective
    simpa using this
  have hcount : Fintype.card s + q * d + d ≤ n := by
    have h1 : (Fintype.card s : ℝ) ≤ n / 4 := le_trans (by exact_mod_cast hscard) hw4
    have h2 : (q : ℝ) * d ≤ (t / 2 + 1) * d :=
      mul_le_mul_of_nonneg_right (by linarith) hdpos.le
    have h3 : (16 : ℝ) * d ≤ n := by
      rw [← htd]
      exact mul_le_mul_of_nonneg_right ht16 hdpos.le
    have h5 : (t / 2 + 1) * d = n / 2 + d := by rw [← htd]; ring
    have h4 : (Fintype.card s : ℝ) + q * d + d ≤ n := by linarith
    exact_mod_cast h4
  obtain ⟨G, hG3, hGd, hGc⟩ := glue_exists (m := 1) (b := d) (n := n) (d := d)
    (R.induce s) (fun v => {c v}) (hR3.comap ⟨⟨fun v => v.1, fun {a b} h => h⟩,
      Subtype.val_injective⟩) (by
      intro v v' hvv
      rw [Finset.disjoint_singleton]
      exact c.valid hvv) (by intro v; simp) hq1 (by simp) hcount
  refine ⟨G, hG3, hGd, fun k hk => ?_⟩
  have h1 : ¬ k ≤ q - 1 := fun hle => hs ((hGc k hk).mono hle)
  have h2 : q ≤ k := by omega
  have h3 : Q ≤ q := by rw [hq]; exact Nat.le_ceil Q
  rw [← hr, ← hQ]
  exact h3.trans (by exact_mod_cast h2)

lemma case_small
    (L t l : ℝ)
    (lovasz : ∀ N m k : ℕ, 1 ≤ m → 2 * m ≤ N → (Kneser N m).Colorable k → N + 2 ≤ k + 2 * m)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n d : ℕ) (n₁ : ℕ)
    (kim : ∀ n : ℕ, n₁ ≤ n → ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      ∀ k : ℕ, G.Colorable k → 1 / 10 * √(n / Real.log n) ≤ k)
    (hn : (n : ℝ) = Real.exp L) (hL : 2000 ≤ L)
    (hE1 : L ≤ Real.exp (1 / 256 * L))
    (hE2 : 400 / δ ≤ Real.exp (1 / 100 * L))
    (hE3 : (n₁ : ℝ) ≤ Real.exp (41 / 100 * L))
    (hE4 : 101 * L ≤ Real.exp (5 / 100 * L))
    (hLdef : L = Real.log n) (ht : t = n / d) (hl : l = Real.log t)
    (hdpos : 0 < (d : ℝ)) (hd : (n : ℝ) * L ≤ (d : ℝ) ^ 2)
    (h3 : (3 + δ) * d ≤ n)
    (hℓ : l < L / 64) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ (∀ v, d ≤ (G.neighborSet v).ncard) ∧
      ∀ k : ℕ, G.Colorable k → δ / 128 * t * (L / l) ≤ k := by
  have hL0 : 0 < L := by linarith
  have ht3 : 3 + δ ≤ t := by rw [ht, le_div_iff₀ hdpos]; exact h3
  have ht0 : 0 < t := by linarith
  have htd : t * d = n := by rw [ht]; field_simp
  have htexp : t = Real.exp l := by rw [hl, Real.exp_log ht0]
  have hl1 : 1 ≤ l := by
    rw [hl, Real.le_log_iff_exp_le ht0]
    have := Real.exp_one_lt_d9
    linarith
  have hl0 : 0 < l := by linarith
  obtain ⟨η, hη⟩ : ∃ η', η' = δ / 100 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 / 100 := by rw [hη]; linarith
  obtain ⟨x, hx⟩ : ∃ x', x' = 2 / 63 * (L / l) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hxl : x * l = 2 / 63 * L := by rw [hx]; field_simp
  have hxL : x ≤ 2 / 63 * L := by
    have := le_mul_of_one_le_right hx0.le hl1
    linarith
  obtain ⟨m, hm⟩ : ∃ m', m' = ⌈x⌉₊ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hm]; exact Nat.ceil_pos.2 hx0
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hxm : x ≤ m := by rw [hm]; exact Nat.le_ceil x
  have hmx : (m : ℝ) < x + 1 := by rw [hm]; exact Nat.ceil_lt_add_one hx0.le
  have hmL : (m : ℝ) ≤ L := by linarith
  have hml : (m : ℝ) * (l + 1) ≤ 8 / 100 * L := by
    have h1 : (m : ℝ) * (l + 1) ≤ (x + 1) * (l + 1) :=
      mul_le_mul_of_nonneg_right hmx.le (by linarith)
    have h2 : (x + 1) * (l + 1) = x * l + x + l + 1 := by ring
    rw [h2, hxl] at h1
    linarith
  obtain ⟨y, hy⟩ : ∃ y', y' = (t - 1 - η) * m := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; exact mul_nonneg (by linarith) (by linarith)
  obtain ⟨N, hN⟩ : ∃ N', N' = ⌊y⌋₊ := ⟨_, rfl⟩
  have hNy : (N : ℝ) ≤ y := by rw [hN]; exact Nat.floor_le hy0
  have hyN : y < N + 1 := by rw [hN]; exact Nat.lt_floor_add_one y
  have hN2 : 2 * m ≤ N := by
    rw [hN]
    apply Nat.le_floor
    push_cast
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hNtm : (N : ℝ) ≤ t * m := by
    refine hNy.trans ?_
    rw [hy]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hNexp : (N : ℝ) ≤ Real.exp (2 / 100 * L) := by
    calc (N : ℝ) ≤ t * m := hNtm
      _ ≤ Real.exp (L / 64) * Real.exp (1 / 256 * L) := by
          apply mul_le_mul _ (hmL.trans hE1) (by linarith) (Real.exp_pos _).le
          rw [htexp]
          exact Real.exp_le_exp.2 hℓ.le
      _ = Real.exp (L / 64 + 1 / 256 * L) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (2 / 100 * L) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨M, hM⟩ : ∃ M', M' = N.choose m := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.choose_pos (by omega)
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hMexp : (M : ℝ) ≤ Real.exp (8 / 100 * L) := by
    have h1 : (M : ℝ) ≤ (N : ℝ) ^ m / (m.factorial : ℝ) := by
      rw [hM]
      exact Nat.choose_le_pow_div m N
    have h2 : (N : ℝ) ^ m ≤ (t * m) ^ m := pow_le_pow_left₀ (by positivity) hNtm m
    have h4 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp m :=
      Real.pow_div_factorial_le_exp _ (by linarith) m
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    calc (M : ℝ) ≤ (N : ℝ) ^ m / (m.factorial : ℝ) := h1
      _ ≤ (t * m) ^ m / (m.factorial : ℝ) := div_le_div_of_nonneg_right h2 hf.le
      _ = t ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by rw [mul_pow, mul_div_assoc]
      _ ≤ t ^ m * Real.exp m := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = Real.exp (m * (l + 1)) := by
          rw [htexp, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (8 / 100 * L) := Real.exp_le_exp.2 hml
  have hdexp : Real.exp (1 / 2 * L) ≤ d := by
    have h1 : Real.exp (1 / 2 * L) ^ 2 ≤ (d : ℝ) ^ 2 := by
      have : Real.exp (1 / 2 * L) ^ 2 = n := by
        rw [← Real.exp_nat_mul]
        refine Eq.trans ?_ hn.symm
        congr 1
        push_cast
        ring
      rw [this]
      have hn0 : (0 : ℝ) < n := by rw [hn]; exact Real.exp_pos _
      exact (le_mul_of_one_le_right hn0.le (by linarith)).trans hd
    exact le_of_sq_le_sq h1 hdpos.le
  obtain ⟨z, hz⟩ : ∃ z', z' = η * d / (2 * M) := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  obtain ⟨w, hw⟩ : ∃ w', w' = ⌊z⌋₊ := ⟨_, rfl⟩
  have hwz : (w : ℝ) ≤ z := by rw [hw]; exact Nat.floor_le hz0
  have hzw : z < w + 1 := by rw [hw]; exact Nat.lt_floor_add_one z
  have hzexp : 2 * Real.exp (41 / 100 * L) ≤ z := by
    rw [hz, le_div_iff₀ (by positivity)]
    have h1 : Real.exp (41 / 100 * L) * M ≤ Real.exp (49 / 100 * L) := by
      calc Real.exp (41 / 100 * L) * M ≤ Real.exp (41 / 100 * L) * Real.exp (8 / 100 * L) :=
            mul_le_mul_of_nonneg_left hMexp (Real.exp_pos _).le
        _ = Real.exp (49 / 100 * L) := by
            rw [← Real.exp_add]
            congr 1
            ring
    have h2 : 4 * Real.exp (49 / 100 * L) ≤ η * Real.exp (1 / 2 * L) := by
      have h5 : Real.exp (1 / 2 * L) = Real.exp (1 / 100 * L) * Real.exp (49 / 100 * L) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h6 : 4 ≤ η * Real.exp (1 / 100 * L) := by
        have h7 := mul_le_mul_of_nonneg_left hE2 hη0.le
        have h8 : η * (400 / δ) = 4 := by rw [hη]; field_simp; norm_num
        linarith
      rw [h5, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
    have h3 : η * Real.exp (1 / 2 * L) ≤ η * d := mul_le_mul_of_nonneg_left hdexp hη0.le
    have h9 : 2 * Real.exp (41 / 100 * L) * (2 * M) = 4 * (Real.exp (41 / 100 * L) * M) := by ring
    linarith
  have hexp1 : 100 ≤ Real.exp (41 / 100 * L) := by
    have := Real.add_one_le_exp (41 / 100 * L)
    linarith
  have hwexp : Real.exp (41 / 100 * L) ≤ w := by linarith
  have hwn₁ : n₁ ≤ w := by
    have : (n₁ : ℝ) ≤ w := by linarith
    exact_mod_cast this
  obtain ⟨R, hR3, hRc⟩ := kim w hwn₁
  have hw1 : 1 < (w : ℝ) := by linarith
  have hlogw : 0 < Real.log w := Real.log_pos hw1
  have hwd : (w : ℝ) ≤ d := by
    refine hwz.trans ?_
    rw [hz, div_le_iff₀ (by positivity)]
    have h1 : η * d ≤ 1 * d := mul_le_mul_of_nonneg_right (by linarith) hdpos.le
    have h2 : (d : ℝ) ≤ d * (2 * M) := le_mul_of_one_le_right hdpos.le (by linarith)
    linarith
  have hdn : (d : ℝ) ≤ n := by
    rw [← htd]
    exact le_mul_of_one_le_left hdpos.le (by linarith)
  have hlogwL : Real.log w ≤ L := by
    rw [hLdef]
    exact Real.log_le_log (by linarith) (by linarith)
  have hRnot : ∀ k : ℕ, k ≤ N → ¬ R.Colorable (M * (M * k)) := by
    intro k hk hcol
    have h1 := hRc _ hcol
    have h2 : ((M * (M * k) : ℕ) : ℝ) ≤ Real.exp (18 / 100 * L) := by
      have hk' : (k : ℝ) ≤ Real.exp (2 / 100 * L) := le_trans (by exact_mod_cast hk) hNexp
      push_cast
      calc (M : ℝ) * (M * k) ≤ Real.exp (8 / 100 * L) *
            (Real.exp (8 / 100 * L) * Real.exp (2 / 100 * L)) := by
            apply mul_le_mul hMexp _ (by positivity) (Real.exp_pos _).le
            exact mul_le_mul hMexp hk' (by positivity) (Real.exp_pos _).le
        _ = Real.exp (18 / 100 * L) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
    have h5 : 10 * Real.exp (18 / 100 * L) < √(w / Real.log w) := by
      apply Real.lt_sqrt_of_sq_lt
      rw [lt_div_iff₀ hlogw]
      have h6 : Real.exp (18 / 100 * L) ^ 2 = Real.exp (36 / 100 * L) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have h7 : Real.exp (41 / 100 * L) = Real.exp (36 / 100 * L) * Real.exp (5 / 100 * L) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h8 : 0 < Real.exp (36 / 100 * L) := Real.exp_pos _
      have h9 : Real.exp (36 / 100 * L) * (101 * L) ≤ w := by
        refine le_trans ?_ hwexp
        rw [h7]
        exact mul_le_mul_of_nonneg_left hE4 h8.le
      have h10 : Real.exp (36 / 100 * L) * Real.log w ≤ Real.exp (36 / 100 * L) * L :=
        mul_le_mul_of_nonneg_left hlogwL h8.le
      have h11 : 0 < Real.exp (36 / 100 * L) * L := by positivity
      rw [mul_pow, h6]
      have h12 : (10 : ℝ) ^ 2 * Real.exp (36 / 100 * L) * Real.log w =
          100 * (Real.exp (36 / 100 * L) * Real.log w) := by ring
      have h13 : Real.exp (36 / 100 * L) * (101 * L) =
          101 * (Real.exp (36 / 100 * L) * L) := by ring
      linarith
    linarith
  obtain ⟨b, hb⟩ : ∃ b', b' = ⌈(d : ℝ) / m⌉₊ := ⟨_, rfl⟩
  have hbd : (d : ℝ) / m ≤ b := by rw [hb]; exact Nat.le_ceil _
  have hbd' : (b : ℝ) < d / m + 1 := by rw [hb]; exact Nat.ceil_lt_add_one (by positivity)
  have hdmb : d ≤ m * b := by
    have h1 : (d : ℝ) ≤ m * b := by
      rw [div_le_iff₀ (by linarith)] at hbd
      linarith
    exact_mod_cast h1
  have hcardA : Fintype.card {s : Finset (Fin N) // s.card = m} = M := by
    rw [Fintype.card_finset_len, Fintype.card_fin, hM]
  have hcount : Fintype.card (Fin w × {s : Finset (Fin N) // s.card = m}) + N * b + d ≤ n := by
    rw [Fintype.card_prod, hcardA, Fintype.card_fin]
    have h1 : (w : ℝ) * M ≤ η * d / 2 := by
      have h4 := mul_le_mul_of_nonneg_right hwz (by linarith : (0 : ℝ) ≤ M)
      have h5 : z * M = η * d / 2 := by rw [hz]; field_simp
      linarith
    have h2 : (N : ℝ) * b ≤ (t - 1 - η) * d + N := by
      have h4 : (N : ℝ) * b ≤ N * (d / m + 1) :=
        mul_le_mul_of_nonneg_left hbd'.le (by positivity)
      have h5 : (N : ℝ) * (d / m) ≤ y * (d / m) :=
        mul_le_mul_of_nonneg_right hNy (by positivity)
      have h6 : y * (d / m) = (t - 1 - η) * d := by rw [hy]; field_simp
      linarith
    have h4 : (N : ℝ) ≤ η * d / 2 := by
      have h5 : Real.exp (2 / 100 * L) ≤ Real.exp (41 / 100 * L) :=
        Real.exp_le_exp.2 (by linarith)
      have h6 : z ≤ η * d / 2 := by
        rw [hz]
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
        linarith
      linarith
    have h5 : (w : ℝ) * M + N * b + d ≤ n := by
      rw [← htd]
      linarith
    exact_mod_cast h5
  obtain ⟨G, hG3, hGd, hGc⟩ := glue_exists (m := m) (b := b) (n := n) (d := d)
    (pairGraph R (Kneser N m)) (fun p => p.2.1) (by
      apply cliqueFree_three
      intro p q r hpq hpr hqr
      exact no_triangle hR3 hpq.1 hpr.1 hqr.1) (by
      intro p q hpq
      exact hpq.2.2) (by intro p; exact p.2.2.ge) (by omega) hdmb hcount
  refine ⟨G, hG3, hGd, fun k hk => ?_⟩
  by_contra hlt
  push Not at hlt
  have hkey : δ / 128 * t * (L / l) ≤ (t - 3 - η) * m := by
    have h1 : L / l = 63 / 2 * x := by rw [hx]; ring
    have h2 : (t - 3 - η) * x ≤ (t - 3 - η) * m :=
      mul_le_mul_of_nonneg_left hxm (by rw [hη]; linarith)
    refine le_trans ?_ h2
    rw [h1]
    have h4 : δ / 128 * t * (63 / 2) ≤ t - 3 - η := by
      rw [hη]
      exact key_slope δ t hδ hδ1 ht3
    calc δ / 128 * t * (63 / 2 * x) = δ / 128 * t * (63 / 2) * x := by ring
      _ ≤ (t - 3 - η) * x := mul_le_mul_of_nonneg_right h4 hx0.le
  have hkN : (k : ℝ) + 2 * m < N + 1 := by
    have : y = (t - 3 - η) * m + 2 * m := by rw [hy]; ring
    linarith
  have hkN' : k + 2 * m < N + 1 := by exact_mod_cast hkN
  have hF : ¬ (Kneser N m).Colorable k := by
    intro hcol
    have := lovasz N m k hm1 hN2 hcol
    omega
  refine pair_not_colorable R (Kneser N m) k hF ?_ (hGc k hk)
  rw [hcardA]
  exact hRnot k (by omega)

theorem minimum_degree
    (lovasz : ∀ N m k : ℕ, 1 ≤ m → 2 * m ≤ N → (Kneser N m).Colorable k → N + 2 ≤ k + 2 * m)
    (kim : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
        ∀ k : ℕ, G.Colorable k → (1 / 9 - ε) * √(n / Real.log n) ≤ k)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → √(n * Real.log n) ≤ d → (3 + δ) * d ≤ n →
      ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ (∀ v, d ≤ (G.neighborSet v).ncard) ∧
        ∀ k : ℕ, G.Colorable k → δ / 128 * (n / d) * (Real.log n / Real.log (n / d)) ≤ k := by
  obtain ⟨n₁, hn₁⟩ := kim (1 / 90) (by norm_num)
  have kim' : ∀ n : ℕ, n₁ ≤ n → ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      ∀ k : ℕ, G.Colorable k → 1 / 10 * √(n / Real.log n) ≤ k := by
    intro n hn
    obtain ⟨G, h1, h2⟩ := hn₁ n hn
    refine ⟨G, h1, fun k hk => ?_⟩
    have := h2 k hk
    norm_num at this ⊢
    exact this
  have hall : ∀ᶠ L : ℝ in Filter.atTop, 2000 ≤ L ∧ 125 * L ≤ Real.exp (1 / 2 * L) ∧
      1 * L ≤ Real.exp (1 / 256 * L) ∧ 400 / δ * L ≤ Real.exp (1 / 100 * L) ∧
      (n₁ : ℝ) * L ≤ Real.exp (41 / 100 * L) ∧ 101 * L ≤ Real.exp (5 / 100 * L) ∧
      (5 * (n₁ : ℝ)) * L ≤ Real.exp (1 * L) := by
    filter_upwards [Filter.eventually_ge_atTop (2000 : ℝ), ev (1 / 2) 125 (by norm_num),
      ev (1 / 256) 1 (by norm_num), ev (1 / 100) (400 / δ) (by norm_num),
      ev (41 / 100) n₁ (by norm_num), ev (5 / 100) 101 (by norm_num),
      ev 1 (5 * n₁) (by norm_num)] with L h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (hlog.eventually hall)
  refine ⟨n₀, fun n d hn hd h3 => ?_⟩
  obtain ⟨h2000, h125, hE1, hE2, hE3, hE4, hE5⟩ := hn₀ n hn
  have hnpos : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      norm_num at h2000
    · exact_mod_cast h
  have hexp : (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log hnpos).symm
  have hn100 : 100 ≤ (n : ℝ) := by
    rw [hexp]
    have := Real.add_one_le_exp (Real.log n)
    linarith
  have hnL : 0 < (n : ℝ) * Real.log n := mul_pos hnpos (by linarith)
  have hdpos : 0 < (d : ℝ) := lt_of_lt_of_le (Real.sqrt_pos.2 hnL) hd
  have hd2 : (n : ℝ) * Real.log n ≤ (d : ℝ) ^ 2 := (Real.sqrt_le_left hdpos.le).1 hd
  have hone : ∀ a : ℝ, 0 ≤ a → a ≤ a * Real.log n := fun a ha =>
    le_mul_of_one_le_right ha (by linarith)
  by_cases hl : Real.log n / 64 ≤ Real.log (n / d)
  · refine case_large _ _ _ δ hδ hδ1 n d n₁ kim' hexp h2000 h125 ?_ hn100 rfl rfl rfl hdpos hd2 hl
    refine (hone _ (by positivity)).trans (hE5.trans ?_)
    rw [one_mul, ← hexp]
  · push Not at hl
    exact case_small _ _ _ lovasz δ hδ hδ1 n d n₁ kim' hexp h2000 (by simpa using hE1)
      ((hone _ (by positivity)).trans hE2) ((hone _ (by positivity)).trans hE3) hE4
      rfl rfl rfl hdpos hd2 h3 hl

end Erdos1104.MinimumDegree
