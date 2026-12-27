import Mathlib

open Finset SimpleGraph

namespace Erdos146.DepthBound

universe u v

def DepthAtMost {V : Type u} (H : SimpleGraph V) (r l : ℕ) : Prop :=
  ∃ lam : V → ℕ, (∀ v, lam v ≤ l) ∧ (∀ u v, H.Adj u v → lam u ≠ lam v) ∧
    ∀ v, {u | H.Adj v u ∧ lam u < lam v}.ncard ≤ r

def IsDegenerate {V : Type u} (H : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, {u | u ∈ s ∧ H.Adj v u}.ncard ≤ r

theorem fiber_count {W : Type u} {ι : Type v} [Fintype W] [Fintype ι] (M : W → ℕ) (q : ι → W)
    (hq : Function.Injective q) (E : Finset (W → ℕ)) (hE : ∀ o ∈ E, ∀ w, o w < M w)
    (hinj : ∀ o ∈ E, ∀ o' ∈ E, (∀ w, (∀ i, q i ≠ w) → o w = o' w) → o = o') :
    E.card * ∏ i, M (q i) ≤ ∏ w, M w := by
  classical
  have h1 : (E ×ˢ Fintype.piFinset (fun i => range (M (q i)))).card ≤
      (Fintype.piFinset (fun w => range (M w))).card := by
    apply Finset.card_le_card_of_injOn (fun x => Function.extend q x.2 x.1)
    · rintro ⟨o, p⟩ h
      simp only [mem_coe, mem_product, Fintype.mem_piFinset, mem_range] at h ⊢
      intro w
      by_cases hw : ∃ i, q i = w
      · obtain ⟨i, rfl⟩ := hw
        rw [hq.extend_apply]
        exact h.2 i
      · rw [Function.extend_apply' _ _ _ hw]
        exact hE o h.1 w
    · rintro ⟨o, p⟩ h ⟨o', p'⟩ h' he
      simp only [mem_coe, mem_product] at h h' he
      have e1 : o = o' := hinj o h.1 o' h'.1 (fun w hw => by
        have hw' : ¬∃ i, q i = w := by
          rintro ⟨i, hi⟩
          exact hw i hi
        have := congrFun he w
        rwa [Function.extend_apply' _ _ _ hw', Function.extend_apply' _ _ _ hw'] at this)
      have e2 : p = p' := by
        funext i
        have := congrFun he (q i)
        rwa [hq.extend_apply, hq.extend_apply] at this
      rw [e1, e2]
  simpa [Finset.card_product, Fintype.card_piFinset] using h1

theorem exists_run {W : Type u} {V : Type v} [Fintype W] [Nonempty V] {r : ℕ} (lam : W → ℕ)
    (par : W → Fin r → W) (hpar : ∀ v, 0 < lam v → ∀ i, lam (par v i) < lam v)
    (L : W → (Fin r → V) → ℕ → V) (hL : ∀ v, lam v = 0 → ∀ S S', L v S = L v S')
    (o : W → ℕ) : ∃ f : W → V, ∀ v, f v = L v (fun i => f (par v i)) (o v) := by
  classical
  have key : ∀ j : ℕ, ∃ f : W → V, ∀ v, lam v < j → f v = L v (fun i => f (par v i)) (o v) := by
    intro j
    induction j with
    | zero => exact ⟨fun _ => Classical.arbitrary V, fun v h => absurd h (Nat.not_lt_zero _)⟩
    | succ j ih =>
      obtain ⟨f, hf⟩ := ih
      refine ⟨fun v => if lam v = j then L v (fun i => f (par v i)) (o v) else f v, ?_⟩
      intro v hv
      have hsame : L v (fun i => if lam (par v i) = j then
          L (par v i) (fun k => f (par (par v i) k)) (o (par v i)) else f (par v i)) =
          L v (fun i => f (par v i)) := by
        rcases Nat.eq_zero_or_pos (lam v) with h0 | h0
        · exact hL v h0 _ _
        · congr 1
          funext i
          have := hpar v h0 i
          rw [ite_eq_right (by omega)]
      simp only [hsame]
      by_cases h : lam v = j
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        exact hf v (by omega)
  obtain ⟨f, hf⟩ := key (univ.sup lam + 1)
  exact ⟨f, fun v => hf v (Nat.lt_succ_of_le (Finset.le_sup (mem_univ v)))⟩

theorem run_unique {W : Type u} {V : Type v} {r : ℕ} (lam : W → ℕ) (par : W → Fin r → W)
    (hpar : ∀ v, 0 < lam v → ∀ i, lam (par v i) < lam v)
    (L : W → (Fin r → V) → ℕ → V) (hL : ∀ v, lam v = 0 → ∀ S S', L v S = L v S')
    (o o' : W → ℕ) (f f' : W → V) (hf : ∀ v, f v = L v (fun i => f (par v i)) (o v))
    (hf' : ∀ v, f' v = L v (fun i => f' (par v i)) (o' v)) (P : W → Prop)
    (hP : ∀ v, P v → 0 < lam v → ∀ i, P (par v i)) (h : ∀ v, P v → o v = o' v ∨ f v = f' v) :
    ∀ v, P v → f v = f' v := by
  have key : ∀ j : ℕ, ∀ v, lam v < j → P v → f v = f' v := by
    intro j
    induction j with
    | zero => exact fun v h => absurd h (Nat.not_lt_zero _)
    | succ j ih =>
      intro v hv hPv
      rcases h v hPv with h1 | h1
      · rw [hf v, hf' v, h1]
        rcases Nat.eq_zero_or_pos (lam v) with h0 | h0
        · rw [hL v h0 _ (fun i => f' (par v i))]
        · have hs : (fun i => f (par v i)) = fun i => f' (par v i) := by
            funext i
            have := hpar v h0 i
            exact ih _ (by omega) (hP v hPv h0 i)
          rw [hs]
      · exact h1
  exact fun v => key (lam v + 1) v (Nat.lt_succ_self _)

theorem exists_list {V : Type v} [Nonempty V] (A : Finset V) :
    ∃ g : ℕ → V, (∀ i < A.card, g i ∈ A) ∧ ∀ i < A.card, ∀ j < A.card, g i = g j → i = j := by
  classical
  refine ⟨fun i => if h : i < A.card then (A.equivFin.symm ⟨i, h⟩ : V) else Classical.arbitrary V,
    ?_, ?_⟩
  · intro i hi
    simp only [dite_eq_left hi]
    exact (A.equivFin.symm ⟨i, hi⟩).2
  · intro i hi j hj h
    simp only [dite_eq_left hi, dite_eq_left hj] at h
    have := A.equivFin.symm.injective (Subtype.ext h)
    simpa using this

theorem embed {W : Type u} {V : Type v} [Fintype W] [Nonempty W] [Fintype V] [Nonempty V]
    [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r l : ℕ) (lam : W → ℕ) (side : W → Bool)
    (par : W → Fin r → W) (hlam : ∀ v, lam v ≤ l)
    (hinj : ∀ v, 0 < lam v → Function.Injective (par v))
    (hpar : ∀ v, 0 < lam v → ∀ i, lam (par v i) < lam v)
    (hside : ∀ v, 0 < lam v → ∀ i, side (par v i) = !side v)
    (U : Bool → Finset V) (m : ℕ → ℕ) (hm : Antitone m) (hU : ∀ b, m 0 ≤ (U b).card)
    (hbad : ∀ b, ∀ k < l, 4 * Fintype.card W * #{S : Fin r → V | (∀ i, S i ∈ U b) ∧
      #{x ∈ U (!b) | ∀ i, G.Adj (S i) x} < m (k + 1)} ≤ m k ^ r)
    (hbig : 2 * Fintype.card W ^ 2 ≤ m l) :
    ∃ f : W → V, Function.Injective f ∧ ∀ v, 0 < lam v → ∀ i, G.Adj (f (par v i)) (f v) := by
  classical
  have hW : 0 < Fintype.card W := Fintype.card_pos
  have hml : 0 < m l := lt_of_lt_of_le (by positivity) hbig
  have hmpos : ∀ k ≤ l, 0 < m k := fun k hk => lt_of_lt_of_le hml (hm hk)
  choose enum henum hen using fun A : Finset V => exists_list A
  let nb : (Fin r → V) → Bool → Finset V := fun S b => {x ∈ U b | ∀ i, G.Adj (S i) x}
  let A : W → (Fin r → V) → Finset V := fun v S =>
    if 0 < lam v ∧ m (lam v) ≤ (nb S (side v)).card then nb S (side v) else U (side v)
  have hAU : ∀ v S, A v S ⊆ U (side v) := by
    intro v S
    simp only [A]
    split_ifs
    · exact filter_subset _ _
    · exact subset_rfl
  have hAm : ∀ v S, m (lam v) ≤ (A v S).card := by
    intro v S
    simp only [A]
    split_ifs with h
    · exact h.2
    · exact (hm (Nat.zero_le _)).trans (hU _)
  let L : W → (Fin r → V) → ℕ → V := fun v S => enum (A v S)
  have hL : ∀ v, lam v = 0 → ∀ S S', L v S = L v S' := by
    intro v hv S S'
    simp [L, A, hv]
  have hLinj : ∀ v S, ∀ i < m (lam v), ∀ j < m (lam v), L v S i = L v S j → i = j :=
    fun v S i hi j hj h => hen _ i (hi.trans_le (hAm v S)) j (hj.trans_le (hAm v S)) h
  choose F hF using fun o => exists_run lam par hpar L hL o
  let O : Finset (W → ℕ) := Fintype.piFinset (fun w => range (m (lam w)))
  have hO : ∀ o ∈ O, ∀ w, o w < m (lam w) := by
    intro o ho w
    simpa using Fintype.mem_piFinset.1 ho w
  let Z : ℕ := ∏ w, m (lam w)
  have hZ : O.card = Z := by simp [O, Z, Fintype.card_piFinset]
  have hZpos : 0 < Z := Finset.prod_pos fun w _ => hmpos _ (hlam w)
  have hFmem : ∀ o ∈ O, ∀ v, F o v ∈ A v (fun i => F o (par v i)) := by
    intro o ho v
    rw [hF o v]
    exact henum _ _ ((hO o ho v).trans_le (hAm _ _))
  have heq : ∀ o ∈ O, ∀ o' ∈ O, F o = F o' → o = o' := by
    intro o ho o' ho' h
    funext v
    have h1 := hF o v
    have h2 := hF o' v
    rw [← h, h1] at h2
    exact hLinj v _ _ (hO o ho v) _ (hO o' ho' v) h2
  let bad : W → Finset (W → ℕ) := fun v =>
    {o ∈ O | 0 < lam v ∧ (nb (fun i => F o (par v i)) (side v)).card < m (lam v)}
  have hbadc : ∀ v, 4 * Fintype.card W * (bad v).card ≤ Z := by
    intro v
    rcases Nat.eq_zero_or_pos (lam v) with h0 | h0
    · simp [bad, h0]
    obtain ⟨k, hk⟩ : ∃ k, lam v = k + 1 := ⟨lam v - 1, by omega⟩
    have hkl : k < l := by
      have := hlam v
      omega
    let BS : Finset (Fin r → V) := {S : Fin r → V | (∀ i, S i ∈ U (!side v)) ∧
      #{x ∈ U (!!side v) | ∀ i, G.Adj (S i) x} < m (k + 1)}
    have hBS : 4 * Fintype.card W * BS.card ≤ m k ^ r := hbad (!side v) k hkl
    have hmaps : ∀ o ∈ bad v, (fun i => F o (par v i)) ∈ BS := by
      intro o ho
      simp only [bad, mem_filter] at ho
      simp only [BS, mem_filter, mem_univ, true_and, Bool.not_not]
      refine ⟨fun i => ?_, by rw [← hk]; exact ho.2.2⟩
      rw [← hside v h0 i]
      exact hAU _ _ (hFmem o ho.1 (par v i))
    have hfib : ∀ S ∈ BS, #{o ∈ bad v | (fun i => F o (par v i)) = S} * m k ^ r ≤ Z := by
      intro S _
      have h1 := fiber_count (fun w => m (lam w)) (par v) (hinj v h0)
        {o ∈ bad v | (fun i => F o (par v i)) = S}
        (fun o ho => hO o (mem_filter.1 (mem_filter.1 ho).1).1)
        (by
          intro o ho o' ho' h
          have hoO := (mem_filter.1 (mem_filter.1 ho).1).1
          have hoO' := (mem_filter.1 (mem_filter.1 ho').1).1
          apply heq o hoO o' hoO'
          funext w
          refine run_unique lam par hpar L hL o o' (F o) (F o') (hF o) (hF o') (fun _ => True)
            (fun _ _ _ _ => trivial) (fun w _ => ?_) w trivial
          by_cases hw : ∃ i, par v i = w
          · obtain ⟨i, rfl⟩ := hw
            right
            have e := (mem_filter.1 ho).2.trans (mem_filter.1 ho').2.symm
            exact congrFun e i
          · left
            exact h w (fun i hi => hw ⟨i, hi⟩))
      refine le_trans (Nat.mul_le_mul_left _ ?_) h1
      calc m k ^ r = ∏ _i : Fin r, m k := by simp
        _ ≤ ∏ i, m (lam (par v i)) := Finset.prod_le_prod fun i _ => hm (by
            have := hpar v h0 i
            omega)
    have hsum : (bad v).card * m k ^ r ≤ BS.card * Z := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun o i => F o (par v i)) (t := BS) hmaps,
        Finset.sum_mul]
      calc _ ≤ ∑ _S ∈ BS, Z := Finset.sum_le_sum hfib
        _ = BS.card * Z := by simp
    have hmk : 0 < m k ^ r := pow_pos (hmpos k hkl.le) r
    refine Nat.le_of_mul_le_mul_right ?_ hmk
    calc 4 * Fintype.card W * (bad v).card * m k ^ r
        = 4 * Fintype.card W * ((bad v).card * m k ^ r) := by ring
      _ ≤ 4 * Fintype.card W * (BS.card * Z) := Nat.mul_le_mul_left _ hsum
      _ = (4 * Fintype.card W * BS.card) * Z := by ring
      _ ≤ m k ^ r * Z := Nat.mul_le_mul_right _ hBS
      _ = Z * m k ^ r := by ring
  let coll : W × W → Finset (W → ℕ) := fun p =>
    {o ∈ O | p.1 ≠ p.2 ∧ lam p.1 ≤ lam p.2 ∧ F o p.1 = F o p.2}
  have hcollc : ∀ p, 2 * Fintype.card W ^ 2 * (coll p).card ≤ Z := by
    rintro ⟨a, b⟩
    by_cases hab : a ≠ b ∧ lam a ≤ lam b
    · have h1 := fiber_count (fun w => m (lam w)) (fun _ : Unit => b)
        (fun _ _ _ => rfl) (coll (a, b)) (fun o ho => hO o (mem_filter.1 ho).1)
        (by
          intro o ho o' ho' h
          have hoO := (mem_filter.1 ho).1
          have hoO' := (mem_filter.1 ho').1
          have ha : F o a = F o' a := by
            refine run_unique lam par hpar L hL o o' (F o) (F o') (hF o) (hF o')
              (fun w => lam w ≤ lam b ∧ w ≠ b) ?_ ?_ a ⟨hab.2, hab.1⟩
            · intro w hw hw0 i
              have := hpar w hw0 i
              refine ⟨by omega, fun h => ?_⟩
              rw [h] at this
              omega
            · intro w hw
              exact Or.inl (h w fun _ h' => hw.2 h'.symm)
          have hb : F o b = F o' b := by
            have e1 := (mem_filter.1 ho).2.2.2
            have e2 := (mem_filter.1 ho').2.2.2
            simp only at e1 e2
            rw [← e1, ← e2, ha]
          apply heq o hoO o' hoO'
          funext w
          refine run_unique lam par hpar L hL o o' (F o) (F o') (hF o) (hF o') (fun _ => True)
            (fun _ _ _ _ => trivial) (fun w _ => ?_) w trivial
          by_cases hw : b = w
          · subst hw
            exact Or.inr hb
          · exact Or.inl (h w fun _ => hw))
      have h2 : (coll (a, b)).card * m (lam b) ≤ Z := by simpa using h1
      calc 2 * Fintype.card W ^ 2 * (coll (a, b)).card
          ≤ m (lam b) * (coll (a, b)).card :=
            Nat.mul_le_mul_right _ (hbig.trans (hm (hlam b)))
        _ = (coll (a, b)).card * m (lam b) := by ring
        _ ≤ Z := h2
    · have : coll (a, b) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        rintro o _ ⟨h1, h2, _⟩
        exact hab ⟨h1, h2⟩
      simp [this]
  have hex : ∃ o ∈ O, (∀ v, o ∉ bad v) ∧ ∀ p, o ∉ coll p := by
    by_contra hcon
    push Not at hcon
    have hsub : O ⊆ (univ.biUnion bad) ∪ (univ.biUnion coll) := by
      intro o ho
      rw [mem_union, mem_biUnion, mem_biUnion]
      by_cases h : ∀ v, o ∉ bad v
      · obtain ⟨p, hp⟩ := hcon o ho h
        exact Or.inr ⟨p, mem_univ _, hp⟩
      · push Not at h
        obtain ⟨v, hv⟩ := h
        exact Or.inl ⟨v, mem_univ _, hv⟩
    have h1 : Z ≤ ∑ v, (bad v).card + ∑ p, (coll p).card := by
      rw [← hZ]
      exact (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add card_biUnion_le card_biUnion_le))
    have h2 : 4 * Fintype.card W * ∑ v, (bad v).card ≤ Fintype.card W * Z := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ _v : W, Z := Finset.sum_le_sum fun v _ => hbadc v
        _ = Fintype.card W * Z := by simp
    have h3 : 2 * Fintype.card W ^ 2 * ∑ p, (coll p).card ≤ Fintype.card W ^ 2 * Z := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ _p : W × W, Z := Finset.sum_le_sum fun p _ => hcollc p
        _ = Fintype.card W ^ 2 * Z := by simp [sq]
    have h4 : 0 < Fintype.card W ^ 2 * Z := by positivity
    have h5 := Nat.mul_le_mul_left (4 * Fintype.card W ^ 2) h1
    have h6 := Nat.mul_le_mul_left (Fintype.card W) h2
    nlinarith [h3, h4, h5, h6]
  obtain ⟨o, ho, hgood, hnc⟩ := hex
  refine ⟨F o, ?_, ?_⟩
  · intro a b h
    by_contra hne
    rcases le_total (lam a) (lam b) with hl | hl
    · exact hnc (a, b) (mem_filter.2 ⟨ho, hne, hl, h⟩)
    · exact hnc (b, a) (mem_filter.2 ⟨ho, fun h' => hne h'.symm, hl, h.symm⟩)
  · intro v hv i
    have h1 : m (lam v) ≤ (nb (fun i => F o (par v i)) (side v)).card := by
      by_contra h
      exact hgood v (mem_filter.2 ⟨ho, hv, not_le.1 h⟩)
    have h2 := hFmem o ho v
    simp only [A] at h2
    rw [ite_eq_left ⟨hv, h1⟩] at h2
    exact (mem_filter.1 h2).2 i

theorem exists_parents {q r l : ℕ} (H : SimpleGraph (Fin q)) (hb : H.IsBipartite)
    (hd : DepthAtMost H r l) :
    ∃ (lam : Fin q ⊕ (Bool × Fin r) → ℕ) (side : Fin q ⊕ (Bool × Fin r) → Bool)
      (par : Fin q ⊕ (Bool × Fin r) → Fin r → Fin q ⊕ (Bool × Fin r)),
      (∀ v, lam v ≤ l) ∧ (∀ v, 0 < lam v → Function.Injective (par v)) ∧
      (∀ v, 0 < lam v → ∀ i, lam (par v i) < lam v) ∧
      (∀ v, 0 < lam v → ∀ i, side (par v i) = !side v) ∧
      ∀ a b, H.Adj a b → (0 < lam (.inl a) ∧ ∃ i, par (.inl a) i = .inl b) ∨
        (0 < lam (.inl b) ∧ ∃ i, par (.inl b) i = .inl a) := by
  classical
  obtain ⟨lam, hl, hne, hr⟩ := hd
  obtain ⟨c⟩ := hb
  let lam' : Fin q ⊕ (Bool × Fin r) → ℕ := Sum.elim lam (fun _ => 0)
  let side' : Fin q ⊕ (Bool × Fin r) → Bool := Sum.elim (fun a => decide (c a = 0)) Prod.fst
  have hpar : ∀ v : Fin q ⊕ (Bool × Fin r), ∃ p : Fin r → Fin q ⊕ (Bool × Fin r), 0 < lam' v →
      Function.Injective p ∧ (∀ i, lam' (p i) < lam' v ∧ side' (p i) = !side' v) ∧
      ∀ a b, v = .inl a → H.Adj a b → lam b < lam a → ∃ i, p i = .inl b := by
    intro v
    by_cases hv : 0 < lam' v
    swap
    · exact ⟨fun i => .inr (true, i), fun h => absurd h hv⟩
    rcases v with a | x
    swap
    · simp [lam'] at hv
    let P : Finset (Fin q ⊕ (Bool × Fin r)) :=
      ({b | H.Adj a b ∧ lam b < lam a} : Finset (Fin q)).image Sum.inl
    let T : Finset (Fin q ⊕ (Bool × Fin r)) := {w | lam' w < lam' (.inl a) ∧
      side' w = !side' (.inl a)}
    have hPT : P ⊆ T := by
      intro w hw
      simp only [P, mem_image, mem_filter, mem_univ, true_and] at hw
      obtain ⟨b, ⟨hab, hlt⟩, rfl⟩ := hw
      simp only [T, mem_filter, mem_univ, true_and]
      refine ⟨hlt, ?_⟩
      have h1 : c a ≠ c b := c.valid hab
      simp only [side', Sum.elim_inl]
      generalize c a = x at h1
      generalize c b = y at h1
      revert x y
      decide
    have hPc : P.card ≤ r := by
      rw [card_image_of_injective _ Sum.inl_injective]
      refine le_trans (le_of_eq ?_) (hr a)
      rw [← Set.ncard_coe_finset]
      congr 1
      ext b
      simp
    have hTc : r ≤ T.card := by
      have h1 : r ≤ (univ.image (fun i : Fin r =>
          (Sum.inr (!side' (.inl a), i) : Fin q ⊕ (Bool × Fin r)))).card := by
        rw [card_image_of_injective]
        · simp
        · intro i j h
          simpa using h
      refine h1.trans (card_le_card ?_)
      intro w hw
      obtain ⟨i, _, rfl⟩ := mem_image.1 hw
      simp only [T, mem_filter, mem_univ, true_and]
      exact ⟨hv, rfl⟩
    obtain ⟨Q, hPQ, hQT, hQ⟩ := exists_subsuperset_card_eq hPT hPc hTc
    let e := Q.equivFinOfCardEq hQ
    refine ⟨fun i => (e.symm i : Fin q ⊕ (Bool × Fin r)), fun _ => ⟨?_, ?_, ?_⟩⟩
    · intro i j h
      exact e.symm.injective (Subtype.ext h)
    · intro i
      have := hQT (e.symm i).2
      simpa only [T, mem_filter, mem_univ, true_and] using this
    · intro a' b ha hab hlt
      obtain rfl : a = a' := Sum.inl_injective ha
      have hb : (Sum.inl b : Fin q ⊕ (Bool × Fin r)) ∈ Q := by
        apply hPQ
        simp only [P, mem_image, mem_filter, mem_univ, true_and]
        exact ⟨b, ⟨hab, hlt⟩, rfl⟩
      exact ⟨e ⟨_, hb⟩, by simp⟩
  choose par hp using hpar
  refine ⟨lam', side', par, ?_, fun v hv => (hp v hv).1, fun v hv i => ((hp v hv).2.1 i).1,
    fun v hv i => ((hp v hv).2.1 i).2, ?_⟩
  · rintro (a | x)
    · exact hl a
    · exact Nat.zero_le _
  · intro a b hab
    rcases lt_or_gt_of_ne (hne a b hab) with h | h
    · right
      have h0 : 0 < lam' (.inl b) := lt_of_le_of_lt (Nat.zero_le _) h
      exact ⟨h0, (hp _ h0).2.2 b a rfl hab.symm h⟩
    · left
      have h0 : 0 < lam' (.inl a) := lt_of_le_of_lt (Nat.zero_le _) h
      exact ⟨h0, (hp _ h0).2.2 a b rfl hab h⟩

theorem embed_graph {V : Type v} [Fintype V] [Nonempty V] [DecidableEq V] {q r l : ℕ} (hr : 0 < r)
    (H : SimpleGraph (Fin q)) (hb : H.IsBipartite) (hd : DepthAtMost H r l)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Bool → Finset V) (m : ℕ → ℕ) (hm : Antitone m) (hU : ∀ b, m 0 ≤ (U b).card)
    (hbad : ∀ b, ∀ k < l, 4 * (q + 2 * r) * #{S : Fin r → V | (∀ i, S i ∈ U b) ∧
      #{x ∈ U (!b) | ∀ i, G.Adj (S i) x} < m (k + 1)} ≤ m k ^ r)
    (hbig : 2 * (q + 2 * r) ^ 2 ≤ m l) : H ⊑ G := by
  obtain ⟨lam, side, par, h1, h2, h3, h4, h5⟩ := exists_parents H hb hd
  have hc : Fintype.card (Fin q ⊕ (Bool × Fin r)) = q + 2 * r := by simp
  have : Nonempty (Fin q ⊕ (Bool × Fin r)) := ⟨.inr (true, ⟨0, hr⟩)⟩
  obtain ⟨f, hf, hadj⟩ := embed G r l lam side par h1 h2 h3 h4 U m hm hU
    (by rw [hc]; exact hbad) (by rw [hc]; exact hbig)
  refine ⟨⟨⟨fun a => f (.inl a), ?_⟩, ?_⟩⟩
  · intro a b hab
    rcases h5 a b hab with ⟨h0, i, hi⟩ | ⟨h0, i, hi⟩
    · have := hadj _ h0 i
      rw [hi] at this
      exact this.symm
    · have := hadj _ h0 i
      rwa [hi] at this
  · intro a b h
    exact Sum.inl_injective (hf h)

def common {V : Type v} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ}
    (T : Fin s → V) : Finset V := {x | ∀ i, G.Adj (T i) x}

noncomputable def badCount {V : Type v} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) (A B : Finset V) (x : ℝ) : ℕ :=
  #{R : Fin r → V | (∀ i, R i ∈ A) ∧ (#{y ∈ B | ∀ i, G.Adj (R i) y} : ℝ) < x}

theorem card_tuples {V : Type v} [Fintype V] [DecidableEq V] (A : Finset V) (t : ℕ) :
    #{T : Fin t → V | ∀ i, T i ∈ A} = #A ^ t := by
  have h : ({T : Fin t → V | ∀ i, T i ∈ A} : Finset (Fin t → V)) =
      Fintype.piFinset fun _ => A := by
    ext T
    simp
  rw [h, Fintype.card_piFinset_const]

theorem jensen {ι : Type u} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (c : ℝ) (hc : 0 ≤ c) (h : (#s : ℝ) * c ≤ ∑ i ∈ s, f i) (t : ℕ) :
    (#s : ℝ) * c ^ (t + 1) ≤ ∑ i ∈ s, f i ^ (t + 1) := by
  have hN : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have h1 := pow_sum_le_card_mul_sum_pow hf t
  have h2 : ((#s : ℝ) * c) ^ (t + 1) ≤ (∑ i ∈ s, f i) ^ (t + 1) :=
    pow_le_pow_left₀ (by positivity) h _
  have h3 : (#s : ℝ) ^ t * (#s * c ^ (t + 1)) ≤ (#s : ℝ) ^ t * ∑ i ∈ s, f i ^ (t + 1) := by
    calc _ = ((#s : ℝ) * c) ^ (t + 1) := by ring
      _ ≤ _ := h2.trans h1
  exact le_of_mul_le_mul_left h3 (by positivity)

theorem sum_common {V : Type v} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) :
    ∑ T : Fin t → V, #(common G T) = ∑ v, G.degree v ^ t := by
  simp only [common, card_filter]
  rw [sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← card_filter, ← G.card_neighborFinset_eq_degree, ← card_tuples]
  congr 1
  ext T
  simp [G.adj_comm]

theorem joined_lower {V : Type v} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ) (hp : 0 ≤ p)
    (he : 2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) ^ 2 * p) (t : ℕ) (ht : 0 < t) :
    (Fintype.card V : ℝ) ^ t * (Fintype.card V * p ^ t) ^ t ≤
      ∑ T : Fin t → V, (#(common G T) : ℝ) ^ t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have h1 : ∑ v, (G.degree v : ℝ) = (Fintype.card V : ℝ) * (Fintype.card V * p) := by
    have := G.sum_degrees_eq_twice_card_edges
    have h' : ∑ v, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by exact_mod_cast this
    rw [h', he]
    ring
  have h2 := jensen (univ : Finset V) univ_nonempty (fun v => (G.degree v : ℝ))
    (fun _ _ => by positivity) (Fintype.card V * p) (by positivity)
    (by rw [h1, card_univ]) s
  have h3 : ∑ T : Fin (s + 1) → V, (#(common G T) : ℝ) = ∑ v, (G.degree v : ℝ) ^ (s + 1) := by
    exact_mod_cast sum_common G (s + 1)
  have h4 := jensen (univ : Finset (Fin (s + 1) → V)) univ_nonempty
    (fun T => (#(common G T) : ℝ)) (fun _ _ => by positivity)
    (Fintype.card V * p ^ (s + 1)) (by positivity)
    (by
      rw [h3]
      refine le_trans (le_of_eq ?_) h2
      simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      ring) s
  simpa using h4

theorem small_sum {V : Type v} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : ℝ) (hx : 0 ≤ x) (t : ℕ) :
    ∑ S : Fin t → V, ∑ T : Fin t → V,
      (if (∀ i j, G.Adj (S i) (T j)) ∧ (#(common G T) : ℝ) < x then (1 : ℝ) else 0) ≤
      (Fintype.card V : ℝ) ^ t * x ^ t := by
  rw [sum_comm]
  calc _ ≤ ∑ _T : Fin t → V, x ^ t := by
        refine Finset.sum_le_sum fun T _ => ?_
        by_cases h : (#(common G T) : ℝ) < x
        · simp only [h, and_true]
          rw [Finset.sum_boole]
          have h1 : #{S : Fin t → V | ∀ i j, G.Adj (S i) (T j)} = #(common G T) ^ t := by
            rw [← card_tuples]
            congr 1
            ext S
            simp [common, G.adj_comm]
          rw [h1, Nat.cast_pow]
          exact pow_le_pow_left₀ (by positivity) h.le _
        · simp only [h, and_false]
          simpa using pow_nonneg hx t
    _ = _ := by simp

theorem bad_sum {V : Type v} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : ℝ) (hx : 0 ≤ x) (t r : ℕ) :
    ∑ S : Fin t → V, ∑ T : Fin t → V, (if ∀ i j, G.Adj (S i) (T j) then
      (badCount G r (common G T) (common G S) x : ℝ) else 0) ≤
      (Fintype.card V : ℝ) ^ t * (Fintype.card V : ℝ) ^ r * x ^ t := by
  have h1 : ∀ S T : Fin t → V, (if ∀ i j, G.Adj (S i) (T j) then
      (badCount G r (common G T) (common G S) x : ℝ) else 0) =
      ∑ R : Fin r → V, if (∀ i j, G.Adj (S i) (T j)) ∧ (∀ i, R i ∈ common G T) ∧
        (#{y ∈ common G S | ∀ i, G.Adj (R i) y} : ℝ) < x then (1 : ℝ) else 0 := by
    intro S T
    by_cases h : ∀ i j, G.Adj (S i) (T j)
    · simp only [h, implies_true, true_and, ite_true]
      rw [Finset.sum_boole, badCount]
    · simp only [h, false_and, ite_false, Finset.sum_const_zero]
  simp only [h1]
  calc _ ≤ ∑ _S : Fin t → V, ∑ _R : Fin r → V, x ^ t := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [sum_comm]
        refine Finset.sum_le_sum fun R _ => ?_
        by_cases h : (#{y ∈ common G S | ∀ i, G.Adj (R i) y} : ℝ) < x
        · rw [Finset.sum_boole]
          refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.le t)
          rw [← Nat.cast_pow, ← card_tuples]
          refine Nat.cast_le.2 (card_le_card fun T hT => ?_)
          simp only [mem_filter, mem_univ, true_and, common] at hT ⊢
          exact fun j => ⟨fun i => hT.1 i j, fun i => (hT.2.1 i j).symm⟩
        · simp only [h, and_false, ite_false]
          simpa using pow_nonneg hx t
    _ = _ := by
      simp
      ring

theorem select {V : Type v} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A x0 : ℝ) (x : ℕ → ℝ) (l t r : ℕ) (hl : 0 < l) (hA : 0 < A)
    (hx0 : 0 ≤ x0) (hx : ∀ k, 0 < x k) (hG : A ≤ ∑ T : Fin t → V, (#(common G T) : ℝ) ^ t)
    (hsmall : 4 * ((Fintype.card V : ℝ) ^ t * x0 ^ t) < A) :
    ∃ U : Bool → Finset V, (∀ b, x0 ≤ #(U b)) ∧ ∀ b, ∀ k < l,
      (badCount G r (U b) (U (!b)) (x k) : ℝ) * A ≤
        4 * l * ((Fintype.card V : ℝ) ^ t * (Fintype.card V : ℝ) ^ r * x k ^ t) := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  let y : ℕ → ℝ := fun k => (Fintype.card V : ℝ) ^ t * (Fintype.card V : ℝ) ^ r * x k ^ t
  have hy : ∀ k, 0 < y k := fun k => by
    have := hx k
    positivity
  let a : ℕ → ℝ := fun k => A / (4 * l * y k)
  have ha : ∀ k, 0 < a k := fun k => by
    have := hy k
    positivity
  let f : (Fin t → V) → (Fin t → V) → ℝ := fun S T =>
    (if (∀ i j, G.Adj (S i) (T j)) ∧ (#(common G T) : ℝ) < x0 then (1 : ℝ) else 0) +
      ∑ k ∈ range l, a k * (if ∀ i j, G.Adj (S i) (T j) then
        (badCount G r (common G T) (common G S) (x k) : ℝ) else 0)
  have hb0 : ∀ S T k, 0 ≤ a k * (if ∀ i j, G.Adj (S i) (T j) then
        (badCount G r (common G (s := t) T) (common G (s := t) S) (x k) : ℝ) else 0) := by
    intro S T k
    refine mul_nonneg (ha k).le ?_
    split_ifs <;> positivity
  have hf0 : ∀ S T, 0 ≤ f S T := by
    intro S T
    refine add_nonneg ?_ (Finset.sum_nonneg fun k _ => hb0 S T k)
    split_ifs <;> norm_num
  have hfsum : ∑ S, ∑ T, f S T ≤ (Fintype.card V : ℝ) ^ t * x0 ^ t + A / 4 := by
    simp only [f, Finset.sum_add_distrib]
    refine add_le_add (small_sum G x0 hx0 t) ?_
    have h1 : ∑ S : Fin t → V, ∑ T : Fin t → V, ∑ k ∈ range l,
        a k * (if ∀ i j, G.Adj (S i) (T j) then
          (badCount G r (common G T) (common G S) (x k) : ℝ) else 0) =
        ∑ k ∈ range l, a k * ∑ S : Fin t → V, ∑ T : Fin t → V,
          (if ∀ i j, G.Adj (S i) (T j) then
            (badCount G r (common G T) (common G S) (x k) : ℝ) else 0) := by
      simp only [Finset.mul_sum]
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      rw [sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [sum_comm]
    rw [h1]
    calc _ ≤ ∑ k ∈ range l, a k * y k := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (bad_sum G (x k) (hx k).le t r) (ha k).le
      _ = ∑ _k ∈ range l, A / (4 * l) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have := (hy k).ne'
          simp only [a]
          field_simp
      _ = A / 4 := by
          simp only [Finset.sum_const, card_range, nsmul_eq_mul]
          field_simp
  have hJ : ∑ S : Fin t → V, ∑ T : Fin t → V,
      (if ∀ i j, G.Adj (S i) (T j) then (1 : ℝ) else 0) =
      ∑ T : Fin t → V, (#(common G T) : ℝ) ^ t := by
    rw [sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_boole, ← Nat.cast_pow, ← card_tuples]
    congr 2
    ext S
    simp [common, G.adj_comm]
  have hlt : ∑ S, ∑ T, (f S T + f T S) < ∑ S : Fin t → V, ∑ T : Fin t → V,
      (if ∀ i j, G.Adj (S i) (T j) then (1 : ℝ) else 0) := by
    rw [hJ]
    simp only [Finset.sum_add_distrib]
    have h2 : ∑ S, ∑ T, f T S = ∑ S, ∑ T, f S T := sum_comm
    rw [h2]
    linarith
  obtain ⟨S, _, hS⟩ := Finset.exists_lt_of_sum_lt hlt
  obtain ⟨T, _, hT⟩ := Finset.exists_lt_of_sum_lt hS
  have hjoin : ∀ i j, G.Adj (S i) (T j) := by
    by_contra h
    rw [ite_eq_right h] at hT
    linarith [hf0 S T, hf0 T S]
  rw [ite_eq_left hjoin] at hT
  have key : ∀ S T : Fin t → V, (∀ i j, G.Adj (S i) (T j)) → f S T < 1 →
      x0 ≤ #(common G T) ∧ ∀ k < l, (badCount G r (common G T) (common G S) (x k) : ℝ) * A ≤
        4 * l * y k := by
    intro S T h h1
    have hs := Finset.sum_nonneg fun k (_ : k ∈ range l) => hb0 S T k
    constructor
    · by_contra hc
      simp only [f] at h1
      rw [ite_eq_left ⟨h, not_le.1 hc⟩] at h1
      linarith
    · intro k hk
      have h2 := Finset.single_le_sum (fun k (_ : k ∈ range l) => hb0 S T k) (mem_range.2 hk)
      have h3 : 0 ≤ (if (∀ i j, G.Adj (S i) (T j)) ∧ (#(common G T) : ℝ) < x0
          then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      simp only [f] at h1
      have h4 : a k * (badCount G r (common G T) (common G S) (x k) : ℝ) ≤ 1 := by
        rw [ite_eq_left h] at h2
        linarith
      have h5 : 0 < 4 * l * y k := by
        have := hy k
        positivity
      simp only [a] at h4
      rw [div_mul_eq_mul_div, div_le_one h5] at h4
      linarith
  have k1 := key S T hjoin (by linarith [hf0 T S])
  have k2 := key T S (fun i j => (hjoin j i).symm) (by linarith [hf0 S T])
  refine ⟨fun b => if b then common G T else common G S, ?_, ?_⟩
  · rintro (_ | _)
    · simpa using k2.1
    · simpa using k1.1
  · rintro (_ | _) k hk
    · simpa using k2.2 k hk
    · simpa using k1.2 k hk

theorem contains_of_dense {q r l n : ℕ} (hr : 0 < r) (hl : 0 < l) (hn : 0 < n)
    (H : SimpleGraph (Fin q)) (hb : H.IsBipartite) (hd : DepthAtMost H r l)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (he : 2 * (#G.edgeFinset : ℝ) = (n : ℝ) ^ 2 * p)
    (hbig : 32 * l * ((q : ℝ) + 2 * r) ^ 3 ≤ n * p ^ ((4 - 2 / 2 ^ l) * r : ℝ)) : H ⊑ G := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hq : (0 : ℝ) ≤ q := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (q : ℝ) + 2 * r := ⟨_, rfl⟩
  have hc2 : 2 ≤ c := by linarith
  rw [← hc] at hbig
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 16 * l * c := ⟨_, rfl⟩
  have hK4 : 4 ≤ K := by nlinarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = n * p ^ (4 * r) / K := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = K / 4 * (p ^ (2 * r))⁻¹ := ⟨_, rfl⟩
  have hinv : 1 ≤ (p ^ (2 * r))⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hp0.le hp1)
  have hyinv : (p ^ (2 * r))⁻¹ ≤ y := by
    rw [hy]
    nlinarith
  have hy1 : 1 ≤ y := hinv.trans hyinv
  have hy0 : 0 < y := by linarith
  let x : ℕ → ℝ := fun k => w * y ^ ((1 / 2 : ℝ) ^ k)
  have hxpos : ∀ k, 0 < x k := fun k => by
    have := Real.rpow_pos_of_pos hy0 ((1 / 2 : ℝ) ^ k)
    positivity
  have hx2 : ∀ k, x (k + 1) ^ 2 = w * x k := by
    intro k
    have h1 : y ^ ((1 / 2 : ℝ) ^ (k + 1)) * y ^ ((1 / 2 : ℝ) ^ (k + 1)) =
        y ^ ((1 / 2 : ℝ) ^ k) := by
      rw [← Real.rpow_add hy0]
      congr 1
      ring
    calc x (k + 1) ^ 2 = w * w * (y ^ ((1 / 2 : ℝ) ^ (k + 1)) * y ^ ((1 / 2 : ℝ) ^ (k + 1))) := by
          simp only [x]
          ring
      _ = w * x k := by
          rw [h1]
          simp only [x]
          ring
  have hanti : Antitone x := antitone_nat_of_succ_le fun k => by
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy1 ?_) hw0.le
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
  have hx0 : x 0 = n * p ^ (2 * r) / 4 := by
    have hpp : p ^ (4 * r) = p ^ (2 * r) * p ^ (2 * r) := by
      rw [← pow_add]
      congr 1
      ring
    have hKne : K ≠ 0 := by positivity
    have hpne : p ^ (2 * r) ≠ 0 := by positivity
    simp only [x, pow_zero, Real.rpow_one]
    rw [hw, hy, hpp]
    field_simp
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = n * p ^ (2 * r) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have hlow := joined_lower G p hp0.le (by simpa using he) (2 * r) (by omega)
  simp only [Fintype.card_fin] at hlow
  rw [← hM] at hlow
  have hApos : 0 < (n : ℝ) ^ (2 * r) * M ^ (2 * r) := by positivity
  obtain ⟨U, hU, hB⟩ := select G ((n : ℝ) ^ (2 * r) * M ^ (2 * r)) (x 0) (fun k => x (k + 1)) l
    (2 * r) r hl hApos (hxpos 0).le (fun k => hxpos _) hlow (by
      rw [hx0, ← hM, div_pow, Fintype.card_fin]
      have h16 : (4 : ℝ) ^ 2 ≤ 4 ^ (2 * r) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [mul_div_assoc', mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith)
  refine embed_graph hr H hb hd G U (fun k => ⌈x k⌉₊) (fun i j h => Nat.ceil_mono (hanti h))
    (fun b => Nat.ceil_le.2 (hU b)) ?_ ?_
  · intro b k hk
    have h1 := hB b k hk
    simp only [Fintype.card_fin] at h1
    have hcount : #{S : Fin r → Fin n | (∀ i, S i ∈ U b) ∧
        #{z ∈ U (!b) | ∀ i, G.Adj (S i) z} < ⌈x (k + 1)⌉₊} =
        badCount G r (U b) (U (!b)) (x (k + 1)) := by
      simp only [badCount, Nat.lt_ceil]
    rw [hcount]
    generalize badCount G r (U b) (U (!b)) (x (k + 1)) = B at h1
    have h2 : (n : ℝ) ^ (2 * r) * (n : ℝ) ^ r * x (k + 1) ^ (2 * r) =
        (n : ℝ) ^ (2 * r) * M ^ (2 * r) * (x k ^ r / K ^ r) := by
      have e0 : x (k + 1) ^ (2 * r) = w ^ r * x k ^ r := by rw [pow_mul, hx2, mul_pow]
      have e1 : w ^ r = (n : ℝ) ^ r * (p ^ (2 * r)) ^ (2 * r) / K ^ r := by
        rw [hw, div_pow, mul_pow, ← pow_mul, ← pow_mul]
        congr 3
        ring
      have e2 : (n : ℝ) ^ (2 * r) = (n : ℝ) ^ r * (n : ℝ) ^ r := by
        rw [← pow_add]
        congr 1
        ring
      have e3 : M ^ (2 * r) = (n : ℝ) ^ (2 * r) * (p ^ (2 * r)) ^ (2 * r) := by rw [hM, mul_pow]
      rw [e0, e1, e3, e2]
      ring
    have h3 : (B : ℝ) ≤ 4 * l * (x k ^ r / K ^ r) := by
      rw [h2] at h1
      refine le_of_mul_le_mul_right ?_ hApos
      linarith
    have hKr : K ≤ K ^ r := le_self_pow₀ (by linarith) hr.ne'
    have hxr : 0 < x k ^ r := pow_pos (hxpos k) r
    have h4 : (B : ℝ) ≤ 4 * l * (x k ^ r / K) := by
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact div_le_div_of_nonneg_left hxr.le (by positivity) hKr
    have h5 : 4 * c * (B : ℝ) ≤ x k ^ r := by
      calc 4 * c * (B : ℝ) ≤ 4 * c * (4 * l * (x k ^ r / K)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = x k ^ r := by
            rw [hK]
            field_simp
            norm_num
    have h6 : x k ^ r ≤ (⌈x k⌉₊ : ℝ) ^ r := pow_le_pow_left₀ (hxpos k).le (Nat.le_ceil _) r
    have h7 := h5.trans h6
    rw [hc] at h7
    exact_mod_cast h7
  · have h1 : p ^ (4 * r) * (p ^ (2 * r))⁻¹ ^ ((1 / 2 : ℝ) ^ l) =
        p ^ ((4 - 2 / 2 ^ l) * r : ℝ) := by
      rw [← Real.rpow_natCast p (4 * r), ← Real.rpow_natCast p (2 * r), ← Real.rpow_neg hp0.le,
        ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
      congr 1
      push_cast
      rw [one_div, inv_pow]
      ring
    have h2 : n * p ^ ((4 - 2 / 2 ^ l) * r : ℝ) / K ≤ x l := by
      calc _ = w * (p ^ (2 * r))⁻¹ ^ ((1 / 2 : ℝ) ^ l) := by
            rw [← h1, hw]
            ring
        _ ≤ x l := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hyinv (by positivity)) hw0.le
    have h3 : 2 * c ^ 2 ≤ n * p ^ ((4 - 2 / 2 ^ l) * r : ℝ) / K := by
      rw [le_div_iff₀ (by linarith), hK]
      calc _ = 32 * l * c ^ 3 := by ring
        _ ≤ _ := hbig
    have h4 := (h3.trans h2).trans (Nat.le_ceil (x l))
    rw [hc] at h4
    exact_mod_cast h4

theorem depth_bound_explicit {q r l n : ℕ} (hr : 0 < r) (hl : 0 < l) (hn : 0 < n)
    (H : SimpleGraph (Fin q)) (hb : H.IsBipartite) (hd : DepthAtMost H r l) :
    (extremalNumber n H : ℝ) ≤ 16 * l * ((q : ℝ) + 2 * r) ^ 3 *
      (n : ℝ) ^ ((2 : ℝ) - 1 / ((4 - 2 / 2 ^ l) * r)) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hq : (0 : ℝ) ≤ q := by positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 16 * l * ((q : ℝ) + 2 * r) ^ 3 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (4 - 2 / 2 ^ l) * r := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by
    have h1 : (2 : ℝ) ^ 1 ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl
    have h2 : (2 : ℝ) / 2 ^ l ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    rw [hD]
    nlinarith
  have hC1 : 1 ≤ C := by
    have h1 : (1 : ℝ) ≤ ((q : ℝ) + 2 * r) ^ 3 := one_le_pow₀ (by linarith)
    rw [hC]
    nlinarith
  rw [← hC, ← hD]
  have hnn : 0 ≤ C * (n : ℝ) ^ ((2 : ℝ) - 1 / D) := by positivity
  have hiff := extremalNumber_le_iff_of_nonneg (V := Fin n) H hnn
  rw [Fintype.card_fin] at hiff
  rw [hiff]
  intro G _ hfree
  by_contra hcon
  push Not at hcon
  apply hfree
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2 * (#G.edgeFinset : ℝ) / (n : ℝ) ^ 2 := ⟨_, rfl⟩
  have he : 2 * (#G.edgeFinset : ℝ) = (n : ℝ) ^ 2 * p := by
    rw [hp]
    field_simp
  have hple : 2 * C * (n : ℝ) ^ (-(1 / D)) ≤ p := by
    rw [hp, le_div_iff₀ (by positivity)]
    have h1 : (n : ℝ) ^ (-(1 / D)) * (n : ℝ) ^ 2 = (n : ℝ) ^ ((2 : ℝ) - 1 / D) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hN]
      congr 1
      push_cast
      ring
    rw [mul_assoc, h1]
    linarith
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hple
  have hp1 : p ≤ 1 := by
    have h1 : 2 * #G.edgeFinset ≤ n ^ 2 := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      calc ∑ v, G.degree v ≤ ∑ _v : Fin n, n := Finset.sum_le_sum fun v _ => by
            simpa using (G.degree_lt_card_verts v).le
        _ = n ^ 2 := by simp [sq]
    rw [hp, div_le_one (by positivity)]
    exact_mod_cast h1
  refine contains_of_dense hr hl hn H hb hd G p hp0 hp1 he ?_
  rw [← hD]
  have h1 : (2 * C * (n : ℝ) ^ (-(1 / D))) ^ D ≤ p ^ D :=
    Real.rpow_le_rpow (by positivity) hple (by linarith)
  have h2 : ((n : ℝ) ^ (-(1 / D))) ^ D = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_mul hN.le, ← Real.rpow_neg_one]
    congr 1
    field_simp
  have h3 : 2 * C ≤ (2 * C) ^ D := by
    calc 2 * C = (2 * C) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (2 * C) ^ D := Real.rpow_le_rpow_of_exponent_le (by linarith) hD1
  rw [Real.mul_rpow (by positivity) (by positivity), h2] at h1
  calc 32 * l * ((q : ℝ) + 2 * r) ^ 3 = 2 * C := by
        rw [hC]
        ring
    _ ≤ (2 * C) ^ D := h3
    _ = n * ((2 * C) ^ D * (n : ℝ)⁻¹) := by field_simp
    _ ≤ n * p ^ D := mul_le_mul_of_nonneg_left h1 hN.le

theorem depth_of_degenerate {V : Type u} [DecidableEq V] (H : SimpleGraph V) (r : ℕ)
    (hd : IsDegenerate H r) : ∀ (k : ℕ) (s : Finset V), #s = k → ∃ lam : V → ℕ,
      (∀ v ∈ s, lam v < k) ∧ (∀ u ∈ s, ∀ v ∈ s, lam u = lam v → u = v) ∧
      ∀ v ∈ s, {u | u ∈ s ∧ H.Adj v u ∧ lam u < lam v}.ncard ≤ r := by
  intro k
  induction k with
  | zero =>
    intro s hs
    rw [card_eq_zero] at hs
    subst hs
    exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | succ k ih =>
    intro s hs
    obtain ⟨v, hv, hvr⟩ := hd s (card_pos.1 (by omega))
    obtain ⟨lam, h1, h2, h3⟩ := ih (s.erase v) (by rw [card_erase_of_mem hv]; omega)
    have hne : ∀ u ∈ s, u ≠ v → Function.update lam v k u = lam u ∧ lam u < k ∧
        u ∈ s.erase v := by
      intro u hu huv
      have hm : u ∈ s.erase v := mem_erase.2 ⟨huv, hu⟩
      exact ⟨Function.update_of_ne huv _ _, h1 u hm, hm⟩
    refine ⟨Function.update lam v k, ?_, ?_, ?_⟩
    · intro u hu
      by_cases huv : u = v
      · subst huv
        simp
      · obtain ⟨e, h, _⟩ := hne u hu huv
        omega
    · intro a ha b hb hab
      by_cases hav : a = v
      · by_cases hbv : b = v
        · rw [hav, hbv]
        · obtain ⟨e, h, _⟩ := hne b hb hbv
          rw [e, hav, Function.update_self] at hab
          omega
      · obtain ⟨e, h, hm⟩ := hne a ha hav
        by_cases hbv : b = v
        · rw [e, hbv, Function.update_self] at hab
          omega
        · obtain ⟨e', h', hm'⟩ := hne b hb hbv
          exact h2 a hm b hm' (by rw [← e, ← e', hab])
    · intro u hu
      by_cases huv : u = v
      · subst huv
        refine le_trans (Set.ncard_le_ncard ?_ ?_) hvr
        · exact fun w hw => ⟨hw.1, hw.2.1⟩
        · exact s.finite_toSet.subset fun w hw => hw.1
      · obtain ⟨e, h, hm⟩ := hne u hu huv
        refine le_trans (Set.ncard_le_ncard ?_ ?_) (h3 u hm)
        · rintro w ⟨hw, hadj, hlt⟩
          have hwv : w ≠ v := by
            rintro rfl
            rw [e, Function.update_self] at hlt
            omega
          obtain ⟨e', _, hm'⟩ := hne w hw hwv
          rw [e, e'] at hlt
          exact ⟨hm', hadj, hlt⟩
        · exact (s.erase v).finite_toSet.subset fun w hw => hw.1

theorem depth_bound (r : ℕ) (hr : 0 < r) :
    (∀ l h : ℕ, 0 < l → 0 < h → ∃ C : ℝ, 0 < C ∧ ∀ H : SimpleGraph (Fin h),
      H.IsBipartite → DepthAtMost H r l → ∀ n : ℕ, 0 < n →
        (extremalNumber n H : ℝ) ≤
          C * (n : ℝ) ^ ((2 : ℝ) - 1 / ((4 - 2 / 2 ^ l) * r))) ∧
    ∀ (q : ℕ) (H : SimpleGraph (Fin q)), H.IsBipartite → IsDegenerate H r →
      ∃ ε : ℝ, 0 < ε ∧ Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) - 1 / (4 * r) - ε)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨?_, ?_⟩
  · intro l h hl _
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
    exact ⟨16 * l * ((h : ℝ) + 2 * r) ^ 3, by positivity,
      fun H hb hd n hn => depth_bound_explicit hr hl hn H hb hd⟩
  · intro q H hb hd
    obtain ⟨lam, h1, h2, h3⟩ := depth_of_degenerate H r hd q univ (by simp)
    have hdepth : DepthAtMost H r (q + 1) := by
      refine ⟨lam, fun v => (h1 v (mem_univ v)).le.trans (Nat.le_succ q), ?_, ?_⟩
      · intro u v huv h
        exact huv.ne (h2 u (mem_univ u) v (mem_univ v) h)
      · intro v
        simpa using h3 v (mem_univ v)
    have hpow : (0 : ℝ) < 2 / 2 ^ (q + 1) := by positivity
    have hpow1 : (2 : ℝ) / 2 ^ (q + 1) ≤ 1 := by
      rw [div_le_one (by positivity), pow_succ]
      have : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
      linarith
    have hDpos : 0 < (4 - 2 / 2 ^ (q + 1)) * (r : ℝ) := mul_pos (by linarith) hr0
    refine ⟨1 / ((4 - 2 / 2 ^ (q + 1)) * r) - 1 / (4 * r), ?_, ?_⟩
    · rw [sub_pos]
      apply one_div_lt_one_div_of_lt hDpos
      nlinarith
    · refine Asymptotics.IsBigO.of_bound (16 * ((q + 1 : ℕ) : ℝ) * ((q : ℝ) + 2 * r) ^ 3) ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      have h4 := depth_bound_explicit hr (show 0 < q + 1 by omega) hn H hb hdepth
      have hnn : (0 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) - 1 / (4 * r) -
          (1 / ((4 - 2 / 2 ^ (q + 1)) * r) - 1 / (4 * r))) := by positivity
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnn]
      convert h4 using 3
      ring

end Erdos146.DepthBound
