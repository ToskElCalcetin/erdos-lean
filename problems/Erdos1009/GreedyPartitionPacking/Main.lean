import Mathlib

open Finset

namespace Erdos1009.GreedyPartitionPacking

universe u

def IsGreedyPartition {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) : Prop :=
  (∀ A ∈ P.parts, G.IsClique (A : Set V)) ∧
    ∀ l : ℕ, 1 ≤ l → G.CliqueFreeOn {v | ∃ A ∈ P.parts, A.card ≤ l ∧ v ∈ A} (l + 1)

def IsFractionalPacking {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Finset V → ℝ) : Prop :=
  (∀ T ∈ G.cliqueFinset 3, 0 ≤ w T) ∧
    ∀ a b : V, G.Adj a b → ∑ T ∈ G.cliqueFinset 3 with a ∈ T ∧ b ∈ T, w T ≤ 1

structure IsAdmissible {V : Type u} (G : SimpleGraph V) (z : V → V → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ z a b
  le_one : ∀ a b, z a b ≤ 1
  symm : ∀ a b, z a b = z b a
  zero : ∀ a b, ¬G.Adj a b → z a b = 0
  tri : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → z a b + z a c + z b c ≤ 2

lemma no_four {V : Type u} [DecidableEq V] {G : SimpleGraph V} (hG : G.CliqueFree 4)
    {a b c d : V} (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d) (hbc : G.Adj b c)
    (hbd : G.Adj b d) (hcd : G.Adj c d) : False := by
  have h3 : G.IsNClique 3 {b, c, d} := SimpleGraph.is3Clique_triple_iff.2 ⟨hbc, hbd, hcd⟩
  refine hG _ (h3.insert (a := a) ?_)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

lemma star_bound {V : Type u} [DecidableEq V] {G : SimpleGraph V} {z : V → V → ℝ}
    (hz : IsAdmissible G z) (x : V) (A B : Finset V) (hA : A.card = 1 ∨ A.card = 2)
    (hB : B.card = 1 ∨ B.card = 2) (hxA : ∀ a ∈ A, G.Adj x a) (hxB : ∀ b ∈ B, G.Adj x b)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → G.Adj a b → ¬G.Adj a b')
    (hBA : ∀ b ∈ B, ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → G.Adj a b → ¬G.Adj a' b) :
    ∑ a ∈ A, z x a + ∑ b ∈ B, z x b + ∑ a ∈ A, ∑ b ∈ B, z a b ≤ A.card + B.card := by
  have h : ∀ a ∈ A, ∀ b ∈ B, z x a + z x b + z a b ≤ 2 := by
    intro a ha b hb
    by_cases hab : G.Adj a b
    · exact hz.tri x a b (hxA a ha) (hxB b hb) hab
    · linarith [hz.zero a b hab, hz.le_one x a, hz.le_one x b]
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hA
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hB
    have := h a (by simp) b (by simp)
    simp
    linarith
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hA
    obtain ⟨b, b', hbb, rfl⟩ := Finset.card_eq_two.1 hB
    have h1 := h a (by simp) b (by simp)
    have h2 := h a (by simp) b' (by simp)
    have h3 := hAB a (by simp) b (by simp) b' (by simp) hbb
    simp only [Finset.sum_singleton, Finset.sum_pair hbb, Finset.card_singleton,
      Finset.card_pair hbb]
    push_cast
    by_cases hab : G.Adj a b
    · linarith [hz.zero a b' (h3 hab), hz.le_one x b']
    · linarith [hz.zero a b hab, hz.le_one x b]
  · obtain ⟨a, a', haa, rfl⟩ := Finset.card_eq_two.1 hA
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hB
    have h1 := h a (by simp) b (by simp)
    have h2 := h a' (by simp) b (by simp)
    have h3 := hBA b (by simp) a (by simp) a' (by simp) haa
    simp only [Finset.sum_singleton, Finset.sum_pair haa, Finset.card_singleton,
      Finset.card_pair haa]
    push_cast
    by_cases hab : G.Adj a b
    · linarith [hz.zero a' b (h3 hab), hz.le_one x a']
    · linarith [hz.zero a b hab, hz.le_one x a]
  · obtain ⟨a, a', haa, rfl⟩ := Finset.card_eq_two.1 hA
    obtain ⟨b, b', hbb, rfl⟩ := Finset.card_eq_two.1 hB
    have h1 := h a (by simp) b (by simp)
    have h2 := h a (by simp) b' (by simp)
    have h3 := h a' (by simp) b (by simp)
    have h4 := h a' (by simp) b' (by simp)
    have k1 := hAB a (by simp) b (by simp) b' (by simp) hbb
    have k2 := hAB a' (by simp) b (by simp) b' (by simp) hbb
    have k3 := hBA b (by simp) a (by simp) a' (by simp) haa
    have k4 := hBA b' (by simp) a (by simp) a' (by simp) haa
    simp only [Finset.sum_pair haa, Finset.sum_pair hbb, Finset.card_pair haa,
      Finset.card_pair hbb]
    push_cast
    by_cases hab : G.Adj a b
    · linarith [hz.zero a b' (k1 hab), hz.zero a' b (k3 hab)]
    · by_cases hab' : G.Adj a' b'
      · linarith [hz.zero a b' (fun h => k4 h hab'), hz.zero a' b (fun h => k2 h hab')]
      · linarith [hz.zero a b hab, hz.zero a' b' hab']

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
set_option maxRecDepth 100000 in
lemma pattern_table (m k : ℕ) (hm : m = 2 ∨ m = 3) (hk : k = 2 ∨ k = 3) :
    ∀ f : Fin m → Fin k → Bool, (k = 3 → ∀ i, ∃ j, f i j = false) →
      (m = 3 → ∀ j, ∃ i, f i j = false) →
      (∀ i i' j j', i ≠ i' → j ≠ j' →
        ¬(f i j = true ∧ f i j' = true ∧ f i' j = true ∧ f i' j' = true)) →
      (∑ i, ∑ j, (f i j).toNat) + 2 ≤ m + k ∨ ∃ i j, f i j = false ∧
        (∀ i', i' ≠ i → f i' j = true) ∧ ∀ j', j' ≠ j → f i j' = true := by
  rcases hm with rfl | rfl <;> rcases hk with rfl | rfl <;> decide

lemma sum_enum {V : Type u} {m : ℕ} {P : Finset V} (e : Fin m ≃ P) (g : V → ℝ) :
    ∑ a ∈ P, g a = ∑ i, g (e i) := by
  rw [← Finset.sum_coe_sort P g]
  exact (Equiv.sum_comp e (fun a : P => g a)).symm

lemma exists_pair {V : Type u} [DecidableEq V] {G : SimpleGraph V} (hG : G.CliqueFree 4)
    {z : V → V → ℝ} (hz : IsAdmissible G z) (P Q : Finset V) (hP : P.card = 2 ∨ P.card = 3)
    (hQ : Q.card = 2 ∨ Q.card = 3) (hPc : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → G.Adj a b)
    (hQc : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → G.Adj a b) :
    ∑ a ∈ P, ∑ b ∈ Q, z a b ≤ (P.card : ℝ) + Q.card - 2 ∨ ∃ x ∈ P, ∃ y ∈ Q, ¬G.Adj x y ∧
      (∀ a ∈ P, a ≠ x → G.Adj a y) ∧ ∀ b ∈ Q, b ≠ y → G.Adj x b := by
  classical
  let p := (P.equivFinOfCardEq rfl).symm
  let q := (Q.equivFinOfCardEq rfl).symm
  have hp : ∀ i i', i ≠ i' → G.Adj (p i) (p i') := fun i i' h =>
    hPc _ (p i).2 _ (p i').2 (fun e => h (p.injective (Subtype.ext e)))
  have hq : ∀ i i', i ≠ i' → G.Adj (q i) (q i') := fun i i' h =>
    hQc _ (q i).2 _ (q i').2 (fun e => h (q.injective (Subtype.ext e)))
  have h3 : ∀ m : ℕ, m = 3 → ∃ a b c : Fin m, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    rintro m rfl
    exact ⟨0, 1, 2, by decide, by decide, by decide⟩
  rcases pattern_table P.card Q.card hP hQ (fun i j => decide (G.Adj (p i) (q j))) (by
      intro h i
      obtain ⟨a, b, c, hab, hac, hbc⟩ := h3 _ h
      by_contra hcon
      simp only [decide_eq_false_iff_not, not_exists, not_not] at hcon
      exact no_four hG (hcon a) (hcon b) (hcon c) (hq _ _ hab) (hq _ _ hac) (hq _ _ hbc)) (by
      intro h j
      obtain ⟨a, b, c, hab, hac, hbc⟩ := h3 _ h
      by_contra hcon
      simp only [decide_eq_false_iff_not, not_exists, not_not] at hcon
      exact no_four hG (hcon a).symm (hcon b).symm (hcon c).symm (hp _ _ hab) (hp _ _ hac)
        (hp _ _ hbc)) (by
      intro i i' j j' hi hj h
      simp only [decide_eq_true_eq] at h
      exact no_four hG (hp _ _ hi) h.1 h.2.1 h.2.2.1 h.2.2.2 (hq _ _ hj)) with h | h
  · left
    have h1 : ∑ a ∈ P, ∑ b ∈ Q, z a b ≤
        ((∑ i, ∑ j, (decide (G.Adj (p i) (q j))).toNat : ℕ) : ℝ) := by
      rw [sum_enum p]
      push_cast
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sum_enum q]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hij : G.Adj (p i) (q j)
      · simpa [hij] using hz.le_one (p i) (q j)
      · simp [hij, hz.zero _ _ hij]
    have h2 : ((∑ i, ∑ j, (decide (G.Adj (p i) (q j))).toNat : ℕ) : ℝ) + 2 ≤
        P.card + Q.card := by exact_mod_cast h
    linarith
  · right
    obtain ⟨i, j, h0, h1, h2⟩ := h
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h0 h1 h2
    refine ⟨p i, (p i).2, q j, (q j).2, h0, fun a ha hne => ?_, fun b hb hne => ?_⟩
    · have := h1 (p.symm ⟨a, ha⟩) (by
        rintro rfl
        simp at hne)
      simpa using this
    · have := h2 (q.symm ⟨b, hb⟩) (by
        rintro rfl
        simp at hne)
      simpa using this

lemma pair_bound {V : Type u} [DecidableEq V] {G : SimpleGraph V} (hG : G.CliqueFree 4)
    {z : V → V → ℝ} (hz : IsAdmissible G z) (P Q : Finset V) (hP : P.card = 2 ∨ P.card = 3)
    (hQ : Q.card = 2 ∨ Q.card = 3) (hPc : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → G.Adj a b)
    (hQc : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → G.Adj a b)
    (hs : ∀ x ∈ P, ∀ y ∈ Q, ¬G.Adj x y → (∀ a ∈ P, a ≠ x → G.Adj a y) →
      (∀ b ∈ Q, b ≠ y → G.Adj x b) →
      ∑ b ∈ Q, z x b + ∑ a ∈ P, z y a ≤ ∑ a ∈ P, z x a + ∑ b ∈ Q, z y b) :
    ∑ a ∈ P, ∑ b ∈ Q, z a b ≤ (P.card : ℝ) + Q.card - 2 := by
  rcases exists_pair hG hz P Q hP hQ hPc hQc with h | ⟨x, hx, y, hy, h0, h1, h2⟩
  · exact h
  have hs' := hs x hx y hy h0 h1 h2
  have hA : (P.erase x).card + 1 = P.card := Finset.card_erase_add_one hx
  have hB : (Q.erase y).card + 1 = Q.card := Finset.card_erase_add_one hy
  have hA' : ((P.erase x).card : ℝ) + 1 = P.card := by exact_mod_cast hA
  have hB' : ((Q.erase y).card : ℝ) + 1 = Q.card := by exact_mod_cast hB
  have mA : ∀ a ∈ P.erase x, a ∈ P ∧ a ≠ x := fun a ha =>
    ⟨Finset.mem_of_mem_erase ha, Finset.ne_of_mem_erase ha⟩
  have mB : ∀ b ∈ Q.erase y, b ∈ Q ∧ b ≠ y := fun b hb =>
    ⟨Finset.mem_of_mem_erase hb, Finset.ne_of_mem_erase hb⟩
  have kA : ∀ a ∈ P.erase x, ∀ b ∈ Q.erase y, ∀ b' ∈ Q.erase y, b ≠ b' → G.Adj a b →
      ¬G.Adj a b' := by
    intro a ha b hb b' hb' hne hab hab'
    exact no_four hG (h1 a (mA a ha).1 (mA a ha).2) hab hab'
      (hQc y hy b (mB b hb).1 (mB b hb).2.symm) (hQc y hy b' (mB b' hb').1 (mB b' hb').2.symm)
      (hQc b (mB b hb).1 b' (mB b' hb').1 hne)
  have kB : ∀ b ∈ Q.erase y, ∀ a ∈ P.erase x, ∀ a' ∈ P.erase x, a ≠ a' → G.Adj a b →
      ¬G.Adj a' b := by
    intro b hb a ha a' ha' hne hab hab'
    exact no_four hG (h2 b (mB b hb).1 (mB b hb).2).symm hab.symm hab'.symm
      (hPc x hx a (mA a ha).1 (mA a ha).2.symm) (hPc x hx a' (mA a' ha').1 (mA a' ha').2.symm)
      (hPc a (mA a ha).1 a' (mA a' ha').1 hne)
  have cA : (P.erase x).card = 1 ∨ (P.erase x).card = 2 := by omega
  have cB : (Q.erase y).card = 1 ∨ (Q.erase y).card = 2 := by omega
  have s1 := star_bound hz x (P.erase x) (Q.erase y) cA cB
    (fun a ha => hPc x hx a (mA a ha).1 (mA a ha).2.symm)
    (fun b hb => h2 b (mB b hb).1 (mB b hb).2) kA kB
  have s2 := star_bound hz y (P.erase x) (Q.erase y) cA cB
    (fun a ha => (h1 a (mA a ha).1 (mA a ha).2).symm)
    (fun b hb => hQc y hy b (mB b hb).1 (mB b hb).2.symm) kA kB
  have hself : ∀ v, z v v = 0 := fun v => hz.zero v v (G.irrefl)
  have hxy := hz.zero x y h0
  have hyx : z y x = 0 := by rw [hz.symm, hxy]
  have e1 := Finset.add_sum_erase P (fun a => z x a) hx
  have e2 := Finset.add_sum_erase P (fun a => z y a) hx
  have e3 := Finset.add_sum_erase Q (fun b => z x b) hy
  have e4 := Finset.add_sum_erase Q (fun b => z y b) hy
  have e5 := Finset.add_sum_erase P (fun a => ∑ b ∈ Q, z a b) hx
  have e6 : ∑ a ∈ P.erase x, ∑ b ∈ Q, z a b =
      ∑ a ∈ P.erase x, z y a + ∑ a ∈ P.erase x, ∑ b ∈ Q.erase y, z a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.add_sum_erase Q (fun b => z a b) hy, hz.symm a y]
  simp only [hself, hxy, hyx] at e1 e2 e3 e4 e5
  linarith

def innerSum {V ι : Type u} [Fintype V] [DecidableEq ι] (z : V → V → ℝ) (d : V → ι) : ℝ :=
  ∑ a, ∑ b, if d a = d b then z a b else 0

lemma innerSum_swap {V ι : Type u} [Fintype V] [DecidableEq V] [DecidableEq ι]
    {G : SimpleGraph V} {z : V → V → ℝ} (hz : IsAdmissible G z) (d : V → ι) (x y : V)
    (hd : d x ≠ d y) (hxy : ¬G.Adj x y) :
    innerSum z (fun v => d (Equiv.swap x y v)) = innerSum z d +
      2 * ((∑ b with d b = d y, z x b - ∑ b with d b = d x, z x b) +
        (∑ b with d b = d x, z y b - ∑ b with d b = d y, z y b)) := by
  have hself : ∀ v, z v v = 0 := fun v => hz.zero v v G.irrefl
  have h0 := hz.zero x y hxy
  have h0' : z y x = 0 := by rw [hz.symm, h0]
  have hne : x ≠ y := fun e => hd (by rw [e])
  let g : V → V → ℝ := fun a b =>
    if a = x then (if d b = d y then z x b else 0) - (if d b = d x then z x b else 0)
    else if a = y then (if d b = d x then z y b else 0) - (if d b = d y then z y b else 0)
    else 0
  have key : ∀ a b, (if d (Equiv.swap x y a) = d (Equiv.swap x y b) then z a b else 0) =
      (if d a = d b then z a b else 0) + (g a b + g b a) := by
    intro a b
    simp only [g]
    by_cases hax : a = x
    · subst hax
      by_cases hbx : b = a
      · subst hbx
        simp [hself]
      · by_cases hby : b = y
        · subst hby
          simp [h0, h0', hne.symm]
        · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbx hby]
          simp only [ite_true, hbx, hby, ite_false, @eq_comm _ (d y) (d b), @eq_comm _ (d a) (d b)]
          ring
    · by_cases hay : a = y
      · subst hay
        by_cases hbx : b = x
        · subst hbx
          simp [h0, h0', hne.symm]
        · by_cases hby : b = a
          · subst hby
            simp [hself, hbx]
          · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbx hby]
            simp only [ite_true, hax, hbx, hby, ite_false, @eq_comm _ (d x) (d b),
              @eq_comm _ (d a) (d b)]
            ring
      · by_cases hbx : b = x
        · subst hbx
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hax hay]
          simp only [ite_true, hax, hay, ite_false, hz.symm a b]
          ring
        · by_cases hby : b = y
          · subst hby
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hax hay]
            simp only [ite_true, hax, hay, hbx, ite_false, hz.symm a b]
            ring
          · rw [Equiv.swap_apply_of_ne_of_ne hax hay, Equiv.swap_apply_of_ne_of_ne hbx hby]
            simp [hax, hay, hbx, hby]
  have hsum : ∑ a, ∑ b, g a b =
      (∑ b with d b = d y, z x b - ∑ b with d b = d x, z x b) +
        (∑ b with d b = d x, z y b - ∑ b with d b = d y, z y b) := by
    have hrow : ∀ a, ∑ b, g a b =
        (if a = x then ∑ b with d b = d y, z x b - ∑ b with d b = d x, z x b else 0) +
        (if a = y then ∑ b with d b = d x, z y b - ∑ b with d b = d y, z y b else 0) := by
      intro a
      simp only [g]
      by_cases hax : a = x
      · have hay : a ≠ y := fun e => hne (hax.symm.trans e)
        simp only [hax, hne, ite_true, ite_false, Finset.sum_sub_distrib, Finset.sum_filter,
          add_zero]
      · by_cases hay : a = y
        · simp only [hay, hne.symm, ite_true, ite_false, Finset.sum_sub_distrib,
            Finset.sum_filter, zero_add]
        · simp [hax, hay]
    rw [Finset.sum_congr rfl fun a _ => hrow a, Finset.sum_add_distrib]
    simp
  have hsum' : ∑ a, ∑ b, g b a = ∑ a, ∑ b, g a b := Finset.sum_comm
  unfold innerSum
  simp only [key, Finset.sum_add_distrib]
  rw [hsum', hsum]
  ring

def IsValidLabelling {V ι : Type u} [Fintype V] [DecidableEq ι] (G : SimpleGraph V)
    (c d : V → ι) : Prop :=
  (∀ a b, a ≠ b → d a = d b → G.Adj a b) ∧
    (∀ k, (univ.filter fun v => d v = k).card = (univ.filter fun v => c v = k).card) ∧
    ∀ v, (univ.filter fun w => c w = c v).card = 1 → d v = c v

lemma valid_swap {V ι : Type u} [Fintype V] [DecidableEq V] [DecidableEq ι]
    {G : SimpleGraph V} {c d : V → ι} (h : IsValidLabelling G c d) {x y : V} (hd : d x ≠ d y)
    (hx : (univ.filter fun w => c w = d x).card ≠ 1)
    (hy : (univ.filter fun w => c w = d y).card ≠ 1)
    (h1 : ∀ a, d a = d x → a ≠ x → G.Adj a y) (h2 : ∀ b, d b = d y → b ≠ y → G.Adj x b) :
    IsValidLabelling G c (fun v => d (Equiv.swap x y v)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab he
    replace he : d (Equiv.swap x y a) = d (Equiv.swap x y b) := he
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def] at he
    split_ifs at he with q1 q2 q3 q4 q5 q6 q7 q8
    · exact absurd (q1.trans q2.symm) hab
    · exact absurd he.symm hd
    · subst q1
      exact h2 b he.symm q3
    · exact absurd he hd
    · exact absurd (q4.trans q6.symm) hab
    · subst q4
      exact (h1 b he.symm q5).symm
    · subst q7
      exact (h2 a he q4).symm
    · subst q8
      exact h1 a he q1
    · exact h.1 a b hab he
  · intro k
    rw [← h.2.1 k]
    exact Finset.card_equiv (Equiv.swap x y) (by simp)
  · intro v hv
    have e := h.2.2 v hv
    have hvx : v ≠ x := by
      rintro rfl
      exact hx (by rw [e]; exact hv)
    have hvy : v ≠ y := by
      rintro rfl
      exact hy (by rw [e]; exact hv)
    simp only [Equiv.swap_apply_of_ne_of_ne hvx hvy]
    exact e

lemma exists_best {V ι : Type u} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) (z : V → V → ℝ) (c : V → ι)
    (hc : ∀ a b, a ≠ b → c a = c b → G.Adj a b) :
    ∃ d, IsValidLabelling G c d ∧ ∀ d', IsValidLabelling G c d' → innerSum z d' ≤ innerSum z d := by
  classical
  obtain ⟨d, hd, hm⟩ := Finset.exists_max_image (univ.filter fun d => IsValidLabelling G c d) (innerSum z)
    ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc, fun _ => rfl, fun _ _ => rfl⟩⟩
  exact ⟨d, (Finset.mem_filter.1 hd).2, fun d' h' => hm d' (by simp [h'])⟩

lemma part_bound {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {z : V → V → ℝ} (hz : IsAdmissible G z) (P : Finset V) (hP : P.card = 2 ∨ P.card = 3)
    (hPc : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → G.Adj a b) :
    ∑ a ∈ P, ∑ b ∈ P, z a b ≤ (P.card : ℝ) + P.card - 2 := by
  have hself : ∀ v, z v v = 0 := fun v => hz.zero v v G.irrefl
  rcases hP with hP | hP
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hP
    simp only [Finset.sum_pair hab, Finset.card_pair hab, hself]
    push_cast
    linarith [hz.le_one a b, hz.le_one b a]
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hP
    have ht := hz.tri a b c (hPc a (by simp) b (by simp) hab) (hPc a (by simp) c (by simp) hac)
      (hPc b (by simp) c (by simp) hbc)
    rw [hP]
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
    simp only [Finset.sum_insert (show a ∉ ({b, c} : Finset V) by simp [hab, hac]),
      Finset.sum_pair hbc, hself, hz.symm b a, hz.symm c a, hz.symm c b]
    push_cast
    linarith

theorem weight_bound {V ι : Type u} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} (hG : G.CliqueFree 4) {z : V → V → ℝ} (hz : IsAdmissible G z) (c : V → ι)
    (hc : ∀ a b, a ≠ b → c a = c b → G.Adj a b) (hne : ∀ k, ∃ v, c v = k)
    (hg : ∀ a, (univ.filter fun w => c w = c a).card = 1 → ∀ k, ∃ v, c v = k ∧ ¬G.Adj a v) :
    ∑ a, ∑ b, z a b ≤
      2 * (Fintype.card ι * ((Fintype.card V : ℝ) - Fintype.card ι)) := by
  classical
  set s : ι → ℕ := fun k => (univ.filter fun v => c v = k).card with hs
  obtain ⟨d, hd, hm⟩ := exists_best G z c hc
  let F : ι → Finset V := fun k => univ.filter fun v => d v = k
  have mF : ∀ k v, v ∈ F k ↔ d v = k := fun k v => by simp [F]
  have hF : ∀ k, (F k).card = s k := hd.2.1
  have hFc : ∀ k, ∀ a ∈ F k, ∀ b ∈ F k, a ≠ b → G.Adj a b := fun k a ha b hb hab =>
    hd.1 a b hab (((mF k a).1 ha).trans ((mF k b).1 hb).symm)
  have hs1 : ∀ k, 1 ≤ s k := fun k => by
    obtain ⟨v, hv⟩ := hne k
    exact Finset.card_pos.2 ⟨v, by simp [hv]⟩
  have hs3 : ∀ k, s k ≤ 3 := by
    intro k
    by_contra h
    refine hG.mono (show 4 ≤ s k by omega) (F k) ⟨?_, hF k⟩
    intro a ha b hb hab
    exact hFc k a (by simpa using ha) b (by simpa using hb) hab
  have hs23 : ∀ k, s k ≠ 1 → (F k).card = 2 ∨ (F k).card = 3 := by
    intro k hk
    have h1 := hs1 k
    have h2 := hs3 k
    rw [hF k]
    omega
  set M : ℝ := (Fintype.card V : ℝ) - Fintype.card ι with hM
  have hsum : ∑ k, ((s k : ℝ) - 1) = M := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset V))
      (t := (univ : Finset ι)) (f := c) (by simp)
    rw [Finset.sum_sub_distrib, hM, ← Finset.card_univ (α := V), h]
    simp [hs]
  have hrow : ∀ a, s (c a) = 1 → ∑ b, z a b ≤ M := by
    intro a ha
    rw [← hsum, ← Finset.sum_fiberwise univ c]
    refine Finset.sum_le_sum fun k _ => ?_
    obtain ⟨v, hv, hav⟩ := hg a ha k
    have hmem : v ∈ univ.filter fun w => c w = k := by simp [hv]
    rw [← Finset.add_sum_erase _ _ hmem, hz.zero a v hav, zero_add]
    have h1 := Finset.card_erase_add_one hmem
    have h2 : ((((univ.filter fun w => c w = k).erase v).card : ℕ) : ℝ) = (s k : ℝ) - 1 := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast h1
    rw [← h2, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    simpa using hz.le_one a b
  let C : ι → ι → ℝ := fun k l => ∑ a ∈ F k, ∑ b ∈ F l, z a b
  have hCs : ∀ k l, C k l = C l k := by
    intro k l
    simp only [C]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hz.symm _ _
  have hCrow : ∀ a : V, ∑ l, ∑ b ∈ F l, z a b = ∑ b, z a b := fun a =>
    Finset.sum_fiberwise univ d (z a)
  have htot : ∑ a, ∑ b, z a b = ∑ k, ∑ l, C k l := by
    rw [← Finset.sum_fiberwise univ d]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (Finset.sum_congr rfl fun a _ => (hCrow a).symm).trans Finset.sum_comm
  have hone : ∀ k, s k = 1 → ∑ l, C k l ≤ M := by
    intro k hk
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hk
    have hak : c a = k := by
      have : a ∈ univ.filter fun v => c v = k := by rw [ha]; simp
      simpa using this
    have hda : d a = k := by rw [hd.2.2 a (by rw [hak]; exact hk), hak]
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 ((hF k).trans hk)
    have hab : a = b := by
      have : a ∈ F k := (mF k a).2 hda
      rw [hb] at this
      simpa using this
    subst hab
    simp only [C, hb, Finset.sum_singleton]
    rw [hCrow a]
    exact hrow a (by rw [hak]; exact hk)
  have hpair : ∀ k l, s k ≠ 1 → s l ≠ 1 → C k l ≤ ((s k : ℝ) - 1) + ((s l : ℝ) - 1) := by
    intro k l hk hl
    rw [← hF k, ← hF l]
    by_cases hkl : k = l
    · subst hkl
      linarith [part_bound hz (F k) (hs23 k hk) (hFc k)]
    · have := pair_bound hG hz (F k) (F l) (hs23 k hk) (hs23 l hl) (hFc k) (hFc l) (by
        intro x hx y hy hxy h1 h2
        rw [mF] at hx hy
        subst hx hy
        have hv := valid_swap hd hkl hk hl (fun a ha => h1 a ((mF _ a).2 ha))
          (fun b hb => h2 b ((mF _ b).2 hb))
        have h := hm _ hv
        rw [innerSum_swap hz d x y hkl hxy] at h
        simp only [F]
        linarith)
      linarith
  rw [htot]
  have hsplit : ∀ f : ι → ℝ, ∑ k, f k = ∑ k with s k = 1, f k + ∑ k with s k ≠ 1, f k :=
    fun f => (Finset.sum_filter_add_sum_filter_not univ (fun k => s k = 1) f).symm
  have hcard : (Fintype.card ι : ℝ) = ((univ.filter fun k => s k = 1).card : ℝ) +
      (univ.filter fun k => s k ≠ 1).card := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun k => s k = 1)
    rw [Finset.card_univ] at this
    exact_mod_cast this.symm
  have hM' : ∑ k with s k ≠ 1, ((s k : ℝ) - 1) = M := by
    have h := hsplit fun k => (s k : ℝ) - 1
    rw [hsum] at h
    have h0 : ∑ k with s k = 1, ((s k : ℝ) - 1) = 0 :=
      Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.1 hk).2]
    linarith
  have b1 : ∑ k with s k = 1, ∑ l, C k l ≤ (univ.filter fun k => s k = 1).card * M := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun k hk => hone k (Finset.mem_filter.1 hk).2
  have b2 : ∑ k with s k ≠ 1, ∑ l with s l = 1, C k l ≤
      (univ.filter fun k => s k = 1).card * M := by
    rw [Finset.sum_comm, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun l hl => ?_
    have hl1 := (Finset.mem_filter.1 hl).2
    calc ∑ k with s k ≠ 1, C k l = ∑ k with s k ≠ 1, C l k :=
          Finset.sum_congr rfl fun k _ => hCs k l
      _ ≤ ∑ k, C l k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun k _ _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hz.nonneg a b
      _ ≤ M := hone l hl1
  have b3 : ∑ k with s k ≠ 1, ∑ l with s l ≠ 1, C k l ≤
      2 * ((univ.filter fun k => s k ≠ 1).card * M) := by
    calc ∑ k with s k ≠ 1, ∑ l with s l ≠ 1, C k l
        ≤ ∑ k with s k ≠ 1, ∑ l with s l ≠ 1, (((s k : ℝ) - 1) + ((s l : ℝ) - 1)) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl =>
            hpair k l (Finset.mem_filter.1 hk).2 (Finset.mem_filter.1 hl).2
      _ = 2 * ((univ.filter fun k => s k ≠ 1).card * M) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, hM', nsmul_eq_mul]
          rw [← Finset.mul_sum, hM']
          ring
  have b4 : ∑ k with s k ≠ 1, ∑ l, C k l = ∑ k with s k ≠ 1, ∑ l with s l = 1, C k l +
      ∑ k with s k ≠ 1, ∑ l with s l ≠ 1, C k l := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hsplit (C k)
  rw [hsplit, hcard, b4]
  linarith

theorem greedy_bound {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.CliqueFree 4) {z : V → V → ℝ} (hz : IsAdmissible G z)
    (P : Finpartition (Finset.univ : Finset V)) (hP : IsGreedyPartition G P) :
    ∑ a, ∑ b, z a b ≤ 2 * (P.parts.card * ((Fintype.card V : ℝ) - P.parts.card)) := by
  have hself : ∀ v, v ∈ P.part v := fun v => P.mem_part_self.2 (Finset.mem_univ v)
  let c : V → {A // A ∈ P.parts} := fun v => ⟨P.part v, P.part_mem.2 (Finset.mem_univ v)⟩
  have hck : ∀ v k, c v = k ↔ v ∈ k.1 := fun v k => by
    rw [← P.part_eq_iff_mem k.2]
    exact Subtype.ext_iff
  have h := weight_bound hG hz c
    (fun a b hab he => hP.1 _ (c a).2 ((hck a _).1 rfl) ((hck b _).1 he.symm) hab)
    (fun k => by
      obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts k.2
      exact ⟨v, (hck v k).2 hv⟩)
    (fun a ha k => by
      by_contra hcon
      push Not at hcon
      have hadj : ∀ v ∈ k.1, G.Adj a v := fun v hv => hcon v ((hck v k).2 hv)
      have hcl : G.IsNClique k.1.card k.1 := ⟨hP.1 _ k.2, rfl⟩
      have hk : 1 ≤ k.1.card := Finset.card_pos.2 (P.nonempty_of_mem_parts k.2)
      have ha1 : (P.part a).card = 1 := by
        rw [← ha]
        congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hck v (c a)).symm
      refine hP.2 _ hk ?_ (hcl.insert hadj)
      intro v hv
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hv) with rfl | hv
      · exact ⟨P.part v, P.part_mem.2 (Finset.mem_univ v), ha1.trans_le hk, hself v⟩
      · exact ⟨k.1, k.2, le_rfl, hv⟩)
  simpa [Fintype.card_coe] using h

lemma sum_adj {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ a, ∑ b, (if G.Adj a b then (1 : ℝ) else 0) = 2 * G.edgeFinset.card := by
  have h := G.sum_degrees_eq_twice_card_edges
  have h1 : ∀ a, ∑ b, (if G.Adj a b then (1 : ℝ) else 0) = G.degree a := by
    intro a
    rw [Finset.sum_boole, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  simp only [h1]
  exact_mod_cast h

theorem triangle_free_subgraph {V : Type u} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel H.Adj] (hG : G.CliqueFree 4) (P : Finpartition (Finset.univ : Finset V))
    (hP : IsGreedyPartition G P) (hHG : H ≤ G) (hH : H.CliqueFree 3) :
    (H.edgeFinset.card : ℝ) ≤ P.parts.card * ((Fintype.card V : ℝ) - P.parts.card) := by
  have hz : IsAdmissible G fun a b => if H.Adj a b then (1 : ℝ) else 0 := by
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b h => ?_, fun a b c _ _ _ => ?_⟩
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · simp only [H.adj_comm]
    · exact ite_eq_right fun h' => h (hHG h')
    · have h3 : ¬(H.Adj a b ∧ H.Adj a c ∧ H.Adj b c) := fun h =>
        hH _ (SimpleGraph.is3Clique_triple_iff.2 h)
      split_ifs <;> first | (exfalso; tauto) | norm_num
  have h := greedy_bound hG hz P hP
  rw [sum_adj] at h
  linarith

lemma packing_of_cover {α β : Type u} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (m : β → α → ℝ) (c : ℝ) (h : ∀ y : α → ℝ, (∀ i, 0 ≤ y i) →
      (∀ t, 1 ≤ ∑ i, m t i * y i) → c ≤ ∑ i, y i) :
    ∃ w : β → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ i, ∑ t, w t * m t i ≤ 1) ∧ c ≤ ∑ t, w t := by
  by_cases hc : c ≤ 0
  · exact ⟨0, by simp, by simp, by simpa using hc⟩
  push Not at hc
  let L : (β → ℝ) →ₗ[ℝ] (α → ℝ) :=
    { toFun := fun w i => ∑ t, w t * m t i
      map_add' := fun w w' => by
        ext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        ext i
        simp [Finset.mul_sum, mul_assoc] }
  have hL : ∀ w i, L w i = ∑ t, w t * m t i := fun _ _ => rfl
  by_cases hd : Disjoint (L '' stdSimplex ℝ β) (Set.Iic fun _ => 1 / c)
  · exfalso
    obtain ⟨f, u, v, h1, h2, h3⟩ := geometric_hahn_banach_compact_closed
      ((convex_stdSimplex ℝ β).linear_image L)
      ((isCompact_stdSimplex ℝ β).image L.continuous_of_finiteDimensional)
      (convex_Iic (fun _ : α => 1 / c)) isClosed_Iic hd
    let y : α → ℝ := fun i => -f (Pi.single i 1)
    have hf : ∀ x : α → ℝ, f x = -∑ i, x i * y i := by
      intro x
      have hx := f.toLinearMap.pi_apply_eq_sum_univ x
      simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at hx
      rw [hx, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
        ext j
        simp [Pi.single_apply, eq_comm]
      simp only [y, this]
      ring
    have hy : ∀ i, 0 ≤ y i := by
      intro i
      by_contra hneg
      push Not at hneg
      have hv := h3 (fun _ => 1 / c) Set.self_mem_Iic
      let r : ℝ := (f (fun _ => 1 / c) - v) / (-y i)
      have hr : 0 ≤ r := div_nonneg (by linarith) (by linarith)
      have hmem : ((fun _ => 1 / c) - r • Pi.single i 1 : α → ℝ) ∈
          Set.Iic fun _ : α => 1 / c := by
        intro j
        by_cases hj : j = i
        · subst hj
          simpa using hr
        · simp [hj]
      have h4 := h3 _ hmem
      rw [map_sub, map_smul, smul_eq_mul] at h4
      have h5 : r * (-y i) = f (fun _ => 1 / c) - v := div_mul_cancel₀ _ (by linarith)
      have h6 : f (Pi.single i 1) = -y i := by simp [y]
      rw [h6, h5] at h4
      linarith
    have hY : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => hy i
    have hv : v < -(1 / c * ∑ i, y i) := by
      have := h3 (fun _ => 1 / c) Set.self_mem_Iic
      rwa [hf, ← Finset.mul_sum] at this
    have hY' : 0 ≤ 1 / c * ∑ i, y i := mul_nonneg (by positivity) hY
    have hv0 : 0 < -v := by linarith
    have hcov : ∀ t, -v ≤ ∑ i, m t i * y i := by
      intro t
      have := h1 _ ⟨Pi.single t 1, single_mem_stdSimplex ℝ t, rfl⟩
      rw [hf] at this
      have e : ∀ i, L (Pi.single t 1) i = m t i := fun i => by
        simp [hL, Pi.single_apply]
      simp only [e] at this
      linarith
    have hfin := h (fun i => y i / (-v)) (fun i => div_nonneg (hy i) hv0.le) (fun t => by
      have e : ∑ i, m t i * (y i / (-v)) = (∑ i, m t i * y i) / (-v) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, le_div_iff₀ hv0]
      linarith [hcov t])
    rw [← Finset.sum_div, le_div_iff₀ hv0] at hfin
    have h7 : c * (1 / c * ∑ i, y i) = ∑ i, y i := by
      field_simp
    nlinarith
  · obtain ⟨q, ⟨w, hw, rfl⟩, hq⟩ := Set.not_disjoint_iff.1 hd
    refine ⟨fun t => c * w t, fun t => mul_nonneg hc.le (hw.1 t), fun i => ?_, ?_⟩
    · have h1 : L w i ≤ 1 / c := hq i
      rw [hL] at h1
      calc ∑ t, c * w t * m t i = c * ∑ t, w t * m t i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by ring
        _ ≤ c * (1 / c) := mul_le_mul_of_nonneg_left h1 hc.le
        _ = 1 := by field_simp
    · rw [← Finset.mul_sum, hw.2, mul_one]

lemma cover_bound {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (P : Finpartition (Finset.univ : Finset V))
    (hP : IsGreedyPartition G P) (y : V → V → ℝ) (hy : ∀ a b, 0 ≤ y a b)
    (h : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
      1 ≤ (y a b + y b a) + (y a c + y c a) + (y b c + y c b)) :
    (G.edgeFinset.card : ℝ) - P.parts.card * ((Fintype.card V : ℝ) - P.parts.card) ≤
      ∑ a, ∑ b, y a b := by
  let z : V → V → ℝ := fun a b => if G.Adj a b then 1 - min 1 (y a b + y b a) else 0
  have h0 : ∀ a b, 0 ≤ min 1 (y a b + y b a) := fun a b =>
    le_min zero_le_one (add_nonneg (hy a b) (hy b a))
  have hz : IsAdmissible G z := by
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b h => ite_eq_right h,
      fun a b c hab hac hbc => ?_⟩
    · simp only [z]
      split_ifs
      · linarith [min_le_left 1 (y a b + y b a)]
      · exact le_rfl
    · simp only [z]
      split_ifs
      · linarith [h0 a b]
      · exact zero_le_one
    · simp only [z, G.adj_comm a b, add_comm (y a b)]
    · simp only [z, ite_eq_left hab, ite_eq_left hac, ite_eq_left hbc]
      have h1 := h a b c hab hac hbc
      have h2 := h0 a b
      have h3 := h0 a c
      have h4 := h0 b c
      rcases min_choice 1 (y a b + y b a) with e1 | e1 <;>
        rcases min_choice 1 (y a c + y c a) with e2 | e2 <;>
          rcases min_choice 1 (y b c + y c b) with e3 | e3 <;> linarith
  have h1 := greedy_bound hG hz P hP
  have h2 : ∑ a, ∑ b, ((if G.Adj a b then (1 : ℝ) else 0) - (y a b + y b a)) ≤
      ∑ a, ∑ b, z a b := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    simp only [z]
    split_ifs
    · linarith [min_le_right 1 (y a b + y b a)]
    · linarith [hy a b, hy b a]
  have h3 : ∑ a, ∑ b, y b a = ∑ a, ∑ b, y a b := Finset.sum_comm
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_adj, h3] at h2
  linarith

theorem fractional_packing {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (P : Finpartition (Finset.univ : Finset V))
    (hP : IsGreedyPartition G P) :
    ∃ w : Finset V → ℝ, IsFractionalPacking G w ∧
      (G.edgeFinset.card : ℝ) - P.parts.card * ((Fintype.card V : ℝ) - P.parts.card) ≤
        ∑ T ∈ G.cliqueFinset 3, w T := by
  obtain ⟨w, h0, h1, h2⟩ := packing_of_cover (α := V × V) (β := {T // T ∈ G.cliqueFinset 3})
    (fun T i => if i.1 ∈ T.1 ∧ i.2 ∈ T.1 ∧ i.1 ≠ i.2 then 1 else 0)
    ((G.edgeFinset.card : ℝ) - P.parts.card * ((Fintype.card V : ℝ) - P.parts.card)) (by
      intro y hy hcov
      rw [Fintype.sum_prod_type]
      refine cover_bound hG P hP (fun a b => y (a, b)) (fun a b => hy (a, b)) ?_
      intro a b c hab hac hbc
      have h := hcov ⟨{a, b, c}, SimpleGraph.mem_cliqueFinset_iff.2
        (SimpleGraph.is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)⟩
      have hne := hab.ne
      have hne' := hac.ne
      have hne'' := hbc.ne
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter] at h
      have hsub : (univ.filter fun i : V × V => i.1 ∈ ({a, b, c} : Finset V) ∧
          i.2 ∈ ({a, b, c} : Finset V) ∧ i.1 ≠ i.2) ⊆
          {(a, b), (b, a), (a, c), (c, a), (b, c), (c, b)} := by
        rintro ⟨u, v⟩ huv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at huv
        rcases huv with ⟨rfl | rfl | rfl, rfl | rfl | rfl, huv⟩ <;> simp at huv ⊢
      have h' := h.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hy i)
      rw [Finset.sum_insert (by simp [hne, hne', hne'', hne.symm]),
        Finset.sum_insert (by simp [hne, hne', hne'', hne.symm]),
        Finset.sum_insert (by simp [hne, hne', hne'.symm, hne''.symm]),
        Finset.sum_insert (by simp [hne, hne', hne''.symm]),
        Finset.sum_pair (by simp [hne''])] at h'
      linarith)
  refine ⟨fun T => if hT : T ∈ G.cliqueFinset 3 then w ⟨T, hT⟩ else 0, ⟨?_, ?_⟩, ?_⟩
  · intro T hT
    simp only [hT, dite_eq_left]
    exact h0 _
  · intro a b hab
    have h := h1 (a, b)
    rw [Finset.sum_filter, ← Finset.sum_coe_sort (G.cliqueFinset 3)]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun T _ => ?_)) h
    have hT := T.2
    simp [hab.ne]
  · refine h2.trans (le_of_eq ?_)
    rw [← Finset.sum_coe_sort (G.cliqueFinset 3)]
    exact Finset.sum_congr rfl fun T _ => by simp

def EdgeDisjointTriangles {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset (Finset V)) : Prop :=
  S ⊆ G.cliqueFinset 3 ∧ ∀ T ∈ S, ∀ T' ∈ S, T ≠ T' → (T ∩ T').card ≤ 1

theorem edge_disjoint_triangles
    (haxell_rodl : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n))
      [DecidableRel G.Adj] (w : Finset (Fin n) → ℝ), IsFractionalPacking G w →
        ∃ S, EdgeDisjointTriangles G S ∧
          ∑ T ∈ G.cliqueFinset 3, w T - S.card ≤ ε * (n : ℝ) ^ 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.CliqueFree 4 →
      ∀ P : Finpartition (Finset.univ : Finset (Fin n)), IsGreedyPartition G P →
        ∃ S, EdgeDisjointTriangles G S ∧
          (G.edgeFinset.card : ℝ) - P.parts.card * ((n : ℝ) - P.parts.card) - ε * (n : ℝ) ^ 2 ≤
            S.card := by
  obtain ⟨N, hN⟩ := haxell_rodl ε hε
  refine ⟨N, fun n hn G _ hG P hP => ?_⟩
  obtain ⟨w, hw, h1⟩ := fractional_packing G hG P hP
  obtain ⟨S, hS, h2⟩ := hN n hn G w hw
  refine ⟨S, hS, ?_⟩
  rw [Fintype.card_fin] at h1
  linarith

end Erdos1009.GreedyPartitionPacking
