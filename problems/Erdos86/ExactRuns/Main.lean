import Mathlib

open Finset

namespace Erdos86.ExactRuns

def cube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := ∃! i, x i ≠ y i
  symm := ⟨fun _ _ ⟨i, hi, hu⟩ => ⟨i, hi.symm, fun j hj => hu j hj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, hi, _⟩ => hi rfl⟩

def Good {n : ℕ} (R : SimpleGraph (Fin n → Bool)) : Prop :=
  R ≤ cube n ∧ (SimpleGraph.cycleGraph 4).Free R ∧ (SimpleGraph.cycleGraph 4).Free (cube n \ R)

open Classical in
noncomputable def redCount {n : ℕ} (R : SimpleGraph (Fin n → Bool)) (a b c d : Fin n → Bool) : ℕ :=
  (if R.Adj a b then 1 else 0) + (if R.Adj b c then 1 else 0) +
    (if R.Adj c d then 1 else 0) + (if R.Adj d a then 1 else 0)

def FullyFrustrated {n : ℕ} (R : SimpleGraph (Fin n → Bool)) : Prop :=
  R ≤ cube n ∧ ∀ a b c d, a ≠ c → b ≠ d → (cube n).Adj a b → (cube n).Adj b c →
    (cube n).Adj c d → (cube n).Adj d a → redCount R a b c d = 1 ∨ redCount R a b c d = 3

section Signs

variable {ι κ ρ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]

def fl (x : ι → Bool) (i : ι) : ι → Bool := fun j => xor (x j) (decide (j = i))

lemma fl_fl (x : ι → Bool) (i : ι) : fl (fl x i) i = x := by
  funext j; simp [fl]

lemma fl_comm (x : ι → Bool) (i j : ι) : fl (fl x i) j = fl (fl x j) i := by
  funext k; exact Bool.xor_right_comm _ _ _

structure Fr (σ : (ι → Bool) → ι → ℤ) : Prop where
  unit : ∀ x i, σ x i = 1 ∨ σ x i = -1
  edge : ∀ x i, σ (fl x i) i = σ x i
  square : ∀ x i j, i ≠ j → σ x i * σ (fl x i) j * σ (fl x j) i * σ x j = -1

def Attains (S : Set ℤ) [Fintype ι] (w : ι → ℕ) : Prop :=
  ∃ σ : (ι → Bool) → ι → ℤ, Fr σ ∧ ∀ x, ∑ i, (w i : ℤ) * σ x i ∈ S

lemma Attains.equiv [Fintype ι] [Fintype κ] {S : Set ℤ} (e : κ ≃ ι) {w : ι → ℕ}
    (h : Attains S w) : Attains S (fun k => w (e k)) := by
  obtain ⟨σ, hσ, hS⟩ := h
  have key : ∀ (x : κ → Bool) k, (fl x k) ∘ e.symm = fl (x ∘ e.symm) (e k) := by
    intro x k; funext j; simp [fl, Equiv.symm_apply_eq]
  refine ⟨fun x k => σ (x ∘ e.symm) (e k), ⟨fun x i => hσ.unit _ _, fun x i => ?_,
    fun x i j hij => ?_⟩, fun x => ?_⟩
  · simp only [key]; exact hσ.edge _ _
  · simp only [key]; exact hσ.square _ _ _ (fun h => hij (e.injective h))
  · have := e.sum_comp (fun i => (w i : ℤ) * σ (x ∘ e.symm) i)
    rw [this]; exact hS _

lemma Attains.congr [Fintype ι] [Fintype κ] {S : Set ℤ} {w : ι → ℕ} {v : κ → ℕ}
    (h : (univ : Finset ι).val.map w = (univ : Finset κ).val.map v) (hw : Attains S w) :
    Attains S v := by
  have hc : ∀ c, Fintype.card {b // v b = c} = Fintype.card {a // w a = c} := by
    intro c
    have := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, eq_comm] using this.symm
  have h2 := hw.equiv (Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (hc c)))
  simpa only [Equiv.ofFiberEquiv_map] using h2

lemma block [Fintype ι] [Fintype κ] [Fintype ρ] {S : Set ℤ}
    (c : (κ → Bool) → (ι → Bool)) (d : (κ → Bool) → κ → ι) (τ : (κ → Bool) → κ → ℤ)
    (u : ι → ℕ) (v : κ → ℕ) (w : ρ → ℕ)
    (hc : ∀ z l, c (fl z l) = fl (c z) (d z l))
    (hd : ∀ z l, d (fl z l) l = d z l)
    (hu : ∀ z l, τ z l = 1 ∨ τ z l = -1)
    (he : ∀ z l, τ (fl z l) l = τ z l)
    (hsq : ∀ z l k, l ≠ k →
      (d z l = d z k ∧ d (fl z l) k = d (fl z k) l ∧
        τ z l * τ (fl z l) k * τ (fl z k) l * τ z k = -1) ∨
      (d z l ≠ d z k ∧ d (fl z l) k = d z l ∧ d (fl z k) l = d z k ∧
        τ z l * τ (fl z l) k * τ (fl z k) l * τ z k = -1) ∨
      (d z l ≠ d z k ∧ d (fl z l) k = d z k ∧ d (fl z k) l = d z l ∧
        τ z l * τ (fl z l) k * τ (fl z k) l * τ z k = 1))
    (hw : ∀ z (t : ι → ℤ), ∑ l, (v l : ℤ) * (τ z l * t (d z l)) = ∑ i, (u i : ℤ) * t i)
    (h : Attains S (Sum.elim u w)) : Attains S (Sum.elim v w) := by
  obtain ⟨σ, hσ, hS⟩ := h
  have sq : ∀ x i, σ x i * σ x i = 1 := by
    intro x i; rcases hσ.unit x i with h | h <;> rw [h] <;> norm_num
  have tq : ∀ x i, τ x i * τ x i = 1 := by
    intro x i; rcases hu x i with h | h <;> rw [h] <;> norm_num
  let g : (κ ⊕ ρ → Bool) → (ι ⊕ ρ → Bool) :=
    fun x => Sum.elim (c (x ∘ Sum.inl)) (x ∘ Sum.inr)
  have a1 : ∀ (x : κ ⊕ ρ → Bool) l, fl x (Sum.inl l) ∘ Sum.inl = fl (x ∘ Sum.inl) l := by
    intro x l; funext j; simp [fl]
  have a2 : ∀ (x : κ ⊕ ρ → Bool) l, fl x (Sum.inr l) ∘ Sum.inl = x ∘ Sum.inl := by
    intro x l; funext j; simp [fl]
  have g1 : ∀ x l, g (fl x (Sum.inl l)) = fl (g x) (Sum.inl (d (x ∘ Sum.inl) l)) := by
    intro x l
    funext j
    rcases j with j | j
    · have := congrFun (hc (x ∘ Sum.inl) l) j
      simp only [g, a1, Sum.elim_inl, this]
      simp [fl]
    · simp [g, fl]
  have g2 : ∀ x i, g (fl x (Sum.inr i)) = fl (g x) (Sum.inr i) := by
    intro x i
    funext j
    rcases j with j | j
    · simp only [g, a2, Sum.elim_inl]
      simp [fl]
    · simp [g, fl]
  refine ⟨fun x => Sum.elim (fun l => τ (x ∘ Sum.inl) l * σ (g x) (Sum.inl (d (x ∘ Sum.inl) l)))
    (fun i => σ (g x) (Sum.inr i)), ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro x (l | i)
    · simp only [Sum.elim_inl]
      rcases hu (x ∘ Sum.inl) l with h | h <;>
        rcases hσ.unit (g x) (Sum.inl (d (x ∘ Sum.inl) l)) with h' | h' <;> simp [h, h']
    · exact hσ.unit _ _
  · rintro x (l | i)
    · simp only [Sum.elim_inl, a1, g1, he, hd, hσ.edge]
    · simp only [Sum.elim_inr, g2, hσ.edge]
  · rintro x (l | i) (k | j) hne
    · have hlk : l ≠ k := fun h => hne (by rw [h])
      simp only [Sum.elim_inl, a1, g1]
      generalize x ∘ Sum.inl = z
      generalize g x = y
      have hA := sq y (Sum.inl (d z l))
      have hB := sq y (Sum.inl (d z k))
      rcases hsq z l k hlk with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · rw [← h1, h2]
        have hC := sq (fl y (Sum.inl (d z l))) (Sum.inl (d (fl z k) l))
        generalize σ y (Sum.inl (d z l)) = A at *
        generalize σ (fl y (Sum.inl (d z l))) (Sum.inl (d (fl z k) l)) = C at *
        linear_combination A * A * C * C * h3 - C * C * hA - hC
      · rw [h2, h3, hσ.edge, hσ.edge]
        generalize σ y (Sum.inl (d z l)) = A at *
        generalize σ y (Sum.inl (d z k)) = B at *
        linear_combination A * A * B * B * h4 - B * B * hA - hB
      · rw [h2, h3]
        have := hσ.square y (Sum.inl (d z l)) (Sum.inl (d z k)) (by simpa using h1)
        generalize σ y (Sum.inl (d z l)) = A at *
        generalize σ y (Sum.inl (d z k)) = B at *
        generalize σ (fl y (Sum.inl (d z l))) (Sum.inl (d z k)) = C at *
        generalize σ (fl y (Sum.inl (d z k))) (Sum.inl (d z l)) = D at *
        linear_combination A * C * D * B * h4 + this
    · simp only [Sum.elim_inl, Sum.elim_inr, a2, g1, g2]
      have := hσ.square (g x) (Sum.inl (d (x ∘ Sum.inl) l)) (Sum.inr j) (by simp)
      have ht := tq (x ∘ Sum.inl) l
      linear_combination this * (τ (x ∘ Sum.inl) l * τ (x ∘ Sum.inl) l) - ht
    · simp only [Sum.elim_inl, Sum.elim_inr, a2, g1, g2]
      have := hσ.square (g x) (Sum.inr i) (Sum.inl (d (x ∘ Sum.inl) k)) (by simp)
      have ht := tq (x ∘ Sum.inl) k
      linear_combination this * (τ (x ∘ Sum.inl) k * τ (x ∘ Sum.inl) k) - ht
    · simp only [Sum.elim_inr, g2]
      exact hσ.square _ _ _ (fun h => hne (by simpa using h))
  · intro x
    have := hS (g x)
    rw [Fintype.sum_sum_type] at this ⊢
    simp only [Sum.elim_inl, Sum.elim_inr] at this ⊢
    rw [hw (x ∘ Sum.inl) (fun i => σ (g x) (Sum.inl i))]
    exact this

end Signs

def Has (S : Set ℤ) (W : Multiset ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (w : ι → ℕ),
    (univ : Finset ι).val.map w = W ∧ Attains S w

lemma map_elim {ι ρ : Type} [Fintype ι] [Fintype ρ] (u : ι → ℕ) (w : ρ → ℕ) :
    (univ : Finset (ι ⊕ ρ)).val.map (Sum.elim u w)
      = (univ : Finset ι).val.map u + (univ : Finset ρ).val.map w := by
  rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.map_disjSum]
  simp

lemma Has.split {S : Set ℤ} {a : ℕ} (u : Fin a → ℕ) {W : Multiset ℕ}
    (h : Has S ((univ : Finset (Fin a)).val.map u + W)) :
    ∃ (r : ℕ) (w : Fin r → ℕ), (univ : Finset (Fin r)).val.map w = W ∧
      Attains S (Sum.elim u w) := by
  obtain ⟨ι, _, _, w0, h0, hF⟩ := h
  obtain ⟨l, rfl⟩ : ∃ l : List ℕ, (l : Multiset ℕ) = W := Quot.exists_rep W
  have hl : (univ : Finset (Fin l.length)).val.map l.get = (l : Multiset ℕ) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  exact ⟨l.length, l.get, hl, hF.congr (by rw [h0, map_elim, hl])⟩

def fourSign (z : Fin 4 → Bool) : Fin 4 → ℤ :=
  ![if z 2 ≠ z 3 ∧ z 1 ≠ z 2 then -1 else 1, if z 2 = z 3 ∧ z 0 ≠ z 2 then -1 else 1,
    if z 0 ≠ z 1 ∧ z 0 = z 3 then -1 else 1, if z 0 = z 1 ∧ z 0 = z 2 then -1 else 1]

def pairDir (z : Fin 4 → Bool) : Fin 4 → Fin 2 :=
  ![if z 2 = z 3 then 0 else 1, if z 2 = z 3 then 1 else 0,
    if z 0 = z 1 then 0 else 1, if z 0 = z 1 then 1 else 0]

def pairSign (z : Fin 4 → Bool) : Fin 4 → ℤ :=
  ![1, 1, if z 0 = z 1 then 1 else -1, if z 0 = z 1 then -1 else 1]

def pairPt (z : Fin 4 → Bool) : Fin 2 → Bool :=
  ![xor (xor (z 0) (z 2)) (xor (z 0) (z 1) && xor (z 2) (z 3)),
    xor (xor (z 1) (z 3)) (xor (z 0) (z 1) && xor (z 2) (z 3))]

lemma Has.zero {S : Set ℤ} {W : Multiset ℕ} (h : Has S (0 ::ₘ W)) : Has S W := by
  obtain ⟨r, w, rfl, hF⟩ := Has.split (a := 1) ![0] (W := W) (by simpa using h)
  have := block (κ := Fin 0) (ι := Fin 1) (fun _ _ => false) (fun _ l => l.elim0)
    (fun _ l => l.elim0) ![0] Fin.elim0 w (fun _ l => l.elim0) (fun _ l => l.elim0)
    (fun _ l => l.elim0) (fun _ l => l.elim0) (fun _ l => l.elim0) (by simp) hF
  exact ⟨_, _, _, _, by rw [map_elim]; simp, this⟩

lemma Has.four {S : Set ℤ} {b : ℕ} {W : Multiset ℕ} (h : Has S ((2 * b) ::ₘ W)) :
    Has S (b ::ₘ b ::ₘ b ::ₘ b ::ₘ W) := by
  obtain ⟨r, w, rfl, hF⟩ := Has.split (a := 1) ![2 * b] (W := W) (by simpa using h)
  have := block (κ := Fin 4) (ι := Fin 1)
    (fun z _ => xor (xor (z 0) (z 1)) (xor (z 2) (z 3))) (fun _ _ => 0) fourSign
    ![2 * b] ![b, b, b, b] w (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by
      intro z t
      simp only [Fin.sum_univ_four, Fin.sum_univ_one, fourSign]
      cases z 0 <;> cases z 1 <;> cases z 2 <;> cases z 3 <;> simp <;> ring) hF
  exact ⟨_, _, _, _, by rw [map_elim]; simp [Fin.univ_succ], this⟩

lemma Has.pair {S : Set ℤ} {q z : ℕ} {W : Multiset ℕ} (h : Has S ((q + 2 * z) ::ₘ q ::ₘ W)) :
    Has S ((q + z) ::ₘ (q + z) ::ₘ z ::ₘ z ::ₘ W) := by
  obtain ⟨r, w, rfl, hF⟩ := Has.split (a := 2) ![q + 2 * z, q] (W := W)
    (by simpa [Fin.univ_succ] using h)
  have := block (κ := Fin 4) (ι := Fin 2) pairPt pairDir pairSign
    ![q + 2 * z, q] ![q + z, q + z, z, z] w (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by
      intro z t
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, pairSign, pairDir]
      cases z 0 <;> cases z 1 <;> cases z 2 <;> cases z 3 <;> simp <;> ring) hF
  exact ⟨_, _, _, _, by rw [map_elim]; simp [Fin.univ_succ], this⟩

inductive Ref (V : Multiset ℕ) : Multiset ℕ → Prop
  | refl : Ref V V
  | zero {W} : Ref V (0 ::ₘ W) → Ref V W
  | four {b W} : Ref V ((2 * b) ::ₘ W) → Ref V (b ::ₘ b ::ₘ b ::ₘ b ::ₘ W)
  | pair {q z W} : Ref V ((q + 2 * z) ::ₘ q ::ₘ W) →
      Ref V ((q + z) ::ₘ (q + z) ::ₘ z ::ₘ z ::ₘ W)

lemma Ref.trans {U V W : Multiset ℕ} (h : Ref U V) (h' : Ref V W) : Ref U W := by
  induction h' with
  | refl => exact h
  | zero _ ih => exact ih.zero
  | four _ ih => exact ih.four
  | pair _ ih => exact ih.pair

lemma Ref.add {V W : Multiset ℕ} (h : Ref V W) (U : Multiset ℕ) : Ref (V + U) (W + U) := by
  induction h with
  | refl => exact Ref.refl
  | zero _ ih => rw [Multiset.cons_add] at ih; exact ih.zero
  | four _ ih => simp only [Multiset.cons_add] at ih ⊢; exact ih.four
  | pair _ ih => simp only [Multiset.cons_add] at ih ⊢; exact ih.pair

lemma Ref.has {S : Set ℤ} {V W : Multiset ℕ} (h : Ref V W) (hV : Has S V) : Has S W := by
  induction h with
  | refl => exact hV
  | zero _ ih => exact ih.zero
  | four _ ih => exact ih.four
  | pair _ ih => exact ih.pair

def nsq (W : Multiset ℕ) : ℕ := (W.map (fun w => w ^ 2)).sum

@[simp] lemma nsq_cons (a : ℕ) (W : Multiset ℕ) : nsq (a ::ₘ W) = a ^ 2 + nsq W := by
  simp [nsq]

lemma Ref.nsq {V W : Multiset ℕ} (h : Ref V W) : nsq W = nsq V := by
  induction h with
  | refl => rfl
  | zero _ ih => simpa using ih
  | four _ ih => rw [← ih]; simp only [nsq_cons]; ring
  | pair _ ih => rw [← ih]; simp only [nsq_cons]; ring

lemma card_le_nsq (W : Multiset ℕ) (h : ∀ w ∈ W, 0 < w) : W.card ≤ nsq W := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons a W ih =>
    have h1 := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
    have h2 : 0 < a := h a (Multiset.mem_cons_self a W)
    rw [Multiset.card_cons, nsq_cons]
    nlinarith

lemma ref_ones_pos (N : ℕ) : ∀ (k : ℕ) (W : Multiset ℕ), (∀ w ∈ W, 0 < w) → nsq W = N → 1 ≤ N →
    (∀ d, Odd d → (∀ w ∈ W, d ∣ w) → d = 1) → N - W.card = k →
    Ref W (Multiset.replicate N 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro W hpos hN hN1 hd hk
    by_cases h1 : ∃ w ∈ W, Even w
    · obtain ⟨w, hw, b, hb⟩ := h1
      obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem hw
      have hw2 : w = 2 * b := by omega
      subst hw2
      have hR : Ref ((2 * b) ::ₘ U) (b ::ₘ b ::ₘ b ::ₘ b ::ₘ U) := Ref.refl.four
      have hb0 : 0 < b := by have := hpos _ hw; omega
      have hpos' : ∀ w ∈ b ::ₘ b ::ₘ b ::ₘ b ::ₘ U, 0 < w := by
        intro w hw'
        simp only [Multiset.mem_cons] at hw'
        rcases hw' with rfl | rfl | rfl | rfl | h
        any_goals exact hb0
        exact hpos w (Multiset.mem_cons_of_mem h)
      have hN' := hR.nsq.trans hN
      have hle := card_le_nsq _ hpos'
      rw [hN'] at hle
      refine hR.trans (ih _ ?_ _ hpos' hN' hN1 (fun d hodd hdiv => hd d hodd ?_) rfl)
      · simp only [Multiset.card_cons] at hle hk ⊢; omega
      · intro w hw'
        rcases Multiset.mem_cons.1 hw' with rfl | h
        · exact Dvd.dvd.mul_left (hdiv b (by simp)) 2
        · exact hdiv w (by simp [h])
    · push Not at h1
      by_cases h2 : ∃ p ∈ W, ∃ q ∈ W, q < p
      · obtain ⟨p, hp, q, hq, hlt⟩ := h2
        obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem hp
        have hq' : q ∈ U := by
          rcases Multiset.mem_cons.1 hq with h | h
          · omega
          · exact h
        obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem hq'
        obtain ⟨z, rfl⟩ : ∃ z, p = q + 2 * z := by
          have a1 := Nat.not_even_iff.1 (h1 p hp)
          have a2 := Nat.not_even_iff.1 (h1 q hq)
          exact ⟨(p - q) / 2, by omega⟩
        have hR : Ref ((q + 2 * z) ::ₘ q ::ₘ U) ((q + z) ::ₘ (q + z) ::ₘ z ::ₘ z ::ₘ U) :=
          Ref.refl.pair
        have hz0 : 0 < z := by omega
        have hpos' : ∀ w ∈ (q + z) ::ₘ (q + z) ::ₘ z ::ₘ z ::ₘ U, 0 < w := by
          intro w hw'
          simp only [Multiset.mem_cons] at hw'
          rcases hw' with rfl | rfl | rfl | rfl | h
          any_goals omega
          exact hpos w (by simp [h])
        have hN' := hR.nsq.trans hN
        have hle := card_le_nsq _ hpos'
        rw [hN'] at hle
        refine hR.trans (ih _ ?_ _ hpos' hN' hN1 (fun d hodd hdiv => hd d hodd ?_) rfl)
        · simp only [Multiset.card_cons] at hle hk ⊢; omega
        · have e1 : d ∣ z := hdiv z (by simp)
          have e2 : d ∣ q := (Nat.dvd_add_left e1).1 (hdiv (q + z) (by simp))
          intro w hw'
          simp only [Multiset.mem_cons] at hw'
          rcases hw' with rfl | rfl | h
          · exact Dvd.dvd.add e2 (Dvd.dvd.mul_left e1 2)
          · exact e2
          · exact hdiv w (by simp [h])
      · push Not at h2
        have hne : W ≠ 0 := by rintro rfl; simp [nsq] at hN; omega
        obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero hne
        have hall : ∀ w ∈ W, w = e := fun w hw => le_antisymm (h2 w hw e he) (h2 e he w hw)
        have he1 : e = 1 := hd e (Nat.not_even_iff_odd.1 (h1 e he))
          (fun w hw => by rw [hall w hw])
        subst he1
        have hW := Multiset.eq_replicate_card.2 hall
        have : W.card = N := by
          rw [← hN]
          conv_rhs => rw [hW]
          simp [Erdos86.ExactRuns.nsq]
        rw [← this, ← hW]
        exact Ref.refl

lemma ref_filter (W : Multiset ℕ) : Ref W (W.filter (fun w => 0 < w)) := by
  induction W using Multiset.induction_on with
  | empty => simpa using Ref.refl
  | cons a W ih =>
    have := ih.add {a}
    have e : ∀ U : Multiset ℕ, U + {a} = a ::ₘ U := fun U => by
      rw [add_comm, Multiset.singleton_add]
    rw [e, e] at this
    by_cases ha : 0 < a
    · rwa [Multiset.filter_cons_of_pos _ ha]
    · rw [Multiset.filter_cons_of_neg _ ha]
      have h0 : a = 0 := by omega
      subst h0
      exact this.zero

lemma ref_ones (N : ℕ) (W : Multiset ℕ) (hN : nsq W = N) (hN1 : 1 ≤ N)
    (hd : ∀ d, Odd d → (∀ w ∈ W, d ∣ w) → d = 1) : Ref W (Multiset.replicate N 1) := by
  have h := ref_filter W
  refine h.trans (ref_ones_pos N _ _ (fun w hw => (Multiset.mem_filter.1 hw).2)
    (h.nsq.trans hN) hN1 (fun d hodd hdiv => hd d hodd (fun w hw => ?_)) rfl)
  by_cases hw0 : 0 < w
  · exact hdiv w (Multiset.mem_filter.2 ⟨hw, hw0⟩)
  · have : w = 0 := by omega
    rw [this]; exact dvd_zero d

lemma ref_step (H : ℕ)
    (IH : ∀ b, 1 ≤ b → 3 * b ≤ H → ∃ W, Ref {H} (b ::ₘ W)) (a : ℕ) (h1 : 1 ≤ a)
    (h3 : 3 * a ≤ 2 * H) : ∃ W, Ref {2 * H} (a ::ₘ H ::ₘ W) := by
  have h4 : Ref {2 * H} (H ::ₘ H ::ₘ H ::ₘ H ::ₘ 0) := Ref.refl.four
  have hs : ∀ b W, Ref {H} (b ::ₘ W) → Ref {2 * H} (b ::ₘ H ::ₘ H ::ₘ H ::ₘ W) := by
    intro b W hb
    have e1 : ({H} : Multiset ℕ) + (H ::ₘ H ::ₘ H ::ₘ 0) = H ::ₘ H ::ₘ H ::ₘ H ::ₘ 0 := rfl
    have e2 : (b ::ₘ W) + (H ::ₘ H ::ₘ H ::ₘ 0) = b ::ₘ H ::ₘ H ::ₘ H ::ₘ W := by
      simp only [← Multiset.singleton_add]; abel
    have := hb.add (H ::ₘ H ::ₘ H ::ₘ 0)
    rw [e1, e2] at this
    exact h4.trans this
  by_cases c1 : 3 * a ≤ H
  · obtain ⟨W, hW⟩ := IH a h1 c1
    exact ⟨_, hs a W hW⟩
  · by_cases c2 : 2 * a = H
    · subst c2
      refine ⟨a ::ₘ a ::ₘ a ::ₘ (2 * a) ::ₘ (2 * a) ::ₘ 0, ?_⟩
      have := h4.four
      convert this using 1
      simp only [← Multiset.singleton_add]; abel
    · obtain ⟨b, z, hb, hz, hH, ha⟩ : ∃ b z, 1 ≤ b ∧ 3 * b ≤ H ∧ H = b + 2 * z ∧
          (a = b + z ∨ a = z) := by
        rcases Nat.lt_or_gt_of_ne c2 with h | h
        · exact ⟨H - 2 * a, a, by omega, by omega, by omega, Or.inr rfl⟩
        · exact ⟨2 * a - H, H - a, by omega, by omega, by omega, Or.inl (by omega)⟩
      obtain ⟨W, hW⟩ := IH b hb hz
      have h5 := hs b W hW
      have h6 : Ref {2 * H} ((b + 2 * z) ::ₘ b ::ₘ H ::ₘ H ::ₘ W) := by
        rw [← hH, Multiset.cons_swap]; exact h5
      have h7 := h6.pair
      rcases ha with rfl | rfl
      · refine ⟨(b + z) ::ₘ z ::ₘ z ::ₘ H ::ₘ W, ?_⟩
        convert h7 using 1
        simp only [← Multiset.singleton_add]; abel
      · refine ⟨(b + a) ::ₘ (b + a) ::ₘ a ::ₘ H ::ₘ W, ?_⟩
        convert h7 using 1
        simp only [← Multiset.singleton_add]; abel

lemma ref_reach (m : ℕ) : ∀ a, 1 ≤ a → 3 * a ≤ 2 ^ (m + 1) →
    ∃ W, Ref {2 ^ (m + 1)} (a ::ₘ 2 ^ m ::ₘ W) := by
  induction m with
  | zero => intro a h1 h3; norm_num at h3; omega
  | succ m ih =>
    intro a h1 h3
    have := ref_step (2 ^ (m + 1)) (fun b hb hb3 => by
      obtain ⟨W, hW⟩ := ih b hb hb3
      exact ⟨_, hW⟩) a h1 (by rw [pow_succ] at h3; omega)
    rwa [← pow_succ'] at this

lemma has_single (M : ℕ) : Has {(M : ℤ)} {M} := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ => M, by simp, fun _ _ => 1,
    ⟨fun _ _ => Or.inl rfl, fun _ _ => rfl, fun _ i j h => absurd (Subsingleton.elim i j) h⟩, ?_⟩
  intro x; simp

lemma has_change {M a c k : ℕ} {W : Multiset ℕ} (h : Has {(M : ℤ)} (a ::ₘ W))
    (hc : c = k * a + 1 ∨ c + 1 = k * a) :
    Has {(k * M : ℤ) + 1, (k * M : ℤ) - 1} (c ::ₘ W.map (fun w => k * w)) := by
  obtain ⟨r, w, rfl, σ, hσ, hS⟩ := Has.split (a := 1) ![a] (W := W) (by simpa using h)
  refine ⟨Fin 1 ⊕ Fin r, inferInstance, inferInstance, Sum.elim ![c] (fun i => k * w i),
    by rw [map_elim, Multiset.map_map]; rfl, σ, hσ, fun x => ?_⟩
  have h1 := hS x
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one,
    Set.mem_singleton_iff, Matrix.cons_val_fin_one] at h1 ⊢
  have h2 : ∑ i, ((k * w i : ℕ) : ℤ) * σ x (Sum.inr i) = k * ∑ i, (w i : ℤ) * σ x (Sum.inr i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring
  rw [h2]
  have h3 : ∑ i, (w i : ℤ) * σ x (Sum.inr i) = M - a * σ x (Sum.inl 0) := by linarith
  rw [h3]
  have hc' : (c : ℤ) = k * a + 1 ∨ (c : ℤ) = k * a - 1 := by
    rcases hc with h | h
    · left; exact_mod_cast h
    · right; have : (c : ℤ) + 1 = k * a := by exact_mod_cast h
      linarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hc' with e | e <;> rcases hσ.unit x (Sum.inl 0) with u | u <;> rw [e, u]
  · left; ring
  · right; ring
  · right; ring
  · left; ring

lemma has_two (r : ℕ) : Has {(r : ℤ) + 1, (r : ℤ) - 1} (r ::ₘ 1 ::ₘ 0) := by
  refine ⟨Fin 2, inferInstance, inferInstance, ![r, 1], by simp [Fin.univ_succ],
    fun x => ![1, if x 0 then -1 else 1], ⟨by decide, by decide, by decide⟩, ?_⟩
  intro x
  simp only [Fin.sum_univ_two, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x 0
  · left; simp
  · right; simp; ring

lemma ones_of_vector {S : Set ℤ} {N : ℕ} {W : Multiset ℕ} (h : Has S W) (hN : nsq W = N)
    (hN1 : 1 ≤ N) (hd : ∀ d, Odd d → (∀ w ∈ W, d ∣ w) → d = 1) :
    Attains S (fun _ : Fin N => 1) := by
  obtain ⟨ι, _, _, w, hw, hA⟩ := (ref_ones N W hN hN1 hd).has h
  exact hA.congr (by rw [hw]; simp)

lemma nsq_map (k : ℕ) (W : Multiset ℕ) : nsq (W.map (fun w => k * w)) = k ^ 2 * nsq W := by
  induction W using Multiset.induction_on with
  | empty => simp [nsq]
  | cons a W ih => rw [Multiset.map_cons, nsq_cons, nsq_cons, ih]; ring

lemma construction (m k a n : ℕ) (s : ℤ) (hk : 1 ≤ k)
    (ha : 3 * a ≤ 2 ^ (m + 1) ∨ 2 * a = 2 ^ (m + 1)) (hs : s = 1 ∨ s = -1)
    (hn : (n : ℤ) = (k * 2 ^ (m + 1)) ^ 2 + 1 + 2 * s * k * a) :
    Attains {(k * 2 ^ (m + 1) : ℤ) + 1, (k * 2 ^ (m + 1) : ℤ) - 1} (fun _ : Fin n => 1) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · have h := has_two (k * 2 ^ (m + 1))
    push_cast at h
    refine ones_of_vector h ?_ ?_ ?_
    · simp only [nsq_cons]
      have : (n : ℤ) = (((k * 2 ^ (m + 1)) ^ 2 + (1 ^ 2 + nsq 0) : ℕ) : ℤ) := by
        rw [hn]; simp [nsq]
      exact_mod_cast this.symm
    · have : (1 : ℤ) ≤ n := by rw [hn]; push_cast; nlinarith [sq_nonneg ((k : ℤ) * 2 ^ (m + 1))]
      exact_mod_cast this
    · intro d _ hdiv
      exact Nat.dvd_one.1 (hdiv 1 (by simp))
  · obtain ⟨W, hW⟩ : ∃ W, Ref {2 ^ (m + 1)} (a ::ₘ 2 ^ m ::ₘ W) := by
      rcases ha with h | h
      · exact ref_reach m a ha0 h
      · have : a = 2 ^ m := by rw [pow_succ] at h; omega
        subst this
        refine ⟨2 ^ m ::ₘ 2 ^ m ::ₘ 0, ?_⟩
        rw [pow_succ']
        exact Ref.refl.four
    have hka : 1 ≤ k * a := Nat.mul_pos hk ha0
    obtain ⟨c, hc, hcs⟩ : ∃ c : ℕ, (c = k * a + 1 ∨ c + 1 = k * a) ∧ (c : ℤ) = k * a + s := by
      rcases hs with rfl | rfl
      · exact ⟨k * a + 1, Or.inl rfl, by push_cast; ring⟩
      · refine ⟨k * a - 1, Or.inr (by omega), ?_⟩
        rw [Nat.cast_sub hka]; push_cast; ring
    have h := has_change (hW.has (has_single (2 ^ (m + 1)))) hc
    push_cast at h
    have hq := hW.nsq
    simp only [nsq_cons] at hq
    have hq0 : nsq {2 ^ (m + 1)} = (2 ^ (m + 1)) ^ 2 := by simp [nsq]
    rw [hq0] at hq
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hN : nsq (c ::ₘ (2 ^ m ::ₘ W).map (fun w => k * w)) = n := by
      have hq' : (a : ℤ) ^ 2 + ((2 ^ m) ^ 2 + nsq W) = (2 ^ (m + 1)) ^ 2 := by exact_mod_cast hq
      have : ((nsq (c ::ₘ (2 ^ m ::ₘ W).map (fun w => k * w)) : ℕ) : ℤ) = n := by
        rw [nsq_cons, nsq_map, nsq_cons, hn]
        push_cast
        rw [hcs]
        linear_combination (k : ℤ) ^ 2 * hq' + hs2
      exact_mod_cast this
    refine ones_of_vector h hN ?_ ?_
    · rw [← hN, Multiset.map_cons, nsq_cons, nsq_cons]
      have : 0 < (k * 2 ^ m) ^ 2 := by positivity
      omega
    · intro d hodd hdiv
      have d1 : d ∣ c := hdiv c (by simp)
      have d2 : d ∣ k * 2 ^ m := hdiv _ (by simp)
      have hcop : Nat.Coprime d (2 ^ m) :=
        Nat.Coprime.pow_right m (Nat.coprime_two_right.2 hodd)
      have d3 : d ∣ k * a := Dvd.dvd.mul_right (hcop.dvd_of_dvd_mul_right d2) a
      rcases hc with rfl | hc
      · exact Nat.dvd_one.1 ((Nat.dvd_add_right d3).1 d1)
      · rw [← hc] at d3
        exact Nat.dvd_one.1 ((Nat.dvd_add_right d1).1 d3)

section Graph

variable {n : ℕ}

lemma cube_adj {x y : Fin n → Bool} : (cube n).Adj x y ↔ ∃ i, y = fl x i := by
  constructor
  · rintro ⟨i, hi, hu⟩
    refine ⟨i, funext fun j => ?_⟩
    by_cases h : j = i
    · subst h
      have hi' : x j ≠ y j := hi
      revert hi'
      simp only [fl]
      cases x j <;> cases y j <;> simp
    · have : x j = y j := by_contra fun h' => h (hu j h')
      simp [fl, h, this]
  · rintro ⟨i, rfl⟩
    refine ⟨i, by simp [fl], fun j hj => ?_⟩
    by_contra h
    exact hj (by simp [fl, h])

lemma fl_inj {x : Fin n → Bool} {i j : Fin n} (h : fl x i = fl x j) : i = j := by
  by_contra hne
  have := congrFun h i
  simp [fl, hne] at this

lemma fl2_ne {x : Fin n → Bool} {i j : Fin n} (h : i ≠ j) : x ≠ fl (fl x i) j := by
  intro e
  have := congrFun e i
  simp [fl, h] at this

lemma square_form {a b c d : Fin n → Bool} (hac : a ≠ c) (hbd : b ≠ d) (hab : (cube n).Adj a b)
    (hbc : (cube n).Adj b c) (hcd : (cube n).Adj c d) (hda : (cube n).Adj d a) :
    ∃ i j, i ≠ j ∧ b = fl a i ∧ c = fl (fl a i) j ∧ d = fl a j := by
  obtain ⟨i, rfl⟩ := cube_adj.1 hab
  obtain ⟨j, rfl⟩ := cube_adj.1 hbc
  obtain ⟨l, rfl⟩ := cube_adj.1 hda.symm
  obtain ⟨p, hp⟩ := cube_adj.1 hcd.symm
  have hij : i ≠ j := by rintro rfl; exact hac (fl_fl a i).symm
  have hil : i ≠ l := by rintro rfl; exact hbd rfl
  have h1 : i = p := by
    by_contra h
    have := congrFun hp i
    simp [fl, hij, hil, h] at this
  subst h1
  have h2 : j = l := by
    by_contra h
    have := congrFun hp j
    simp [fl, hij.symm, h] at this
  subst h2
  exact ⟨i, j, hij, rfl, rfl, rfl⟩

lemma c4 {V : Type*} (G : SimpleGraph V) : (SimpleGraph.cycleGraph 4).Free G ↔
    ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False := by
  constructor
  · intro h a b c d hab hbc hcd hda hac hbd
    refine h ⟨⟨⟨![a, b, c, d], ?_⟩, ?_⟩⟩
    · intro u v huv
      rw [SimpleGraph.cycleGraph_adj] at huv
      fin_cases u <;> fin_cases v <;>
        first
        | exact hab | exact hbc | exact hcd | exact hda
        | exact hab.symm | exact hbc.symm | exact hcd.symm | exact hda.symm
        | exact absurd huv (by decide)
    · intro u v huv
      fin_cases u <;> fin_cases v <;>
        first
        | rfl
        | exact absurd huv hab.ne | exact absurd huv hbc.ne | exact absurd huv hcd.ne
        | exact absurd huv hda.ne | exact absurd huv hab.ne.symm | exact absurd huv hbc.ne.symm
        | exact absurd huv hcd.ne.symm | exact absurd huv hda.ne.symm | exact absurd huv hac
        | exact absurd huv hac.symm | exact absurd huv hbd | exact absurd huv hbd.symm
  · rintro h ⟨f⟩
    have adj : ∀ u v : Fin 4, (u - v = 1 ∨ v - u = 1) → G.Adj (f u) (f v) :=
      fun u v huv => f.toHom.map_adj (SimpleGraph.cycleGraph_adj.2 huv)
    exact h (f 0) (f 1) (f 2) (f 3) (adj 0 1 (by decide)) (adj 1 2 (by decide))
      (adj 2 3 (by decide)) (adj 3 0 (by decide))
      (fun e => absurd (f.injective e) (by decide)) (fun e => absurd (f.injective e) (by decide))

open Classical in
noncomputable def sg (R : SimpleGraph (Fin n → Bool)) (x : Fin n → Bool) (i : Fin n) : ℤ :=
  if R.Adj x (fl x i) then 1 else -1

lemma sg_unit (R : SimpleGraph (Fin n → Bool)) (x : Fin n → Bool) (i : Fin n) :
    sg R x i = 1 ∨ sg R x i = -1 := by
  unfold sg; split_ifs <;> simp

lemma sg_edge (R : SimpleGraph (Fin n → Bool)) (x : Fin n → Bool) (i : Fin n) :
    sg R (fl x i) i = sg R x i := by
  unfold sg; rw [fl_fl, R.adj_comm]

lemma count_edges (R : SimpleGraph (Fin n → Bool)) (hR : R ≤ cube n) :
    4 * (R.edgeSet.ncard : ℤ) = n * 2 ^ n + ∑ x, ∑ i, sg R x i := by
  classical
  have h1 := R.sum_degrees_eq_twice_card_edges
  have h2 : R.edgeSet.ncard = R.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card']; rfl
  have h3 : ∀ x, 2 * (R.degree x : ℤ) = n + ∑ i, sg R x i := by
    intro x
    have h4 : R.neighborFinset x = (univ.filter fun i => R.Adj x (fl x i)).image (fl x) := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · intro h
        obtain ⟨i, rfl⟩ := cube_adj.1 (hR h)
        exact ⟨i, h, rfl⟩
      · rintro ⟨i, h, rfl⟩; exact h
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h4,
      card_image_of_injective _ (fun i j h => fl_inj h)]
    have h5 : ∀ i, sg R x i = 2 * (if R.Adj x (fl x i) then (1 : ℤ) else 0) - 1 := by
      intro i; unfold sg; split_ifs <;> norm_num
    simp only [h5, sum_sub_distrib, ← mul_sum, sum_boole]
    simp
  have h6 : ∑ x, (R.degree x : ℤ) = 2 * R.edgeFinset.card := by exact_mod_cast h1
  have h7 := Finset.sum_congr rfl (fun x (_ : x ∈ (univ : Finset (Fin n → Bool))) => h3 x)
  rw [← mul_sum, h6, sum_add_distrib] at h7
  rw [h2]
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h7
  linarith

lemma shift (i : Fin n) (f : (Fin n → Bool) → ℤ) : ∑ x, f (fl x i) = ∑ x, f x :=
  Fintype.sum_equiv ⟨fun x => fl x i, fun x => fl x i, fun x => fl_fl x i, fun x => fl_fl x i⟩
    _ _ (fun _ => rfl)

lemma second_moment (σ : (Fin n → Bool) → Fin n → ℤ) (hu : ∀ x i, σ x i = 1 ∨ σ x i = -1)
    (he : ∀ x i, σ (fl x i) i = σ x i) :
    4 * ∑ x, (∑ i, σ x i) ^ 2 = 4 * (n * 2 ^ n) + ∑ i, ∑ j,
      if i = j then 0 else ∑ x, (σ x i + σ (fl x j) i) * (σ (fl x i) j + σ x j) := by
  have h1 : ∑ x, (∑ i, σ x i) ^ 2 = ∑ i, ∑ j, ∑ x, σ x i * σ x j := by
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_comm]
  have h2 : ∀ i j, 4 * ∑ x, σ x i * σ x j = (if i = j then 4 * 2 ^ n else 0) +
      if i = j then 0 else ∑ x, (σ x i + σ (fl x j) i) * (σ (fl x i) j + σ x j) := by
    intro i j
    split_ifs with h
    · subst h
      have : ∀ x, σ x i * σ x i = 1 := by
        intro x; rcases hu x i with h | h <;> rw [h] <;> norm_num
      simp [this]
    · have s1 := shift i (fun x => σ x i * σ x j)
      have s2 := shift j (fun x => σ x i * σ x j)
      have s3 := (shift i (fun x => σ (fl x j) i * σ (fl x j) j)).trans s2
      have s4 : ∑ x, (σ x i + σ (fl x j) i) * (σ (fl x i) j + σ x j) =
          ∑ x, σ x i * σ x j + ∑ x, σ (fl x i) i * σ (fl x i) j +
          ∑ x, σ (fl x j) i * σ (fl x j) j +
          ∑ x, σ (fl (fl x i) j) i * σ (fl (fl x i) j) j := by
        simp only [← sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [he (fl x i) j, fl_comm x i j, he (fl x j) i, he x i, he x j]
        ring
      rw [s4, s1, s2, s3]; ring
  have h3 : ∀ i, 4 * ∑ j, ∑ x, σ x i * σ x j = 4 * 2 ^ n + ∑ j,
      if i = j then 0 else ∑ x, (σ x i + σ (fl x j) i) * (σ (fl x i) j + σ x j) := by
    intro i
    rw [mul_sum, Finset.sum_congr rfl (fun j _ => h2 i j), sum_add_distrib]
    simp
  rw [h1, mul_sum, Finset.sum_congr rfl (fun i _ => h3 i), sum_add_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma expand (σ : (Fin n → Bool) → Fin n → ℤ) (r : ℤ) :
    ∑ x, (∑ i, σ x i - r) ^ 2 =
      ∑ x, (∑ i, σ x i) ^ 2 - 2 * r * ∑ x, ∑ i, σ x i + r ^ 2 * 2 ^ n := by
  have : ∀ x, (∑ i, σ x i - r) ^ 2 = (∑ i, σ x i) ^ 2 - 2 * r * ∑ i, σ x i + r ^ 2 := by
    intro x; ring
  rw [Finset.sum_congr rfl (fun x _ => this x), sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

lemma bound (σ : (Fin n → Bool) → Fin n → ℤ) (hu : ∀ x i, σ x i = 1 ∨ σ x i = -1)
    (he : ∀ x i, σ (fl x i) i = σ x i)
    (hno : ∀ x i j, i ≠ j → (σ x i + σ (fl x j) i) * (σ (fl x i) j + σ x j) ≤ 0) (r : ℤ)
    (hr : ∀ x, ∑ i, σ x i ≠ r) :
    2 * r * ∑ x, ∑ i, σ x i ≤ (n + r ^ 2 - 1) * 2 ^ n := by
  have h1 := second_moment σ hu he
  have h2 : ∑ i, ∑ j, (if i = j then 0 else
      ∑ x, (σ x i + σ (fl x j) i) * (σ (fl x i) j + σ x j)) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
    split_ifs with h
    · exact le_rfl
    · exact Finset.sum_nonpos fun x _ => hno x i j h
  have h3 := expand σ r
  have h4 : (2 : ℤ) ^ n ≤ ∑ x, (∑ i, σ x i - r) ^ 2 := by
    have : ∑ _x : Fin n → Bool, (1 : ℤ) ≤ ∑ x, (∑ i, σ x i - r) ^ 2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      have h5 : ∑ i, σ x i - r ≠ 0 := sub_ne_zero.2 (hr x)
      have : 0 < (∑ i, σ x i - r) ^ 2 := by positivity
      omega
    simpa using this
  linarith

lemma exact_sum (σ : (Fin n → Bool) → Fin n → ℤ) (hσ : Fr σ) (r : ℤ)
    (hr : ∀ x, ∑ i, σ x i = r + 1 ∨ ∑ i, σ x i = r - 1) :
    2 * r * ∑ x, ∑ i, σ x i = (n + r ^ 2 - 1) * 2 ^ n := by
  have h1 := second_moment σ hσ.unit hσ.edge
  have h2 : ∑ i, ∑ j, (if i = j then 0 else
      ∑ x, (σ x i + σ (fl x j) i) * (σ (fl x i) j + σ x j)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · rfl
    · refine Finset.sum_eq_zero fun x _ => ?_
      have := hσ.square x i j h
      rcases hσ.unit x i with a | a <;> rcases hσ.unit (fl x i) j with b | b <;>
        rcases hσ.unit (fl x j) i with c | c <;> rcases hσ.unit x j with d | d <;>
        rw [a, b, c, d] at this ⊢ <;> first | (norm_num at this; done) | norm_num
  have h3 := expand σ r
  have h4 : ∑ x, (∑ i, σ x i - r) ^ 2 = 2 ^ n := by
    have : ∀ x, (∑ i, σ x i - r) ^ 2 = 1 := by
      intro x; rcases hr x with h | h <;> rw [h] <;> ring
    simp [this]
  linarith

lemma parity (σ : Fin n → ℤ) (hu : ∀ i, σ i = 1 ∨ σ i = -1) : ∃ c, ∑ i, σ i = n - 2 * c := by
  have : (2 : ℤ) ∣ ∑ i, (1 - σ i) := by
    refine Finset.dvd_sum fun i _ => ?_
    rcases hu i with h | h <;> rw [h] <;> norm_num
  obtain ⟨c, hc⟩ := this
  refine ⟨c, ?_⟩
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hc
  linarith

lemma Good.no_mono {R : SimpleGraph (Fin n → Bool)} (h : Good R) (x : Fin n → Bool)
    (i j : Fin n) (hij : i ≠ j) :
    (sg R x i + sg R (fl x j) i) * (sg R (fl x i) j + sg R x j) ≤ 0 := by
  obtain ⟨-, h1, h2⟩ := h
  rw [c4] at h1 h2
  have e : fl (fl x j) i = fl (fl x i) j := fl_comm x j i
  have n1 : x ≠ fl (fl x i) j := fl2_ne hij
  have n2 : fl x i ≠ fl x j := fun h => hij (fl_inj h)
  have k1 : (cube n).Adj x (fl x i) := cube_adj.2 ⟨i, rfl⟩
  have k2 : (cube n).Adj (fl x i) (fl (fl x i) j) := cube_adj.2 ⟨j, rfl⟩
  have k3 : (cube n).Adj (fl (fl x i) j) (fl x j) := by
    rw [← e]; exact (cube_adj.2 ⟨i, rfl⟩ : (cube n).Adj (fl x j) (fl (fl x j) i)).symm
  have k4 : (cube n).Adj (fl x j) x := (cube_adj.2 ⟨j, rfl⟩ : (cube n).Adj x (fl x j)).symm
  have p1 : ¬(R.Adj x (fl x i) ∧ R.Adj (fl x i) (fl (fl x i) j) ∧
      R.Adj (fl (fl x i) j) (fl x j) ∧ R.Adj (fl x j) x) :=
    fun ⟨q1, q2, q3, q4⟩ => h1 _ _ _ _ q1 q2 q3 q4 n1 n2
  have p2 : ¬(¬R.Adj x (fl x i) ∧ ¬R.Adj (fl x i) (fl (fl x i) j) ∧
      ¬R.Adj (fl (fl x i) j) (fl x j) ∧ ¬R.Adj (fl x j) x) :=
    fun ⟨q1, q2, q3, q4⟩ => h2 _ _ _ _ ⟨k1, q1⟩ ⟨k2, q2⟩ ⟨k3, q3⟩ ⟨k4, q4⟩ n1 n2
  unfold sg
  rw [e, R.adj_comm (fl x j) (fl (fl x i) j), R.adj_comm x (fl x j)]
  clear h1 h2 k1 k2 k3 k4 n1 n2 e
  generalize R.Adj x (fl x i) = A at *
  generalize R.Adj (fl x i) (fl (fl x i) j) = B at *
  generalize R.Adj (fl (fl x i) j) (fl x j) = C at *
  generalize R.Adj (fl x j) x = D at *
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;> simp_all

lemma FullyFrustrated.good {R : SimpleGraph (Fin n → Bool)} (h : FullyFrustrated R) : Good R := by
  obtain ⟨hR, h⟩ := h
  refine ⟨hR, (c4 R).2 ?_, (c4 _).2 ?_⟩
  · intro a b c d h1 h2 h3 h4 hac hbd
    have := h a b c d hac hbd (hR h1) (hR h2) (hR h3) (hR h4)
    simp [redCount, h1, h2, h3, h4] at this
  · intro a b c d h1 h2 h3 h4 hac hbd
    rw [SimpleGraph.sdiff_adj] at h1 h2 h3 h4
    have := h a b c d hac hbd h1.1 h2.1 h3.1 h4.1
    simp [redCount, h1.2, h2.2, h3.2, h4.2] at this

def gr (σ : (Fin n → Bool) → Fin n → ℤ) (hσ : Fr σ) : SimpleGraph (Fin n → Bool) where
  Adj x y := ∃ i, y = fl x i ∧ σ x i = 1
  symm := ⟨fun _ _ ⟨i, h, h1⟩ => ⟨i, by rw [h, fl_fl], by rw [h, hσ.edge, h1]⟩⟩
  loopless := ⟨fun x ⟨i, h, _⟩ => by have := congrFun h i; simp [fl] at this⟩

lemma gr_adj {σ : (Fin n → Bool) → Fin n → ℤ} (hσ : Fr σ) (x : Fin n → Bool) (i : Fin n) :
    (gr σ hσ).Adj x (fl x i) ↔ σ x i = 1 := by
  constructor
  · rintro ⟨j, h, h1⟩; rw [fl_inj h]; exact h1
  · intro h; exact ⟨i, rfl, h⟩

lemma sg_gr {σ : (Fin n → Bool) → Fin n → ℤ} (hσ : Fr σ) (x : Fin n → Bool) (i : Fin n) :
    sg (gr σ hσ) x i = σ x i := by
  unfold sg
  rcases hσ.unit x i with h | h <;> simp [gr_adj, h]

lemma gr_ff {σ : (Fin n → Bool) → Fin n → ℤ} (hσ : Fr σ) : FullyFrustrated (gr σ hσ) := by
  refine ⟨fun x y ⟨i, h, _⟩ => cube_adj.2 ⟨i, h⟩, ?_⟩
  intro a b c d hac hbd h1 h2 h3 h4
  obtain ⟨i, j, hij, rfl, rfl, rfl⟩ := square_form hac hbd h1 h2 h3 h4
  have e3 : (gr σ hσ).Adj (fl (fl a i) j) (fl a j) ↔ σ (fl a j) i = 1 := by
    rw [fl_comm a i j, SimpleGraph.adj_comm, gr_adj]
  have e4 : (gr σ hσ).Adj (fl a j) a ↔ σ a j = 1 := by
    rw [SimpleGraph.adj_comm, gr_adj]
  have := hσ.square a i j hij
  unfold redCount
  simp only [e3, e4, gr_adj]
  rcases hσ.unit a i with a1 | a1 <;> rcases hσ.unit (fl a i) j with b1 | b1 <;>
    rcases hσ.unit (fl a j) i with c1 | c1 <;> rcases hσ.unit a j with d1 | d1 <;>
    rw [a1, b1, c1, d1] at this ⊢ <;> first | (norm_num at this; done) | norm_num

lemma Fr.neg {σ : (Fin n → Bool) → Fin n → ℤ} (hσ : Fr σ) : Fr (fun x i => -σ x i) :=
  ⟨fun x i => by rcases hσ.unit x i with h | h <;> simp [h],
    fun x i => by simp only [hσ.edge],
    fun x i j h => by have := hσ.square x i j h; linarith⟩

lemma gr_neg {σ : (Fin n → Bool) → Fin n → ℤ} (hσ : Fr σ) :
    gr _ hσ.neg = cube n \ gr σ hσ := by
  ext x y
  rw [SimpleGraph.sdiff_adj]
  constructor
  · rintro ⟨i, rfl, h⟩
    refine ⟨cube_adj.2 ⟨i, rfl⟩, fun h' => ?_⟩
    rw [gr_adj] at h'
    have h1 : -σ x i = 1 := h
    omega
  · rintro ⟨h, h'⟩
    obtain ⟨i, rfl⟩ := cube_adj.1 h
    rw [gr_adj] at h'
    exact ⟨i, rfl, by have := (hσ.unit x i).resolve_left h'; simp [this]⟩

end Graph

lemma values (m k a n : ℕ) (s : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (ha : 3 * a ≤ 2 ^ m ∨ 2 * a = 2 ^ m) (hs : s = 1 ∨ s = -1)
    (hn : (n : ℤ) = (k * 2 ^ m) ^ 2 + 1 + 2 * s * k * a) :
    ∃ B F : ℕ, (B : ℚ) = (n + k * 2 ^ m + s * a / 2 ^ m) * 2 ^ n / 4 ∧
      (F : ℚ) = (n - k * 2 ^ m - s * a / 2 ^ m) * 2 ^ n / 4 ∧
      IsGreatest {e | ∃ R : SimpleGraph (Fin n → Bool), Good R ∧ R.edgeSet.ncard = e} B ∧
      IsLeast {e | ∃ R : SimpleGraph (Fin n → Bool), FullyFrustrated R ∧ R.edgeSet.ncard = e} F ∧
      ∃ R : SimpleGraph (Fin n → Bool), Good R ∧ FullyFrustrated (cube n \ R) ∧
        R.edgeSet.ncard = B ∧ (cube n \ R).edgeSet.ncard = F := by
  obtain ⟨m, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  set r : ℤ := k * 2 ^ (m + 1) with hr
  have hr0 : 0 < r := by positivity
  have hodd : ∀ c : ℤ, (n : ℤ) - 2 * c ≠ r := by
    intro c h
    obtain ⟨p, hp⟩ : ∃ p : ℤ, r = 2 * p := ⟨k * 2 ^ m, by rw [hr, pow_succ]; ring⟩
    have e2 : (n : ℤ) = 2 * (p * r + s * k * a) + 1 := by
      rw [hn, sq]; nth_rewrite 1 [hp]; ring
    omega
  have hid : ((n + r ^ 2 - 1 : ℤ) : ℚ) = 2 * r * (k * 2 ^ (m + 1) + s * a / 2 ^ (m + 1)) := by
    rw [hn, hr]; push_cast; field_simp; ring
  have hrq : (0 : ℚ) < 2 * r := by exact_mod_cast (by linarith : 0 < 2 * r)
  have up : ∀ σ : (Fin n → Bool) → Fin n → ℤ, (∀ x i, σ x i = 1 ∨ σ x i = -1) →
      (∀ x i, σ (fl x i) i = σ x i) →
      (∀ x i j, i ≠ j → (σ x i + σ (fl x j) i) * (σ (fl x i) j + σ x j) ≤ 0) →
      ((∑ x, ∑ i, σ x i : ℤ) : ℚ) ≤ (k * 2 ^ (m + 1) + s * a / 2 ^ (m + 1)) * 2 ^ n := by
    intro σ h1 h2 h3
    have h4 := bound σ h1 h2 h3 r (fun x => by
      obtain ⟨c, hc⟩ := parity (σ x) (h1 x)
      rw [hc]; exact hodd c)
    generalize ∑ x, ∑ i, σ x i = X at h4 ⊢
    have h5 : ((2 * r * X : ℤ) : ℚ) ≤ (((n + r ^ 2 - 1) * 2 ^ n : ℤ) : ℚ) := by
      exact_mod_cast h4
    rw [Int.cast_mul, Int.cast_mul (n + r ^ 2 - 1 : ℤ), hid] at h5
    refine le_of_mul_le_mul_left ?_ hrq
    push_cast at h5 ⊢
    linarith
  obtain ⟨σ, hσ, hS⟩ := construction m k a n s hk ha hs hn
  have hS' : ∀ x, ∑ i, σ x i = r + 1 ∨ ∑ i, σ x i = r - 1 := by
    intro x; simpa using hS x
  have hex : ((∑ x, ∑ i, σ x i : ℤ) : ℚ) =
      (k * 2 ^ (m + 1) + s * a / 2 ^ (m + 1)) * 2 ^ n := by
    have h4 := exact_sum σ hσ r hS'
    generalize ∑ x, ∑ i, σ x i = X at h4 ⊢
    have h5 : ((2 * r * X : ℤ) : ℚ) = (((n + r ^ 2 - 1) * 2 ^ n : ℤ) : ℚ) := by
      exact_mod_cast h4
    rw [Int.cast_mul, Int.cast_mul (n + r ^ 2 - 1 : ℤ), hid] at h5
    refine mul_left_cancel₀ hrq.ne' ?_
    push_cast at h5 ⊢
    linarith
  have cq : ∀ R : SimpleGraph (Fin n → Bool), R ≤ cube n →
      4 * (R.edgeSet.ncard : ℚ) = n * 2 ^ n + ((∑ x, ∑ i, sg R x i : ℤ) : ℚ) := by
    intro R hR; exact_mod_cast count_edges R hR
  have c1 := cq _ (gr_ff hσ).1
  have c2 := cq _ (gr_ff hσ.neg).1
  simp only [sg_gr] at c1 c2
  simp only [sum_neg_distrib, Int.cast_neg] at c2
  rw [hex] at c1 c2
  refine ⟨(gr σ hσ).edgeSet.ncard, (gr _ hσ.neg).edgeSet.ncard, by linarith, by linarith,
    ⟨⟨_, (gr_ff hσ).good, rfl⟩, ?_⟩, ⟨⟨_, gr_ff hσ.neg, rfl⟩, ?_⟩,
    ⟨gr σ hσ, (gr_ff hσ).good, ?_, rfl, ?_⟩⟩
  · rintro e ⟨R, hR, rfl⟩
    have h1 := cq R hR.1
    have h2 := up (sg R) (sg_unit R) (sg_edge R) hR.no_mono
    have : (R.edgeSet.ncard : ℚ) ≤ (gr σ hσ).edgeSet.ncard := by linarith
    exact_mod_cast this
  · rintro e ⟨R, hR, rfl⟩
    have h1 := cq R hR.1
    have h2 := up (fun x i => -sg R x i)
      (fun x i => by rcases sg_unit R x i with h | h <;> simp [h])
      (fun x i => by simp only [sg_edge])
      (fun x i j h => by have := hR.good.no_mono x i j h; linarith)
    simp only [sum_neg_distrib, Int.cast_neg] at h2
    have : ((gr _ hσ.neg).edgeSet.ncard : ℚ) ≤ R.edgeSet.ncard := by linarith
    exact_mod_cast this
  · rw [← gr_neg]; exact gr_ff hσ.neg
  · rw [← gr_neg]

lemma constant (m k a n F : ℕ) (s : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (ha : 3 * a ≤ 2 ^ m ∨ 2 * a = 2 ^ m) (hs : s = 1 ∨ s = -1)
    (hn : (n : ℤ) = (k * 2 ^ m) ^ 2 + 1 + 2 * s * k * a)
    (hF : (F : ℚ) = (n - k * 2 ^ m - s * a / 2 ^ m) * 2 ^ n / 4) :
    (F : ℝ) ≤ (n - √n + (2 - √2) / √n) * 2 ^ n / 4 := by
  have hF' : (F : ℝ) = (n - k * 2 ^ m - s * a / 2 ^ m) * 2 ^ n / 4 := by exact_mod_cast hF
  have hM : (2 : ℝ) ≤ 2 ^ m := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha' : 2 * (a : ℝ) ≤ 2 ^ m := by
    have : 2 * a ≤ 2 ^ m := by omega
    exact_mod_cast this
  have hs2 : (s : ℝ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hn' : (n : ℝ) = (k * 2 ^ m) ^ 2 + 1 + 2 * s * k * a := by exact_mod_cast hn
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = s * a / 2 ^ m := ⟨_, rfl⟩
  have hu2 : u ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [hu, div_pow, mul_pow, hs2, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have hu1 := (abs_le_of_sq_le_sq' hu2 (by norm_num)).1
  have hr2 : (2 : ℝ) ≤ k * 2 ^ m := by nlinarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = k * 2 ^ m + u := ⟨_, rfl⟩
  have hnt : (n : ℝ) = t ^ 2 + 1 - u ^ 2 := by
    rw [hn', ht, hu]; field_simp; ring
  have ht0 : 3 / 2 ≤ t := by linarith
  have hn2 : (2 : ℝ) ≤ n := by nlinarith
  have hw := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hw0 := Real.sqrt_nonneg 2
  have hq := Real.sq_sqrt (show (0 : ℝ) ≤ n by linarith)
  have hq0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hw1 : 0 < 3 - 2 * √2 := by nlinarith
  have key : (n : ℝ) - (2 - √2) ≤ t * √n := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, hq]
    have h1 : ((n : ℝ) - 1) * n ≤ t ^ 2 * n :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg u]) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hn2 hw1.le]
  have h2 : √(n : ℝ) - t ≤ (2 - √2) / √n := by
    rw [le_div_iff₀ hq0]; nlinarith
  rw [hF', sub_sub, ← hu, ← ht]
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  nlinarith

theorem exact_value (m k a n : ℕ) (s : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (ha : 3 * a ≤ 2 ^ m ∨ 2 * a = 2 ^ m) (hs : s = 1 ∨ s = -1)
    (hn : (n : ℤ) = (k * 2 ^ m) ^ 2 + 1 + 2 * s * k * a) :
    ∃ B F : ℕ, (B : ℚ) = (n + k * 2 ^ m + s * a / 2 ^ m) * 2 ^ n / 4 ∧
      (F : ℚ) = (n - k * 2 ^ m - s * a / 2 ^ m) * 2 ^ n / 4 ∧
      IsGreatest {e | ∃ R : SimpleGraph (Fin n → Bool), Good R ∧ R.edgeSet.ncard = e} B ∧
      IsLeast {e | ∃ R : SimpleGraph (Fin n → Bool), FullyFrustrated R ∧ R.edgeSet.ncard = e} F ∧
      (∃ R : SimpleGraph (Fin n → Bool), Good R ∧ FullyFrustrated (cube n \ R) ∧
        R.edgeSet.ncard = B ∧ (cube n \ R).edgeSet.ncard = F) ∧
      (F : ℝ) ≤ (n - √n + (2 - √2) / √n) * 2 ^ n / 4 := by
  obtain ⟨B, F, h1, h2, h3, h4, h5⟩ := values m k a n s hm hk ha hs hn
  exact ⟨B, F, h1, h2, h3, h4, h5, constant m k a n F s hm hk ha hs hn h2⟩

end Erdos86.ExactRuns
