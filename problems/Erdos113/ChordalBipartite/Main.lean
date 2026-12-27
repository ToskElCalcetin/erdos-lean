import Mathlib

open Finset SimpleGraph Relation Asymptotics Filter

namespace Erdos113.ChordalBipartite

universe u

def IsChordalBipartite {V : Type u} (G : SimpleGraph V) : Prop :=
  G.IsBipartite ∧ ∀ k : ℕ, 6 ≤ k → ¬ (cycleGraph k).IsIndContained G

open scoped Classical in
def IsTwoDegenerate {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ x ∈ S, #{y ∈ S | G.Adj x y} ≤ 2

structure Nice {V : Type u} (G : SimpleGraph V) (c : V → Bool) : Prop where
  col : ∀ u v, G.Adj u v → c u ≠ c v
  hole : ∀ k : ℕ, 6 ≤ k → ¬ (cycleGraph k).IsIndContained G
  noK : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : V, a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
    G.Adj b₁ a₁ → G.Adj b₁ a₂ → G.Adj b₁ a₃ → G.Adj b₂ a₁ → G.Adj b₂ a₂ → G.Adj b₂ a₃ →
    G.Adj b₃ a₁ → G.Adj b₃ a₂ → G.Adj b₃ a₃ → False

def Wide {V : Type u} (G : SimpleGraph V) (u w : V) : Prop :=
  u ≠ w ∧ ∀ a b, ∃ z, z ≠ a ∧ z ≠ b ∧ G.Adj u z ∧ G.Adj w z

def Link {V : Type u} (G : SimpleGraph V) (u w : V) : Prop := G.Adj u w ∨ Wide G u w

def Good {V : Type u} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ w ∈ S, Wide G u w → ∀ a, ∃ z ∈ S, z ≠ a ∧ G.Adj u z ∧ G.Adj w z

def Reach {V : Type u} (r : V → V → Prop) (U : Set V) : V → V → Prop :=
  ReflTransGen fun u w => w ∈ U ∧ r u w

def Rest {V : Type u} (S C : Finset V) : Set V := {v | v ∈ S ∧ v ∉ C}

variable {V : Type u} {G : SimpleGraph V} {c : V → Bool} {S : Finset V}

lemma Reach.mem {r : V → V → Prop} {U : Set V} {a b : V} (h : Reach r U a b) (ha : a ∈ U) :
    b ∈ U := by
  cases h with
  | refl => exact ha
  | tail _ h => exact h.1

lemma Reach.lift {r r' : V → V → Prop} {A U : Set V} {a b : V}
    (H : ∀ u ∈ A, ∀ w ∈ A, r u w → Reach r' U u w) (h : Reach r A a b) (ha : a ∈ A) :
    Reach r' U a b := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail h₁ h₂ ih => exact ih.trans (H _ (Reach.mem h₁ ha) _ h₂.1 h₂.2)

lemma Reach.expand {A U : Set V} {a b : V} (hA : A ⊆ U) (H : ∀ u ∈ A, ∀ w ∈ A, Wide G u w →
    ∃ t ∈ U, G.Adj u t ∧ G.Adj w t) (h : Reach (Link G) A a b) (ha : a ∈ A) : Reach G.Adj U a b := by
  refine Reach.lift (fun u hu w hw huw => ?_) h ha
  rcases huw with huw | huw
  · exact ReflTransGen.single ⟨hA hw, huw⟩
  · obtain ⟨t, h1, h2, h3⟩ := H u hu w hw huw
    exact (ReflTransGen.single ⟨h1, h2⟩).tail ⟨hA hw, h3.symm⟩

lemma first_step {r : V → V → Prop} {a b : V} (h : ReflTransGen r a b) (hab : a ≠ b) :
    ∃ c, c ≠ a ∧ r a c := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hab
  | @head x y h₁ h₂ ih =>
    by_cases hxy : y = x
    · subst hxy; exact ih hab
    · exact ⟨y, hxy, h₁⟩

lemma cycle_adj {n : ℕ} {a b : Fin n} (h : a.val < b.val) :
    (cycleGraph n).Adj a b ↔ b.val = a.val + 1 ∨ b.val + 1 = a.val + n := by
  rw [cycleGraph_adj', Fin.coe_sub_iff_lt.2 h, Fin.sub_val_of_le (Fin.le_def.2 h.le)]
  have := b.isLt
  omega

lemma hole_embed (hG : ∀ k : ℕ, 6 ≤ k → ¬ (cycleGraph k).IsIndContained G)
    (x : V) (p : ℕ → V) (L : ℕ) (hL : 4 ≤ L) (hinj : ∀ i j, i < j → j ≤ L → p i ≠ p j)
    (hadj : ∀ i j, i < j → j ≤ L → (G.Adj (p i) (p j) ↔ j = i + 1))
    (hne : ∀ i ≤ L, x ≠ p i) (hx : ∀ i ≤ L, (G.Adj x (p i) ↔ i = 0 ∨ i = L)) : False := by
  apply hG (L + 2) (by omega)
  let f : Fin (L + 2) → V := fun k => if k.val = 0 then x else p (k.val - 1)
  have key : ∀ a b : Fin (L + 2), a.val < b.val →
      f a ≠ f b ∧ (G.Adj (f a) (f b) ↔ (cycleGraph (L + 2)).Adj a b) := by
    intro a b hab
    have hb := b.isLt
    have hb0 : b.val ≠ 0 := by omega
    rw [cycle_adj hab]
    by_cases ha : a.val = 0 <;> simp only [f, ha, hb0, ite_true, ite_false]
    · exact ⟨hne _ (by omega), (hx _ (by omega)).trans (by omega)⟩
    · exact ⟨hinj _ _ (by omega) (by omega), (hadj _ _ (by omega) (by omega)).trans (by omega)⟩
  refine ⟨⟨⟨f, fun a b hab => ?_⟩, fun {a b} => ?_⟩⟩
  · rcases lt_trichotomy a.val b.val with h | h | h
    exacts [absurd hab (key a b h).1, Fin.ext h, absurd hab.symm (key b a h).1]
  · change G.Adj (f a) (f b) ↔ _
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact (key a b h).2
    · rw [Fin.ext h]; simp
    · rw [G.adj_comm, (cycleGraph (L + 2)).adj_comm]; exact (key b a h).2

lemma exists_path {U : Set V} {a b : V} (ha : a ∈ U) (h : Reach G.Adj U a b) :
    ∃ L : ℕ, ∃ p : ℕ → V, p 0 = a ∧ p L = b ∧ (∀ i ≤ L, p i ∈ U) ∧
      ∀ i < L, G.Adj (p i) (p (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun _ _ => ha, fun _ h => absurd h (by omega)⟩
  | @tail x y _ h₂ ih =>
    obtain ⟨L, p, h0, h1, h3, h4⟩ := ih
    obtain ⟨h5, h6⟩ := h₂
    exact ⟨L + 1, fun i => if i ≤ L then p i else y, by grind⟩

lemma exists_induced_path {U : Set V} {a b : V} (ha : a ∈ U) (h : Reach G.Adj U a b) :
    ∃ L : ℕ, ∃ p : ℕ → V, p 0 = a ∧ p L = b ∧ (∀ i ≤ L, p i ∈ U) ∧
      (∀ i j, i < j → j ≤ L → p i ≠ p j) ∧
      ∀ i j, i < j → j ≤ L → (G.Adj (p i) (p j) ↔ j = i + 1) := by
  classical
  have ex := exists_path ha h
  obtain ⟨p, h0, h1, h2, h3⟩ := Nat.find_spec ex
  have hmin := fun m hm => Nat.find_min ex (m := m) hm
  generalize Nat.find ex = L at *
  have cut : ∀ i j d, i < j → j ≤ L → 0 < d → i + d ≤ j → j ≤ i + d + 1 →
      (j = i + d → p i = p j) → (j = i + d + 1 → G.Adj (p i) (p j)) → False := by
    intro i j d hij hj hd h4 h5 h6 h7
    refine hmin (L - d) (by omega) ⟨fun k => if k ≤ i then p k else p (k + d), by simp [h0],
      by grind, by grind, fun k hk => ?_⟩
    have h8 := h3 k (by omega)
    have h9 := h3 (k + d) (by omega)
    grind
  exact ⟨L, p, h0, h1, h2, fun i j hij hj e => cut i j (j - i) hij hj (by omega) (by omega)
    (by omega) (fun _ => e) (by omega), fun i j hij hj => ⟨fun e => by_contra fun hne =>
      cut i j (j - i - 1) hij hj (by omega) (by omega) (by omega) (by omega) (fun _ => e),
    fun e => e ▸ h3 i (by omega)⟩⟩

lemma bool_eq {a b c : Bool} (h₁ : a ≠ c) (h₂ : b ≠ c) : a = b := by
  revert a b c; decide

lemma chain (N : Nice G c) {U : Set V} {a b : V} (ha : a ∈ U)
    (h : Reach G.Adj U a b) (X : Set V) (hX : X.Nonempty)
    (hXU : ∀ x ∈ X, x ∉ U ∧ G.Adj x a ∧ G.Adj x b) :
    ReflTransGen (fun u w => ∃ t ∈ U, G.Adj u t ∧ G.Adj w t ∧ w ∈ U ∧ ∀ x ∈ X, G.Adj x w) a b := by
  classical
  obtain ⟨L, p, h0, h1, h2, h3, h4⟩ := exists_induced_path ha h
  have col : ∀ i < L, c (p i) ≠ c (p (i + 1)) := fun i hi =>
    N.col _ _ ((h4 i (i + 1) (by omega) (by omega)).2 rfl)
  have step : ∀ x ∈ X, ∀ i < L, G.Adj x (p i) → i + 2 ≤ L ∧ G.Adj x (p (i + 2)) := by
    intro x hx i hi hxi
    have ex : ∃ k, i < k ∧ k ≤ L ∧ G.Adj x (p k) := ⟨L, hi, le_refl _, h1 ▸ (hXU x hx).2.2⟩
    obtain ⟨j1, j2, j3⟩ := Nat.find_spec ex
    have hmin := fun m hm => Nat.find_min ex (m := m) hm
    generalize Nat.find ex = j at *
    have e : c (p i) = c (p j) := bool_eq (N.col _ _ hxi).symm (N.col _ _ j3).symm
    rcases (by omega : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ i + 4 ≤ j) with rfl | rfl | rfl | hj
    · exact absurd e (col i hi)
    · exact ⟨j2, j3⟩
    · have e1 := bool_eq (col i (by omega)) (col (i + 1) (by omega)).symm
      exact absurd (e1.symm.trans e) (col (i + 2) (by omega))
    · refine (hole_embed N.hole x (fun k => p (i + k)) (j - i) (by omega)
        (fun s t hst ht => h3 _ _ (by omega) (by omega))
        (fun s t hst ht => (h4 _ _ (by omega) (by omega)).trans (by omega))
        (fun s hs e => (hXU x hx).1 (e ▸ h2 _ (by omega))) fun s hs => ⟨fun hs' => ?_, ?_⟩).elim
      · by_contra hcon
        exact hmin (i + s) (by omega) ⟨by omega, by omega, hs'⟩
      · rintro (rfl | rfl)
        · exact hxi
        · rwa [show i + (j - i) = j by omega]
  have main : ∀ k, 2 * k ≤ L → (∀ x ∈ X, G.Adj x (p (2 * k))) ∧
      ReflTransGen (fun u w => ∃ t ∈ U, G.Adj u t ∧ G.Adj w t ∧ w ∈ U ∧ ∀ x ∈ X, G.Adj x w)
        a (p (2 * k)) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun x hx => by simpa [h0] using (hXU x hx).2.1, by simp [h0]; rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hx := fun x hx => (step x hx (2 * k) (by omega) (i1 x hx)).2
      exact ⟨hx, i2.tail ⟨p (2 * k + 1), h2 _ (by omega), (h4 _ _ (by omega) (by omega)).2 rfl,
        ((h4 (2 * k + 1) (2 * k + 2) (by omega) (by omega)).2 (by omega)).symm,
        h2 _ (by omega), hx⟩⟩
  obtain ⟨x, hx⟩ := hX
  rcases Nat.even_or_odd' L with ⟨k, rfl | rfl⟩
  · exact h1 ▸ (main k le_rfl).2
  · have := step x hx (2 * k) (by omega) ((main k (by omega)).1 x hx)
    omega

def Com (G : SimpleGraph V) (S : Finset V) (y₁ y₂ z : V) : Prop :=
  z ∈ S ∧ G.Adj y₁ z ∧ G.Adj y₂ z

def Three (G : SimpleGraph V) (S : Finset V) (y₁ y₂ : V) : Prop :=
  ∀ a b, ∃ z, Com G S y₁ y₂ z ∧ z ≠ a ∧ z ≠ b

lemma three_of {y₁ y₂ z₁ z₂ z₃ : V} (h₁ : Com G S y₁ y₂ z₁) (h₂ : Com G S y₁ y₂ z₂)
    (h₃ : Com G S y₁ y₂ z₃) (n₁ : z₁ ≠ z₂) (n₂ : z₁ ≠ z₃) (n₃ : z₂ ≠ z₃) : Three G S y₁ y₂ := by
  intro a b
  rcases (by grind : (z₁ ≠ a ∧ z₁ ≠ b) ∨ (z₂ ≠ a ∧ z₂ ≠ b) ∨ (z₃ ≠ a ∧ z₃ ≠ b)) with h | h | h
  exacts [⟨z₁, h₁, h⟩, ⟨z₂, h₂, h⟩, ⟨z₃, h₃, h⟩]

lemma fork [DecidableEq V] (N : Nice G c) (hS : Good G S) {M : Set V} {y₁ y₂ : V}
    (hSM : ∀ v ∈ S, v ∈ M) (hbig : Three G S y₁ y₂)
    (hM : ∀ u ∈ S, ∀ w ∈ S, Wide G u w → ∃ t ∈ M, t ≠ y₁ ∧ t ≠ y₂ ∧ G.Adj u t ∧ G.Adj w t)
    (K : ∀ z₁ z₂ z₃, ∀ t ∈ M, Com G S y₁ y₂ z₁ → Com G S y₁ y₂ z₂ → Com G S y₁ y₂ z₃ → z₁ ≠ z₂ →
      z₁ ≠ z₃ → z₂ ≠ z₃ → t ≠ y₁ → t ≠ y₂ → G.Adj z₁ t → G.Adj z₂ t → G.Adj z₃ t → False) :
    ∃ z₀ z' z'', Com G S y₁ y₂ z₀ ∧ Com G S y₁ y₂ z' ∧ Com G S y₁ y₂ z'' ∧ z' ≠ z₀ ∧ z'' ≠ z₀ ∧
      ¬ Reach (Link G) (Rest S {y₁, z₀, y₂}) z' z'' := by
  by_contra hcon
  push Not at hcon
  obtain ⟨zc, hc, -⟩ := hbig y₁ y₁
  have hz := N.col _ _ hc.2.1
  have hy : c y₁ = c y₂ := bool_eq hz (N.col _ _ hc.2.2)
  have hzS : ∀ z, G.Adj y₁ z → c z = c zc := fun z h => bool_eq (N.col _ _ h).symm hz.symm
  have hyS : ∀ t z, G.Adj y₁ z → G.Adj z t → c t = c y₁ := fun t z h h' =>
    bool_eq (N.col _ _ h').symm (N.col _ _ h)
  have T : ∀ z₀ z' z'', Com G S y₁ y₂ z₀ → Com G S y₁ y₂ z' → Com G S y₁ y₂ z'' → z' ≠ z₀ →
      z'' ≠ z₀ → ReflTransGen (fun u w => ∃ t ∈ M, t ≠ y₁ ∧ t ≠ y₂ ∧ G.Adj u t ∧ G.Adj w t ∧
        Com G S y₁ y₂ w ∧ w ≠ z₀) z' z'' := by
    intro z₀ z' z'' ha hb hd b2 d2
    have R' : Reach G.Adj {v | v ≠ y₁ ∧ v ≠ y₂ ∧ v ≠ z₀ ∧ v ∈ M ∧ (c v = c zc → v ∈ S)} z' z'' := by
      refine Reach.expand (fun w hw => by have := hw.1; have := hw.2; grind) ?_
        (hcon z₀ z' z'' ha hb hd b2 d2) ⟨hb.1, by simp [b2, hb.2.1.ne', hb.2.2.ne']⟩
      rintro u ⟨u1, u2⟩ w ⟨w1, w2⟩ huw
      have hz₀ := hzS z₀ ha.2.1
      by_cases hu : c u = c zc
      · obtain ⟨t, t0, t1, t2, t3, t4⟩ := hM u u1 w w1 huw
        have := N.col _ _ t3
        exact ⟨t, ⟨t1, t2, by grind, t0, by grind⟩, t3, t4⟩
      · obtain ⟨t, t1, t2, t3, t4⟩ := hS u u1 w w1 huw z₀
        have h5 : c u = c y₁ := bool_eq hu hz
        have := N.col _ _ t3
        exact ⟨t, ⟨by grind, by grind, t2, hSM t t1, fun _ => t1⟩, t3, t4⟩
    refine ReflTransGen.mono ?_ _ _ (chain N (by exact ⟨hb.2.1.ne', hb.2.2.ne', b2, hSM _ hb.1,
      fun _ => hb.1⟩) R' {y₁, y₂} ⟨y₁, by simp⟩ ?_)
    · rintro u w ⟨t, ⟨t1, t2, -, t0, -⟩, t3, t4, ⟨-, -, w3, -, w4⟩, w5⟩
      have w6 := w5 y₁ (by simp)
      exact ⟨t, t0, t1, t2, t3, t4, ⟨w4 (hzS w w6), w6, w5 y₂ (by simp)⟩, w3⟩
    · rintro x (rfl | rfl)
      exacts [⟨fun h => h.1 rfl, hb.2.1, hd.2.1⟩, ⟨fun h => h.2.1 rfl, hb.2.2, hd.2.2⟩]
  obtain ⟨zb, hb, d2, -⟩ := hbig zc zc
  obtain ⟨za, ha, a2, a3⟩ := hbig zc zb
  obtain ⟨n, n0, t₁, o1, n1, n2, n3, n4, n5, n8⟩ := first_step (T zc za zb hc ha hb a2 d2) a3
  obtain ⟨n', m0, t₂, o2, m1, m2, m3, m4, m5, m8⟩ := first_step (T za n zc ha n5 hc n0 a2.symm) n8
  have ht₁ := hyS _ _ n5.2.1 n4
  have ht₂ := hyS _ _ n5.2.1 m3
  have hn := hzS n n5.2.1
  obtain ⟨U, hU⟩ : ∃ U : Set V, ∀ v, v ∈ U ↔ v = t₁ ∨ v = t₂ ∨ (Com G S y₁ y₂ v ∧ v ≠ n) ∨
      (c v = c y₁ ∧ ¬ G.Adj n v) := ⟨{v | _}, fun _ => Iff.rfl⟩
  have R2 : Reach G.Adj U za n' := by
    refine Reach.lift (A := {v | Com G S y₁ y₂ v ∧ v ≠ n}) ?_
      (ReflTransGen.mono ?_ _ _ (T n za n' n5 ha m5 n0.symm m0)) ⟨ha, n0.symm⟩
      (r := fun u w => ∃ t ∈ M, t ≠ y₁ ∧ t ≠ y₂ ∧ G.Adj u t ∧ G.Adj w t)
    · rintro u ⟨u1, u2⟩ w ⟨w1, w2⟩ ⟨t, h0, h1, h2, h3, h4⟩
      by_cases huw : u = w
      · exact huw ▸ ReflTransGen.refl
      · have ht : t ∈ U := (hU t).2 (Or.inr (Or.inr (Or.inr ⟨hyS t u u1.2.1 h3,
          fun h5 => K u w n t h0 u1 w1 n5 huw u2 w2 h1 h2 h3 h4 h5⟩)))
        exact (ReflTransGen.single ⟨ht, h3⟩).tail ⟨(hU w).2 (by simp [w1, w2]), h4.symm⟩
    · rintro u w ⟨t, h0, h1, h2, h3, h4, h5⟩
      exact ⟨h5, t, h0, h1, h2, h3, h4⟩
  have ht : t₁ ≠ t₂ := by
    rintro rfl
    exact K za n' n t₁ o1 ha m5 n5 m8.symm n0.symm m0 n1 n2 n3 m4 m3
  have R3 : Reach G.Adj U t₁ t₂ := ((ReflTransGen.single ⟨(hU za).2 (by simp [ha, n0.symm]),
    n3.symm⟩).trans R2).tail ⟨(hU t₂).2 (by simp), m4⟩
  have hnU : n ∉ U := fun h => by have := (hU n).1 h; grind
  obtain ⟨w, w0, q, q1, q2, q3, w1, w2⟩ := first_step (chain N ((hU t₁).2 (by simp)) R3 {n}
    ⟨n, rfl⟩ (by rintro x rfl; exact ⟨hnU, n4, m3⟩)) ht
  have w3 := w2 n rfl
  obtain rfl : w = t₂ := by
    rcases (hU w).1 w1 with h | h | h | h
    exacts [absurd h w0, h, absurd (hn.trans (hzS w h.1.2.1).symm) (N.col _ _ w3), absurd w3 h.2]
  have q4 := N.col _ _ q2
  have q5 : Com G S y₁ y₂ q ∧ q ≠ n := by have := (hU q).1 q1; grind
  have e1 : q = za := by_contra fun h =>
    K q za n t₁ o1 q5.1 ha n5 h q5.2 n0.symm n1 n2 q2.symm n3 n4
  have e2 : q = n' := by_contra fun h => K q n' n w o2 q5.1 m5 n5 h q5.2 m0 m1 m2 q3.symm m4 m3
  exact m8 (e2.symm.trans e1)

lemma Wide.symm {u w : V} (h : Wide G u w) : Wide G w u :=
  ⟨h.1.symm, fun a b => (h.2 a b).imp fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.2, hz.2.2.1⟩⟩

lemma Link.symm {u w : V} (h : Link G u w) : Link G w u :=
  h.imp (fun h => h.symm) Wide.symm

lemma Reach.exit {r : V → V → Prop} {U K : Set V} {a b : V} (h : Reach r U a b) :
    Reach r K a b ∨ ∃ k k', Reach r K a k ∧ r k k' ∧ k' ∈ U ∧ k' ∉ K := by
  induction h with
  | refl => exact Or.inl ReflTransGen.refl
  | @tail x y _ h₂ ih =>
    rcases ih with ih | ih
    · by_cases hy : y ∈ K
      exacts [Or.inl (ih.tail ⟨hy, h₂.2⟩), Or.inr ⟨x, y, ih, h₂.2, h₂.1, hy⟩]
    · exact Or.inr ih

lemma Nice.not_wide (N : Nice G c) {u w : V} (h : G.Adj u w) : ¬ Wide G u w := by
  rintro ⟨-, h'⟩
  obtain ⟨z, -, -, h1, h2⟩ := h' u u
  exact N.col _ _ h (bool_eq (N.col _ _ h1) (N.col _ _ h2))

def Cyc (G : SimpleGraph V) (S : Finset V) (a b c d : V) : Prop :=
  (∀ v, v ∈ S ↔ v = a ∨ v = b ∨ v = c ∨ v = d) ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
    a ≠ c ∧ b ≠ d

lemma Cyc.rot {a b c d : V} (h : Cyc G S a b c d) : Cyc G S b c d a :=
  ⟨fun v => (h.1 v).trans (by tauto), h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.2.2.2.2.2,
    h.2.2.2.2.2.1.symm⟩

variable [DecidableEq V]

def Adm (G : SimpleGraph V) (C : Finset V) : Prop :=
  C = ∅ ∨ (∃ a, C = {a}) ∨ (∃ a b, G.Adj a b ∧ C = {a, b}) ∨
    ∃ u z w, G.Adj u z ∧ G.Adj w z ∧ Wide G u w ∧ C = {u, z, w}

lemma Adm.link {C : Finset V} (h : Adm G C) {u w : V} (hu : u ∈ C) (hw : w ∈ C) (huw : u ≠ w) :
    Link G u w := by
  have e := fun a b (h : G.Adj a b) => h.symm
  rcases h with rfl | ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨a, z, b, h1, h2, h3, rfl⟩
  · simp at hu
  all_goals grind [Link, Wide.symm]

def NoCut (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ C ⊆ S, Adm G C → (∀ u ∈ C, ∀ w ∈ C, ¬ Wide G u w) → ∀ z' ∈ Rest S C, ∀ z'' ∈ Rest S C,
    Reach (Link G) (Rest S C) z' z''

lemma case_two (N : Nice G c) (hS : Good G S) (no : ∀ b ∈ S, ¬ Three G S b b) (H : NoCut G S) :
    S = ∅ ∨ (∃ a, S = {a}) ∨ (∃ a b, G.Adj a b ∧ S = {a, b}) ∨ ∃ a b c d, Cyc G S a b c d := by
  rcases S.eq_empty_or_nonempty with h | ⟨a₀, ha₀⟩
  · exact Or.inl h
  have H0 : ∀ u ∈ S, ∀ w ∈ S, Reach (Link G) (Rest S ∅) u w := fun u hu w hw =>
    H ∅ (by simp) (Or.inl rfl) (by simp) u ⟨hu, by simp⟩ w ⟨hw, by simp⟩
  have H1 : ∀ a ∈ S, ∀ u ∈ S, u ≠ a → ∀ w ∈ S, w ≠ a → Reach (Link G) (Rest S {a}) u w :=
    fun a ha u hu hua w hw hwa => H {a} (by simpa) (Or.inr (Or.inl ⟨a, rfl⟩))
      (by simpa using fun h => h.1 rfl) u ⟨hu, by simpa⟩ w ⟨hw, by simpa⟩
  by_cases hs1 : S = {a₀}
  · exact Or.inr (Or.inl ⟨a₀, hs1⟩)
  obtain ⟨b₀, hb₀, hab₀⟩ : ∃ b ∈ S, b ≠ a₀ := by grind
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ S, ∃ b ∈ S, G.Adj a b := by
    obtain ⟨w, w0, w1, h | h⟩ := first_step (H0 a₀ ha₀ b₀ hb₀) hab₀.symm
    · exact ⟨a₀, ha₀, w, w1.1, h⟩
    · obtain ⟨z, z1, -, z2, -⟩ := hS a₀ ha₀ w w1.1 h a₀
      exact ⟨a₀, ha₀, z, z1, z2⟩
  by_cases hs2 : S = {a, b}
  · exact Or.inr (Or.inr (Or.inl ⟨a, b, hab, hs2⟩))
  obtain ⟨x, hx, hxa, hxb⟩ : ∃ x ∈ S, x ≠ a ∧ x ≠ b := by grind
  obtain ⟨p, hp, q, hq, hpq, hbp, hbq⟩ : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ G.Adj b p ∧ G.Adj b q := by
    obtain ⟨w, w0, ⟨w1, w2⟩, h | h⟩ := first_step (H1 a ha b hb hab.ne' x hx hxa) hxb.symm
    · exact ⟨a, ha, w, w1, by grind, hab.symm, h⟩
    · obtain ⟨p, p1, -, p2, -⟩ := hS b hb w w1 h b
      obtain ⟨q, q1, q3, q2, -⟩ := hS b hb w w1 h p
      exact ⟨p, p1, q, q1, q3.symm, p2, q2⟩
  have R : Reach G.Adj (Rest S {b}) p q := by
    refine Reach.expand (subset_refl _) (fun u hu w hw h => ?_) (H1 b hb p hp hbp.ne' q hq hbq.ne')
      ⟨hp, by simpa using hbp.ne'⟩
    obtain ⟨z, z1, z2, z3⟩ := hS u hu.1 w hw.1 h b
    exact ⟨z, ⟨z1, by simpa using z2⟩, z3⟩
  obtain ⟨w, w0, t, ⟨t1, t2⟩, t3, t4, ⟨w1, w2⟩, w3⟩ := first_step (chain N
    (by exact ⟨hp, by simpa using hbp.ne'⟩) R {b} ⟨b, rfl⟩
    (by rintro x rfl; exact ⟨fun h => h.2 (by simp), hbp, hbq⟩)) hpq
  have hQ : Cyc G {b, p, t, w} b p t w :=
    ⟨by simp, hbp, t3, t4.symm, (w3 b rfl).symm, by grind, w0.symm⟩
  have hQS : ({b, p, t, w} : Finset V) ⊆ S := by
    intro v hv
    rcases (hQ.1 v).1 hv with rfl | rfl | rfl | rfl <;> assumption
  refine Or.inr (Or.inr (Or.inr ⟨b, p, t, w, ?_⟩))
  have cl' : ∀ a b' c' d', Cyc G {b, p, t, w} a b' c' d' → ∀ k ∈ S, G.Adj a k →
      k ∈ ({b, p, t, w} : Finset V) := fun a b' c' d' h k hk hak => by_contra fun hkQ => by
    have m := fun v hv => hQS ((h.1 v).2 hv)
    have e1 := h.2.1
    have e4 := h.2.2.2.2.1.symm
    exact no a (m a (by simp)) (three_of ⟨m b' (by simp), e1, e1⟩ ⟨m d' (by simp), e4, e4⟩
      ⟨hk, hak, hak⟩ h.2.2.2.2.2.2 (fun e => hkQ (e ▸ (h.1 b').2 (by simp)))
      fun e => hkQ (e ▸ (h.1 d').2 (by simp)))
  have cl : ∀ a ∈ ({b, p, t, w} : Finset V), ∀ k ∈ S, G.Adj a k → k ∈ ({b, p, t, w} : Finset V) := by
    intro a ha
    rcases (hQ.1 a).1 ha with rfl | rfl | rfl | rfl
    exacts [cl' _ _ _ _ hQ, cl' _ _ _ _ hQ.rot, cl' _ _ _ _ hQ.rot.rot, cl' _ _ _ _ hQ.rot.rot.rot]
  by_cases hne : S ⊆ {b, p, t, w}
  · rwa [← Finset.Subset.antisymm hne hQS] at hQ
  obtain ⟨s, hs, hsQ⟩ := Finset.not_subset.1 hne
  exfalso
  rcases Reach.exit (K := {v | v ∈ ({b, p, t, w} : Finset V)}) (H0 b hb s hs) with
    h | ⟨k, k', h1, h2, ⟨h3, -⟩, h4⟩
  · exact hsQ (Reach.mem h (by simp))
  · have hk : k ∈ ({b, p, t, w} : Finset V) := Reach.mem h1 (by simp)
    rcases h2 with h2 | h2
    · exact h4 (cl k hk k' h3 h2)
    · obtain ⟨z, z1, -, z2, z3⟩ := hS k (hQS hk) k' h3 h2 k
      exact h4 (cl z (cl k hk z z1 z2) k' h3 z3.symm)

lemma Adm.side {R C K L : Finset V} (h : Adm G R) (hKL : ∀ k ∈ K, ∀ l ∈ L, ¬ Link G k l)
    (hd : Disjoint K L) (hR : R ⊆ C ∪ K ∪ L) : R ⊆ C ∪ K ∨ R ⊆ C ∪ L := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨u, hu, hu'⟩ := Finset.not_subset.1 hcon.1
  obtain ⟨w, hw, hw'⟩ := Finset.not_subset.1 hcon.2
  have h3 : u ∈ L := by grind
  have h4 : w ∈ K := by grind
  exact hKL w h4 u h3 (h.link hw hu fun e => Finset.disjoint_left.1 hd h4 (e ▸ h3))

def Rooted (G : SimpleGraph V) (P : Finset V → Finset V → Prop) (S : Finset V) : Prop :=
  ∀ R ⊆ S, Adm G R → P S R

theorem cut_induction (N : Nice G c) (P : Finset V → Finset V → Prop) (h0 : P ∅ ∅)
    (h1 : ∀ a, Rooted G P {a}) (h2 : ∀ a b, G.Adj a b → Rooted G P {a, b})
    (h4 : ∀ S a b c d, Cyc G S a b c d → Rooted G P S)
    (hcut : ∀ C K L R : Finset V, Adm G C → Disjoint C K → Disjoint C L → Disjoint K L →
      L.Nonempty → (∀ k ∈ K, ∀ l ∈ L, ¬ Link G k l) → Rooted G P (C ∪ K) → Rooted G P (C ∪ L) →
      Adm G R → R ⊆ C ∪ K → P (C ∪ K ∪ L) R) (S : Finset V) (hS : Good G S) : Rooted G P S := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
  have mk : ∀ C ⊆ S, Adm G C → ∀ z' ∈ Rest S C, ∀ z'' ∈ Rest S C,
      (∀ u ∈ C, ∀ w ∈ C, Wide G u w → (∃ z ∈ C, G.Adj u z ∧ G.Adj w z) ∧
        (G.Adj u z' ∧ G.Adj w z') ∧ G.Adj u z'' ∧ G.Adj w z'') →
      ¬ Reach (Link G) (Rest S C) z' z'' → Rooted G P S := by
    intro C hCS hC z' hz' z'' hz'' hW hR
    obtain ⟨K, hK⟩ : ∃ K : Finset V, ∀ v, v ∈ K ↔ (v ∈ S ∧ v ∉ C) ∧ Reach (Link G) (Rest S C) z' v :=
      ⟨S.filter fun v => v ∉ C ∧ Reach (Link G) (Rest S C) z' v, by simp [and_assoc]⟩
    obtain ⟨L, hL⟩ : ∃ L : Finset V, ∀ v, v ∈ L ↔ (v ∈ S ∧ v ∉ C) ∧ ¬ Reach (Link G) (Rest S C) z' v :=
      ⟨S.filter fun v => v ∉ C ∧ ¬ Reach (Link G) (Rest S C) z' v, by simp [and_assoc]⟩
    have k1 : z' ∈ K := (hK z').2 ⟨hz', ReflTransGen.refl⟩
    have l1 : z'' ∈ L := (hL z'').2 ⟨hz'', hR⟩
    have hKL : ∀ k ∈ K, ∀ l ∈ L, ¬ Link G k l := fun k hk l hl h =>
      ((hL l).1 hl).2 (((hK k).1 hk).2.tail ⟨((hL l).1 hl).1, h⟩)
    have e : ∀ v, v ∈ S ↔ v ∈ C ∨ v ∈ K ∨ v ∈ L := by grind
    have d : ∀ v, (v ∈ K → v ∉ C ∧ v ∉ L) ∧ (v ∈ L → v ∉ C) := by grind
    clear hK hL
    have side : ∀ A ⊆ S, ∀ z₁ ∈ A, z₁ ∉ C → (∀ u ∈ A, ∀ z ∈ S, G.Adj u z → z ∈ C ∪ A) →
        (∀ u ∈ C, ∀ w ∈ C, Wide G u w → G.Adj u z₁ ∧ G.Adj w z₁) → Good G (C ∪ A) := by
      intro A hA z₁ h1 h2 h3 h5 u hu w hw huw a
      by_cases h : u ∈ C ∧ w ∈ C
      · obtain ⟨⟨z, h6⟩, -⟩ := hW u h.1 w h.2 huw
        have := h5 u h.1 w h.2 huw
        by_cases ha : z = a
        exacts [⟨z₁, by grind, by grind, this⟩, ⟨z, by grind, ha, h6.2⟩]
      · obtain ⟨z, z1, z2, z3, z4⟩ := hS u (by grind) w (by grind) huw a
        exact ⟨z, by grind, z2, z3, z4⟩
    have eS : S = C ∪ K ∪ L := Finset.ext fun v => by simp only [Finset.mem_union, e v, or_assoc]
    have g1 := side K (by grind) z' k1 (by grind)
      (fun u hu z hz h => by have := hKL u hu z; grind [Link]) fun u hu w hw h => (hW u hu w hw h).2.1
    have g2 := side L (by grind) z'' l1 (by grind)
      (fun u hu z hz h => by have := hKL z; have := h.symm; grind [Link])
      fun u hu w hw h => (hW u hu w hw h).2.2
    have p1 := ih (C ∪ K) (Finset.ssubset_iff_subset_ne.2 ⟨by grind, by grind⟩) g1
    have p2 := ih (C ∪ L) (Finset.ssubset_iff_subset_ne.2 ⟨by grind, by grind⟩) g2
    have d1 : Disjoint C K := Finset.disjoint_left.2 (by grind)
    have d2 : Disjoint C L := Finset.disjoint_left.2 (by grind)
    have d3 : Disjoint K L := Finset.disjoint_left.2 (by grind)
    intro R hR hA
    rw [eS] at hR ⊢
    rcases hA.side hKL d3 hR with h | h
    · exact hcut C K L R hC d1 d2 d3 ⟨z'', l1⟩ hKL p1 p2 hA h
    · rw [Finset.union_right_comm]
      exact hcut C L K R hC d2 d1 d3.symm ⟨z', k1⟩ (fun l hl k hk h => hKL k hk l hl h.symm) p2 p1
        hA h
  have go : ∀ M : Set V, ∀ y₁ ∈ S, ∀ y₂ ∈ S, (∀ v ∈ S, v ∈ M) → Three G S y₁ y₂ →
      (∀ u ∈ S, ∀ w ∈ S, Wide G u w → ∃ t ∈ M, t ≠ y₁ ∧ t ≠ y₂ ∧ G.Adj u t ∧ G.Adj w t) →
      (∀ z₁ z₂ z₃, ∀ t ∈ M, Com G S y₁ y₂ z₁ → Com G S y₁ y₂ z₂ → Com G S y₁ y₂ z₃ → z₁ ≠ z₂ →
        z₁ ≠ z₃ → z₂ ≠ z₃ → t ≠ y₁ → t ≠ y₂ → G.Adj z₁ t → G.Adj z₂ t → G.Adj z₃ t → False) →
      (∀ z, Com G S y₁ y₂ z → Adm G {y₁, z, y₂}) → Rooted G P S := by
    intro M y₁ m1 y₂ m2 hSM hb hM K hA
    obtain ⟨z₀, z', z'', hz, ha, hb, n1, n2, hR⟩ := fork N hS hSM hb hM K
    refine mk {y₁, z₀, y₂} (by grind [Com]) (hA z₀ hz) z'
      ⟨ha.1, by simp [n1, ha.2.1.ne', ha.2.2.ne']⟩ z''
      ⟨hb.1, by simp [n2, hb.2.1.ne', hb.2.2.ne']⟩ ?_ hR
    intro u hu w hw' huw
    obtain ⟨⟨-, z2, z3⟩, ⟨-, a2, a3⟩, -, b2, b3⟩ := And.intro hz (And.intro ha hb)
    have q := fun a b (h : G.Adj a b) => And.intro (N.not_wide h) (N.not_wide h.symm)
    have q1 := q _ _ z2
    have q2 := q _ _ z3
    have q5 := huw.1
    have : (u = y₁ ∧ w = y₂) ∨ (u = y₂ ∧ w = y₁) := by
      clear q K hM hSM hA ih mk hcut h0 h1 h2 h4
      grind
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨⟨z₀, by simp, z2, z3⟩, ⟨a2, a3⟩, b2, b3⟩, ⟨⟨z₀, by simp, z3, z2⟩, ⟨a3, a2⟩, b3, b2⟩]
  by_cases big : ∃ y₁ ∈ S, ∃ y₂ ∈ S, y₁ ≠ y₂ ∧ Three G S y₁ y₂
  · obtain ⟨y₁, m1, y₂, m2, hne, hb⟩ := big
    exact go Set.univ y₁ m1 y₂ m2 (fun _ _ => trivial) hb
      (fun u _ w _ h => (h.2 y₁ y₂).imp fun _ h => ⟨trivial, h⟩)
      (fun z₁ z₂ z₃ t _ h1 h2 h3 a1 a2 a3 a4 a5 e1 e2 e3 => N.noK z₁ z₂ z₃ y₁ y₂ t a1 a2 a3 hne
        a4.symm a5.symm h1.2.1 h2.2.1 h3.2.1 h1.2.2 h2.2.2 h3.2.2 e1.symm e2.symm e3.symm)
      fun z hz => Or.inr (Or.inr (Or.inr ⟨y₁, z, y₂, hz.2.1, hz.2.2,
        ⟨hne, fun a b => (hb a b).imp fun _ h => ⟨h.2.1, h.2.2, h.1.2⟩⟩, rfl⟩))
  by_cases big2 : ∃ b ∈ S, Three G S b b
  · obtain ⟨b, hb, h3⟩ := big2
    exact go S b hb b hb (fun _ h => h) h3
      (fun u hu w hw h => (hS u hu w hw h b).imp fun _ h => ⟨h.1, h.2.1, h.2⟩)
      (fun z₁ z₂ z₃ t ht h1 h2 h3 a1 a2 a3 a4 _ e1 e2 e3 => big ⟨b, hb, t, ht, a4.symm,
        three_of ⟨h1.1, h1.2.1, e1.symm⟩ ⟨h2.1, h2.2.1, e2.symm⟩ ⟨h3.1, h3.2.1, e3.symm⟩ a1 a2 a3⟩)
      fun z hz => Or.inr (Or.inr (Or.inl ⟨b, z, hz.2.1, by grind⟩))
  · by_contra hP
    have H : NoCut G S := fun C h1 h2 h3 z' hz' z'' hz'' => by_contra fun h =>
      hP (mk C h1 h2 z' hz' z'' hz'' (fun u hu w hw huw => absurd huw (h3 u hu w hw)) h)
    rcases case_two N hS (fun b hb h => big2 ⟨b, hb, h⟩) H with
      rfl | ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨a, b, c', d, h⟩
    exacts [hP fun R hR _ => Finset.subset_empty.1 hR ▸ h0, hP (h1 a), hP (h2 a b hab),
      hP (h4 S a b c' d h)]

variable {B : Type} [Fintype B] [DecidableEq B] {H : SimpleGraph B} {F : Finset (B × B × B × B)}
  {m : ℕ}

structure Rich (H : SimpleGraph B) (F : Finset (B × B × B × B)) (m : ℕ) : Prop where
  adj : ∀ a b c d, (a, b, c, d) ∈ F → H.Adj a b
  ne : ∀ a b c d, (a, b, c, d) ∈ F → a ≠ c
  rot : ∀ a b c d, (a, b, c, d) ∈ F → (b, c, d, a) ∈ F
  ref : ∀ a b c d, (a, b, c, d) ∈ F → (d, c, b, a) ∈ F
  rich : ∀ a b c d, (a, b, c, d) ∈ F → m ≤ #{x | (a, b, c, x) ∈ F}

structure Emb (G : SimpleGraph V) (F : Finset (B × B × B × B)) (S : Finset V) (g : V → B) :
    Prop where
  vert : ∀ u ∈ S, ∃ b c d, (g u, b, c, d) ∈ F
  edge : ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → ∃ c d, (g u, g w, c, d) ∈ F
  path : ∀ u ∈ S, ∀ z ∈ S, ∀ w ∈ S, G.Adj u z → G.Adj w z → Wide G u w →
    ∃ d, (g u, g z, g w, d) ∈ F
  inj : ∀ u ∈ S, ∀ w ∈ S, g u = g w → u = w

lemma Rich.pick3 (hF : Rich H F m) {a b c d : B} (h : (a, b, c, d) ∈ F) {X : Finset B}
    (hX : #X < m) : ∃ x ∉ X, (a, b, c, x) ∈ F := by
  obtain ⟨x, h1, h2⟩ := Finset.exists_mem_notMem_of_card_lt_card (hX.trans_le (hF.rich a b c d h))
  exact ⟨x, h2, (Finset.mem_filter.1 h1).2⟩

lemma Rich.swap (hF : Rich H F m) {a b c d : B} (h : (a, b, c, d) ∈ F) : (b, a, d, c) ∈ F :=
  hF.rot _ _ _ _ (hF.rot _ _ _ _ (hF.ref _ _ _ _ h))

lemma Rich.pick2 (hF : Rich H F m) {a b c d : B} (h : (a, b, c, d) ∈ F) {X : Finset B}
    (hX : #X < m) : ∃ x ∉ X, ∃ d, (a, b, x, d) ∈ F := by
  obtain ⟨x, h1, h2⟩ := hF.pick3 (hF.rot _ _ _ _ (hF.rot _ _ _ _ (hF.rot _ _ _ _ h))) hX
  exact ⟨x, h1, d, hF.rot _ _ _ _ h2⟩

lemma Rich.pick1 (hF : Rich H F m) {a b c d : B} (h : (a, b, c, d) ∈ F) {X : Finset B}
    (hX : #X < m) : ∃ x ∉ X, ∃ c d, (a, x, c, d) ∈ F := by
  obtain ⟨x, h1, h2⟩ := hF.pick3 h hX
  exact ⟨x, h1, c, b, hF.swap (hF.rot _ _ _ _ (hF.rot _ _ _ _ (hF.rot _ _ _ _ h2)))⟩

lemma Rich.pick0 (hF : Rich H F m) {a b c d : B} (h : (a, b, c, d) ∈ F) {X : Finset B}
    (hX : #X ≤ m) : ∃ x ∉ X, ∃ b c d, (x, b, c, d) ∈ F := by
  by_cases hb : b ∈ X
  · obtain ⟨x, h2, h3⟩ := hF.pick3 h ((Finset.card_erase_lt_of_mem hb).trans_le hX)
    have h4 := hF.rot _ _ _ _ h3
    exact ⟨x, fun hx => h2 (Finset.mem_erase.2 ⟨(hF.ne _ _ _ _ h4).symm, hx⟩), a, b, c,
      hF.rot _ _ _ _ (hF.rot _ _ _ _ h4)⟩
  · exact ⟨b, hb, c, d, a, hF.rot _ _ _ _ h⟩

lemma Emb.square (hF : Rich H F m) (N : Nice G c) {a b c' d : V} (h : Cyc G S a b c' d)
    {α β γ δ : B} (h4 : (α, β, γ, δ) ∈ F) {X : Finset B} (h1 : α ∉ X) (h2 : β ∉ X) (h3 : γ ∉ X)
    (h5 : δ ∉ X) : ∃ g, Emb G F S g ∧ g a = α ∧ g b = β ∧ g c' = γ ∧ ∀ s ∈ S, g s ∉ X := by
  obtain ⟨hS, e1, e2, e3, e4, n1, n2⟩ := h
  have n3 : ¬ G.Adj a c' := fun h => N.col _ _ h (bool_eq (N.col _ _ e1) (N.col _ _ e2).symm)
  have n4 : ¬ G.Adj b d := fun h => N.col _ _ h (bool_eq (N.col _ _ e2) (N.col _ _ e3).symm)
  have n0 : ∀ v, ¬ G.Adj v v := fun v => G.irrefl
  have ns : ∀ u v, G.Adj u v → G.Adj v u := fun u v h => h.symm
  obtain ⟨g, ga, gb, gc, gd⟩ : ∃ g : V → B, g a = α ∧ g b = β ∧ g c' = γ ∧ g d = δ :=
    ⟨fun v => if v = a then α else if v = b then β else if v = c' then γ else δ, by grind⟩
  have hr := hF.rot
  have hs := fun a b c d (h : (a, b, c, d) ∈ F) => hF.swap h
  have hn := hF.ne
  have ha := fun a b c d (h : (a, b, c, d) ∈ F) => (hF.adj a b c d h).ne
  obtain ⟨f1, f2, f3, r0, r1, r2, r3⟩ : (β, γ, δ, α) ∈ F ∧ (γ, δ, α, β) ∈ F ∧ (δ, α, β, γ) ∈ F ∧
      (β, α, δ, γ) ∈ F ∧ (γ, β, α, δ) ∈ F ∧ (δ, γ, β, α) ∈ F ∧ (α, δ, γ, β) ∈ F := by grind
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ : α ≠ β ∧ β ≠ γ ∧ γ ≠ δ ∧ δ ≠ α ∧ α ≠ γ ∧ β ≠ δ := by grind
  clear hF N hr hs hn ha
  refine ⟨g, ⟨by grind, by grind, fun u hu z hz w hw h1 h2 h3 => ?_, by grind⟩, ga, gb, gc,
    by grind⟩
  have := h3.1
  clear h3
  grind

def Ext (G : SimpleGraph V) (F : Finset (B × B × B × B)) (m : ℕ) (S R : Finset V) : Prop :=
  ∀ f : V → B, Emb G F R f → ∀ X : Finset B, (∀ r ∈ R, f r ∉ X) → #X + #S ≤ m + 1 →
    ∃ g, Emb G F S g ∧ (∀ r ∈ R, g r = f r) ∧ ∀ s ∈ S, g s ∉ X

lemma Cyc.vertex {a b c d x : V} (h : Cyc G S a b c d) (hx : x ∈ S) :
    ∃ b' c' d', Cyc G S x b' c' d' ∧ Cyc G S x d' c' b' := by
  have ref : ∀ a b c d, Cyc G S a b c d → Cyc G S a d c b := fun a b c d h =>
    ⟨fun v => (h.1 v).trans (by tauto), h.2.2.2.2.1.symm, h.2.2.2.1.symm, h.2.2.1.symm,
      h.2.1.symm, h.2.2.2.2.2.1, h.2.2.2.2.2.2.symm⟩
  rcases (h.1 x).1 hx with rfl | rfl | rfl | rfl
  exacts [⟨_, _, _, h, ref _ _ _ _ h⟩, ⟨_, _, _, h.rot, ref _ _ _ _ h.rot⟩,
    ⟨_, _, _, h.rot.rot, ref _ _ _ _ h.rot.rot⟩, ⟨_, _, _, h.rot.rot.rot, ref _ _ _ _ h.rot.rot.rot⟩]

lemma Cyc.edge (N : Nice G c) {a b c' d x y : V} (h : Cyc G S a b c' d) (hx : x ∈ S) (hy : y ∈ S)
    (hxy : G.Adj x y) : ∃ c' d', Cyc G S x y c' d' := by
  obtain ⟨p, q, r, h1, h2⟩ := h.vertex hx
  rcases (h1.1 y).1 hy with rfl | rfl | rfl | rfl
  exacts [absurd hxy G.irrefl, ⟨_, _, h1⟩, absurd (bool_eq (N.col _ _ h1.2.1)
    (N.col _ _ h1.2.2.1).symm) (N.col _ _ hxy), ⟨_, _, h2⟩]

lemma ext_single (hF : Rich H F m) (hne : F.Nonempty) (a : V) :
    Rooted G (Ext G F m) {a} := by
  intro R hR hA f hf X hX hcard
  rw [Finset.card_singleton] at hcard
  rcases Finset.subset_singleton_iff.1 hR with rfl | rfl
  · obtain ⟨⟨a', b', c', d'⟩, h0⟩ := hne
    obtain ⟨α, hα, h1⟩ := hF.pick0 h0 (show #X ≤ m by omega)
    exact ⟨fun _ => α, ⟨fun _ _ => h1, fun u hu w hw h => absurd h.ne (by grind),
      fun u hu z _ w hw _ _ h => absurd h.1 (by grind), by grind⟩, by simp, fun _ _ => hα⟩
  · exact ⟨f, hf, fun _ _ => rfl, hX⟩

lemma ext_pair (hF : Rich H F m) (hne : F.Nonempty) {a b : V} (hab : G.Adj a b) :
    Rooted G (Ext G F m) {a, b} := by
  intro R hR hA f hf X hX hcard
  rw [Finset.card_pair hab.ne] at hcard
  have hX' : #X < m := by omega
  have mk : ∀ α ∉ X, ∀ β ∉ X, (∃ c d, (α, β, c, d) ∈ F) → (a ∈ R → f a = α) → (b ∈ R → f b = β) →
      ∃ g, Emb G F {a, b} g ∧ (∀ r ∈ R, g r = f r) ∧ ∀ s ∈ ({a, b} : Finset V), g s ∉ X := by
    rintro α hα β hβ ⟨γ, δ, h⟩ ha hb
    have h' := hF.swap h
    have hαβ := (hF.adj _ _ _ _ h).ne
    have n0 : ∀ v, ¬ G.Adj v v := fun v => G.irrefl
    have ne := hab.ne
    exact ⟨fun v => if v = a then α else β, ⟨by grind, by grind,
      fun u hu z hz w hw h1 h2 h3 => by have := h3.1; clear h3; grind, by grind⟩, by grind, by grind⟩
  by_cases ha : a ∈ R <;> by_cases hb : b ∈ R
  · exact mk _ (hX a ha) _ (hX b hb) (hf.edge a ha b hb hab) (fun _ => rfl) fun _ => rfl
  · obtain ⟨b', c', d', h⟩ := hf.vert a ha
    obtain ⟨β, h1, h2⟩ := hF.pick1 h hX'
    exact mk _ (hX a ha) _ h1 h2 (fun _ => rfl) fun h => absurd h hb
  · obtain ⟨b', c', d', h⟩ := hf.vert b hb
    obtain ⟨α, h1, _, _, h2⟩ := hF.pick1 h hX'
    exact mk _ h1 _ (hX b hb) ⟨_, _, hF.swap h2⟩ (fun h => absurd h ha) fun _ => rfl
  · obtain ⟨⟨a', b', c', d'⟩, h0⟩ := hne
    obtain ⟨α, hα, _, _, _, h1⟩ := hF.pick0 h0 hX'.le
    obtain ⟨β, hβ, h2⟩ := hF.pick1 h1 hX'
    exact mk _ hα _ hβ h2 (fun h => absurd h ha) fun h => absurd h hb

lemma ext_square (hF : Rich H F m) (hne : F.Nonempty) (N : Nice G c) {a b c' d : V}
    (h : Cyc G S a b c' d) : Rooted G (Ext G F m) S := by
  intro R hR hA f hf X hX hcard
  have hc : 2 ≤ #S := Finset.one_lt_card.2 ⟨a, (h.1 a).2 (by simp), b, (h.1 b).2 (by simp), h.2.1.ne⟩
  have hX' : #X < m := by omega
  by_cases hR' : ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ R ⊆ {x, y}
  · obtain ⟨x, hx, y, hy, hxy, hR'⟩ := hR'
    obtain ⟨g, g1, g2, g3⟩ := ext_pair hF hne hxy R hR' hA f hf X hX (by
      rw [Finset.card_pair hxy.ne]; omega)
    obtain ⟨c', d', h'⟩ := h.edge N hx hy hxy
    obtain ⟨γ, δ, h1⟩ := g1.edge x (by simp) y (by simp) hxy
    obtain ⟨γ, hγ, δ, h2⟩ := hF.pick2 h1 hX'
    obtain ⟨δ, hδ, h3⟩ := hF.pick3 h2 hX'
    obtain ⟨g', e1, e2, e3, -, e4⟩ :=
      Emb.square hF N h' h3 (g3 x (by simp)) (g3 y (by simp)) hγ hδ
    exact ⟨g', e1, by grind, e4⟩
  · rcases hA with rfl | ⟨x, rfl⟩ | ⟨x, y, hxy, rfl⟩ | ⟨u, z, w, h1, h2, h3, rfl⟩
    · exact absurd ⟨a, (h.1 a).2 (by simp), b, (h.1 b).2 (by simp), h.2.1, by simp⟩ hR'
    · obtain ⟨p, q, r, h1, -⟩ := h.vertex (hR (Finset.mem_singleton_self x))
      exact absurd ⟨x, hR (by simp), p, (h1.1 p).2 (by simp), h1.2.1, by simp⟩ hR'
    · exact absurd ⟨x, hR (by simp), y, hR (by simp), hxy, subset_refl _⟩ hR'
    · obtain ⟨p, q, h'⟩ := h.edge N (hR (by simp)) (hR (by simp)) h1
      obtain rfl : w = p := by
        rcases (h'.1 w).1 (hR (by simp)) with h | h | h | h
        exacts [absurd h.symm h3.1, absurd h h2.ne, h, absurd (bool_eq (N.col _ _ h'.2.2.1)
          (N.col _ _ h'.2.2.2.1).symm) (N.col _ _ (h ▸ h2).symm)]
      obtain ⟨δ, h4⟩ := hf.path u (by simp) z (by simp) w (by simp) h1 h2 h3
      obtain ⟨δ, hδ, h5⟩ := hF.pick3 h4 hX'
      obtain ⟨g, g1, g2, g3, g4, g5⟩ :=
        Emb.square hF N h' h5 (hX u (by simp)) (hX z (by simp)) (hX w (by simp)) hδ
      exact ⟨g, g1, by simpa using ⟨g2, g3, g4⟩, g5⟩

lemma Emb.mono {S T : Finset V} {g g' : V → B} (h : Emb G F S g) (hT : T ⊆ S)
    (e : ∀ s ∈ T, g' s = g s) : Emb G F T g' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by grind, by grind, fun u hu z hz w hw => ?_, by grind⟩
  rw [e u hu, e z hz, e w hw]
  exact h3 u (hT hu) z (hT hz) w (hT hw)

theorem embedding (N : Nice G c) (hF : Rich H F m) (hne : F.Nonempty) (hS : Good G S) :
    Rooted G (Ext G F m) S := by
  refine cut_induction N (Ext G F m) (fun f _ X _ _ => ⟨f, ⟨by simp, by simp, by simp, by simp⟩,
    by simp, by simp⟩) (ext_single hF hne) (fun a b hab => ext_pair hF hne hab)
    (fun S a b c' d h => ext_square hF hne N h) ?_ S hS
  intro C K L R hC d1 d2 d3 _ hKL hK hL hA hR f hf X hX hc
  have d4 : Disjoint (C ∪ K) L := Finset.disjoint_union_left.2 ⟨d2, d3⟩
  rw [Finset.card_union_of_disjoint d4, Finset.card_union_of_disjoint d1] at hc
  obtain ⟨g₁, a1, a2, a3⟩ := hK R hR hA f hf X hX (by
    rw [Finset.card_union_of_disjoint d1]; omega)
  have a1i := a1.inj
  obtain ⟨g₂, b1, b2, b3⟩ := hL C Finset.subset_union_left hC g₁
    (a1.mono Finset.subset_union_left fun _ _ => rfl) (X ∪ K.image g₁)
    (by grind [Finset.disjoint_left]) (by
      rw [Finset.card_union_of_disjoint d2]
      have := Finset.card_union_le X (K.image g₁)
      have := Finset.card_image_le (s := K) (f := g₁)
      omega)
  have b1i := b1.inj
  obtain ⟨g, e1, e2⟩ : ∃ g : V → B, (∀ s ∈ C ∪ K, g s = g₁ s) ∧ ∀ s ∈ C ∪ L, g s = g₂ s :=
    ⟨fun v => if v ∈ L then g₂ v else g₁ v, by grind [Finset.disjoint_left], by grind⟩
  have c1 := a1.mono (subset_refl _) e1
  have c2 := b1.mono (subset_refl _) e2
  refine ⟨g, ⟨fun u hu => ?_, fun u hu w hw huw => ?_, fun u hu z hz w hw h1 h2 h3 => ?_, by grind⟩,
    by grind, by grind⟩
  · by_cases h : u ∈ C ∪ K
    exacts [c1.vert u h, c2.vert u (by grind)]
  · rcases Adm.side (Or.inr (Or.inr (Or.inl ⟨u, w, huw, rfl⟩))) hKL d3 (C := C) (by grind) with h | h
    exacts [c1.edge u (h (by simp)) w (h (by simp)) huw, c2.edge u (h (by simp)) w (h (by simp)) huw]
  · rcases Adm.side (Or.inr (Or.inr (Or.inr ⟨u, z, w, h1, h2, h3, rfl⟩))) hKL d3 (C := C)
      (by grind) with h | h
    · exact c1.path u (h (by simp)) z (h (by simp)) w (h (by simp)) h1 h2 h3
    · exact c2.path u (h (by simp)) z (h (by simp)) w (h (by simp)) h1 h2 h3

theorem low_degree (N : Nice G c) [DecidableRel G.Adj] (hS : Good G S) :
    Rooted G (fun S R => R ≠ S → ∃ x ∈ S, x ∉ R ∧ #{y ∈ S | G.Adj x y} ≤ 2) S := by
  have pick : ∀ R S : Finset V, R ⊆ S → R ≠ S → ∃ x ∈ S, x ∉ R := by grind
  refine cut_induction N _ (fun h => absurd rfl h) ?_ ?_ ?_ ?_ S hS
  · intro a R hR _ h
    obtain ⟨x, h1, h2⟩ := pick _ _ hR h
    exact ⟨x, h1, h2, (Finset.card_filter_le _ _).trans (by simp)⟩
  · intro a b _ R hR _ h
    obtain ⟨x, h1, h2⟩ := pick _ _ hR h
    exact ⟨x, h1, h2, (Finset.card_filter_le _ _).trans Finset.card_le_two⟩
  · intro S a b c' d hC R hR _ h
    obtain ⟨x, h5, h6⟩ := pick _ _ hR h
    obtain ⟨p, q, r, h1, -⟩ := hC.vertex h5
    refine ⟨x, h5, h6, (Finset.card_le_card (t := {p, r}) fun y hy => ?_).trans Finset.card_le_two⟩
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
    rcases (h1.1 y).1 hy1 with rfl | rfl | rfl | rfl
    exacts [absurd hy2 G.irrefl, by simp, absurd (bool_eq (N.col _ _ h1.2.1)
      (N.col _ _ h1.2.2.1).symm) (N.col _ _ hy2), by simp]
  · rintro C K L R hC - d2 d3 ⟨l, hl⟩ hKL - hP - hR -
    rw [Finset.disjoint_left] at d2 d3
    obtain ⟨x, h1, h2, h3⟩ := hP C Finset.subset_union_left hC (by grind)
    have h4 : x ∈ L := by grind
    refine ⟨x, by grind, by grind, (Finset.card_le_card fun y hy => ?_).trans h3⟩
    have h5 := fun (h : y ∈ K) (h' : G.Adj x y) => hKL y h x h4 (Or.inl h'.symm)
    grind

def Fam (H : SimpleGraph B) (F : Finset (B × B × B × B)) : Prop :=
  ∀ a b c d, (a, b, c, d) ∈ F → H.Adj a b ∧ a ≠ c ∧ (b, c, d, a) ∈ F ∧ (d, c, b, a) ∈ F

theorem exists_rich (H : SimpleGraph B) (m : ℕ) (F₀ : Finset (B × B × B × B)) (h₀ : Fam H F₀)
    (hpos : 4 * m * #(F₀.image fun t => (t.1, t.2.1, t.2.2.1)) < #F₀) :
    ∃ F, Rich H F m ∧ F.Nonempty := by
  classical
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image (univ.filter (Fam H))
    (fun F => (#F : ℤ) - 4 * m * #(F.image fun t => (t.1, t.2.1, t.2.2.1))) ⟨F₀, by simpa using h₀⟩
  have hF : Fam H F := by simpa using hF
  refine ⟨F, ⟨fun a b c d h => (hF a b c d h).1, fun a b c d h => (hF a b c d h).2.1,
    fun a b c d h => (hF a b c d h).2.2.1, fun a b c d h => (hF a b c d h).2.2.2,
    fun a b c d h => ?_⟩, ?_⟩
  · by_contra hk
    push Not at hk
    set K : Finset B := {x | (a, b, c, x) ∈ F} with hK
    let Q : B × B × B → Prop := fun p => p = (a, b, c) ∨ p = (c, b, a)
    let Bad : B × B × B × B → Prop := fun t => Q (t.1, t.2.1, t.2.2.1) ∨
      Q (t.2.1, t.2.2.1, t.2.2.2) ∨ Q (t.2.2.1, t.2.2.2, t.1) ∨ Q (t.2.2.2, t.1, t.2.1)
    have hQ : ∀ x y z, Q (x, y, z) → Q (z, y, x) := by grind
    have h1 : Fam H (F.filter fun t => ¬ Bad t) := by
      intro p q r s hp
      rw [Finset.mem_filter] at hp
      obtain ⟨h2, h3, h4, h5⟩ := hF p q r s hp.1
      refine ⟨h2, h3, Finset.mem_filter.2 ⟨h4, fun h => hp.2 ?_⟩,
        Finset.mem_filter.2 ⟨h5, fun h => hp.2 ?_⟩⟩ <;> rcases h with h | h | h | h
      exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h)), Or.inl h,
        Or.inr (Or.inl (hQ _ _ _ h)), Or.inl (hQ _ _ _ h), Or.inr (Or.inr (Or.inr (hQ _ _ _ h))),
        Or.inr (Or.inr (Or.inl (hQ _ _ _ h)))]
    have h2 := hmax _ (by simpa using h1)
    have h3 : #(F.filter Bad) ≤ #K * 8 := by
      let f : B × Fin 8 → B × B × B × B := fun y => ![(a, b, c, y.1), (b, c, y.1, a), (c, y.1, a, b),
        (y.1, a, b, c), (c, b, a, y.1), (b, a, y.1, c), (a, y.1, c, b), (y.1, c, b, a)] y.2
      have : F.filter Bad ⊆ (K ×ˢ (univ : Finset (Fin 8))).image f := by
        rintro ⟨p, q, r, s⟩ hp
        rw [Finset.mem_filter] at hp
        obtain ⟨g1, g2⟩ := hp
        obtain ⟨-, -, r1, s0⟩ := hF _ _ _ _ g1
        obtain ⟨-, -, r2, s1⟩ := hF _ _ _ _ r1
        obtain ⟨-, -, r3, s2⟩ := hF _ _ _ _ r2
        obtain ⟨-, -, -, s3⟩ := hF _ _ _ _ r3
        have mem : ∀ x i, (a, b, c, x) ∈ F → f (x, i) = (p, q, r, s) →
            (p, q, r, s) ∈ (K ×ˢ (univ : Finset (Fin 8))).image f := fun x i hx e =>
          Finset.mem_image.2 ⟨(x, i), by simpa [hK] using hx, e⟩
        simp only [Bad, Q, Prod.mk.injEq] at g2
        rcases g2 with (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
          (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        exacts [mem s 0 g1 rfl, mem s 4 s3 rfl, mem p 3 r1 rfl, mem p 7 s0 rfl, mem q 2 r2 rfl,
          mem q 6 s1 rfl, mem r 1 r3 rfl, mem r 5 s2 rfl]
      refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
      simp [Finset.card_product]
    have h4 : #((F.filter fun t => ¬ Bad t).image fun t => (t.1, t.2.1, t.2.2.1)) + 2 ≤
        #(F.image fun t => (t.1, t.2.1, t.2.2.1)) := by
      have hne : (a, b, c) ≠ (c, b, a) := fun e => (hF _ _ _ _ h).2.1 (congrArg Prod.fst e)
      rw [← Finset.card_pair hne, ← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card (Finset.union_subset
          (Finset.image_subset_image (Finset.filter_subset _ _)) (Finset.insert_subset
          (Finset.mem_image.2 ⟨_, h, rfl⟩) (Finset.singleton_subset_iff.2 (Finset.mem_image.2
          ⟨_, (hF _ _ _ _ (hF _ _ _ _ h).2.2.2).2.2.1, rfl⟩))))
      · refine Finset.disjoint_left.2 fun x hx hx' => ?_
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
        exact (Finset.mem_filter.1 ht).2 (Or.inl (by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hx'))
    have h5 := Finset.card_filter_add_card_filter_not (s := F) Bad
    have h6 : (m : ℤ) * (#((F.filter fun t => ¬ Bad t).image fun t => (t.1, t.2.1, t.2.2.1)) + 2) ≤
        m * #(F.image fun t => (t.1, t.2.1, t.2.2.1)) := by
      exact_mod_cast Nat.mul_le_mul_left m h4
    zify at h3 h5 hk
    linarith
  · rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have := hmax F₀ (by simpa using h₀)
    zify at hpos
    simp only [Finset.card_empty, Finset.image_empty, Nat.cast_zero, mul_zero, sub_zero] at this
    linarith

lemma real_ineq {n v e P Q D S : ℝ} (hv : 1 ≤ v) (hn : 1 ≤ n) (he : √v * n ^ (3 / 2 : ℝ) < e)
    (c1 : (2 * e) ^ 2 ≤ n * D) (cD : P = D - 2 * e) (c2 : P ^ 2 ≤ (n ^ 2 - n) * S) (cF : Q = S - P) :
    4 * (v - 1) * P < Q := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = √(v * n) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := hw ▸ Real.sqrt_nonneg _
  have hw2 : w ^ 2 = v * n := by rw [hw, Real.sq_sqrt (by positivity)]
  have hw1 : 1 ≤ w := hw ▸ Real.one_le_sqrt.2 (by nlinarith)
  have hpow : √v * n ^ (3 / 2 : ℝ) = n * w := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' (by linarith) (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow, hw, Real.sqrt_mul (by linarith)]
    ring
  rw [hpow] at he
  have h1 : 2 * w ≤ v + n := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    nlinarith [sq_nonneg (v - n)]
  have h2 : n ≤ n * w := le_mul_of_one_le_right (by linarith) hw1
  have h3 : n ^ 2 * (4 * (v * n) - 2 * w) < n * P := by
    have : 0 < (e - n * w) * (4 * (e + n * w) - 2 * n) := mul_pos (by linarith) (by linarith)
    rw [cD, ← hw2]
    nlinarith
  have k2 : (4 * v - 3) * (n ^ 2 - n) < P := by
    refine lt_of_mul_lt_mul_left (lt_of_le_of_lt ?_ h3) (by linarith : 0 ≤ n)
    rw [show n * ((4 * v - 3) * (n ^ 2 - n)) = n ^ 2 * ((4 * v - 3) * (n - 1)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hM : 0 ≤ n ^ 2 - n := by nlinarith
  have k3 : 0 < P := lt_of_le_of_lt (mul_nonneg (by linarith) hM) k2
  have k5 : (n ^ 2 - n) * ((4 * v - 3) * P) < (n ^ 2 - n) * S := by
    refine lt_of_lt_of_le ?_ c2
    calc (n ^ 2 - n) * ((4 * v - 3) * P) = (4 * v - 3) * (n ^ 2 - n) * P := by ring
      _ < P * P := mul_lt_mul_of_pos_right k2 k3
      _ = P ^ 2 := by ring
  have := lt_of_mul_lt_mul_left k5 hM
  linarith

lemma card_fibers {α β γ : Type} (P : Finset α) (T : Finset β) (s : β → Finset γ) (f : α → β)
    (i : α → γ) (j : β → γ → α) (h : ∀ x, x ∈ P ↔ f x ∈ T ∧ i x ∈ s (f x))
    (hj : ∀ x, j (f x) (i x) = x) (h' : ∀ b g, f (j b g) = b ∧ i (j b g) = g) :
    #P = ∑ b ∈ T, #(s b) := by
  rw [← Finset.card_sigma]
  refine Finset.card_nbij' (fun x => ⟨f x, i x⟩) (fun y => j y.1 y.2) (fun x hx => ?_)
    (fun y hy => ?_) (fun x _ => hj x) fun y _ => by simp [h']
  · simpa using (h x).1 hx
  · have := Finset.mem_sigma.1 hy
    exact (h _).2 (by rw [(h' _ _).1, (h' _ _).2]; exact this)

theorem rich_of_edges (H : SimpleGraph B) [DecidableRel H.Adj] {v : ℕ} (hv : 1 ≤ v)
    (he : √(v : ℝ) * (Fintype.card B : ℝ) ^ (3 / 2 : ℝ) < #H.edgeFinset) :
    ∃ F, Rich H F (v - 1) ∧ F.Nonempty := by
  let A : B × B → Finset B := fun p => univ.filter fun b => H.Adj p.1 b ∧ H.Adj p.2 b
  let P : Finset (B × B × B) := univ.filter fun t => H.Adj t.1 t.2.1 ∧ H.Adj t.2.2 t.2.1 ∧ t.1 ≠ t.2.2
  let F₀ : Finset (B × B × B × B) := univ.filter fun t => H.Adj t.1 t.2.1 ∧ H.Adj t.2.1 t.2.2.1 ∧
    H.Adj t.2.2.1 t.2.2.2 ∧ H.Adj t.2.2.2 t.1 ∧ t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2
  have fam : Fam H F₀ := by
    intro a b c d h
    simp only [F₀, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨h.1, h.2.2.2.2.1, ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.1, h.2.2.2.2.2, h.2.2.2.2.1.symm⟩,
      h.2.2.1.symm, h.2.1.symm, h.1.symm, h.2.2.2.1.symm, h.2.2.2.2.2.symm, h.2.2.2.2.1.symm⟩
  have paths : #(F₀.image fun t => (t.1, t.2.1, t.2.2.1)) ≤ #P := by
    refine Finset.card_le_card (Finset.image_subset_iff.2 fun t ht => ?_)
    simp only [F₀, P, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨ht.1, ht.2.1.symm, ht.2.2.2.2.1⟩
  have sq : ∀ s : Finset B, (#s.offDiag : ℝ) = (#s : ℝ) ^ 2 - #s := fun s => by
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  have cP : (#P : ℝ) = ∑ p ∈ (univ : Finset B).offDiag, (#(A p) : ℝ) := by
    exact_mod_cast card_fibers P univ.offDiag A (fun t => (t.1, t.2.2)) (fun t => t.2.1)
      (fun p b => (p.1, b, p.2)) (fun t => by simp [P, A]; tauto) (fun _ => rfl) fun _ _ => ⟨rfl, rfl⟩
  have cF : (#F₀ : ℝ) = ∑ p ∈ (univ : Finset B).offDiag, ((#(A p) : ℝ) ^ 2 - #(A p)) := by
    simp_rw [← sq]
    exact_mod_cast card_fibers F₀ univ.offDiag (fun p => (A p).offDiag) (fun t => (t.1, t.2.2.1))
      (fun t => (t.2.1, t.2.2.2)) (fun p b => (p.1, b.1, p.2, b.2)) (fun t => by
        have := H.adj_comm t.2.1 t.2.2.1
        have := H.adj_comm t.1 t.2.2.2
        simp [F₀, A]; tauto) (fun _ => rfl) fun _ _ => ⟨rfl, rfl⟩
  have cD : (#P : ℝ) = ∑ b, ((H.degree b : ℝ) ^ 2 - H.degree b) := by
    simp_rw [← H.card_neighborFinset_eq_degree, ← sq]
    exact_mod_cast card_fibers P univ (fun b => (H.neighborFinset b).offDiag) (fun t => t.2.1)
      (fun t => (t.1, t.2.2)) (fun b p => (p.1, b, p.2)) (fun t => by
        have := H.adj_comm t.1 t.2.1
        have := H.adj_comm t.2.2 t.2.1
        simp [P]; tauto) (fun _ => rfl) fun _ _ => ⟨rfl, rfl⟩
  have deg : ∑ b, (H.degree b : ℝ) = 2 * #H.edgeFinset := by
    exact_mod_cast H.sum_degrees_eq_twice_card_edges
  have c1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset B)) (f := fun b => (H.degree b : ℝ))
  have c2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset B).offDiag) (f := fun p => (#(A p) : ℝ))
  rw [sq, ← cP] at c2
  rw [deg] at c1
  rw [Finset.sum_sub_distrib, ← cP] at cF
  rw [Finset.sum_sub_distrib, deg] at cD
  rw [Finset.card_univ] at c1 c2
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _), Nat.cast_zero] at he
    exact absurd he (not_lt.2 (by positivity))
  have k4 := real_ineq (by exact_mod_cast hv) (Nat.one_le_cast.2 Fintype.card_pos) he c1 cD c2 cF
  refine exists_rich H (v - 1) F₀ fam ?_
  have : (4 * (v - 1 : ℕ) * #P : ℕ) < #F₀ := by
    have h : ((4 * (v - 1 : ℕ) * #P : ℕ) : ℝ) < #F₀ := by
      push_cast [Nat.cast_sub hv]; exact k4
    exact_mod_cast h
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ paths) this

omit [DecidableEq V] in
lemma exists_nice (hG : IsChordalBipartite G)
    (hK : (completeBipartiteGraph (Fin 3) (Fin 3)).Free G) : ∃ c, Nice G c := by
  obtain ⟨C⟩ := hG.1
  refine ⟨fun v => decide (C v = 0), ⟨fun u v h => ?_, hG.2, ?_⟩⟩
  · have := C.valid h
    revert this
    generalize C u = x, C v = y
    revert x y
    decide
  · intro a₁ a₂ a₃ b₁ b₂ b₃ h1 h2 h3 h4 h5 h6 e1 e2 e3 e4 e5 e6 e7 e8 e9
    have e : ∀ i j, G.Adj (![a₁, a₂, a₃] i) (![b₁, b₂, b₃] j) := by
      intro i j
      fin_cases i <;> fin_cases j
      exacts [e1.symm, e4.symm, e7.symm, e2.symm, e5.symm, e8.symm, e3.symm, e6.symm, e9.symm]
    have ia : Function.Injective ![a₁, a₂, a₃] := by
      intro i j h; fin_cases i <;> fin_cases j <;> simp_all
    have ib : Function.Injective ![b₁, b₂, b₃] := by
      intro i j h; fin_cases i <;> fin_cases j <;> simp_all
    refine hK ⟨⟨⟨Sum.elim ![a₁, a₂, a₃] ![b₁, b₂, b₃], ?_⟩, ?_⟩⟩
    · rintro (i | i) (j | j) h
      exacts [by simp at h, e i j, (e j i).symm, by simp at h]
    · rintro (i | i) (j | j) h
      exacts [congrArg _ (ia h), absurd h (e i j).ne, absurd h (e j i).ne', congrArg _ (ib h)]

omit [DecidableEq V] in
lemma good_univ [Fintype V] : Good G univ := fun _ _ _ _ h a =>
  (h.2 a a).imp fun z hz => ⟨Finset.mem_univ z, hz.1, hz.2.2⟩

theorem extremal_bound [Fintype V] (N : Nice G c) (n : ℕ) :
    (extremalNumber n G : ℝ) ≤ √(Fintype.card V) * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have key := (extremalNumber_le_iff_of_nonneg (V := Fin n) G
    (m := √(Fintype.card V : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) (by positivity)).2
  rw [Fintype.card_fin] at key
  refine key fun H _ hfree => not_lt.1 fun hlt => hfree ?_
  rcases isEmpty_or_nonempty V with hV | hV
  · exact IsContained.of_isEmpty
  obtain ⟨F, hF, hne⟩ := rich_of_edges H (v := Fintype.card V) Fintype.card_pos
    (by rwa [Fintype.card_fin])
  obtain ⟨⟨a, -⟩, -⟩ := id hne
  obtain ⟨g, g1, -, -⟩ := embedding N hF hne good_univ ∅ (by simp) (Or.inl rfl) (fun _ => a)
    ⟨by simp, by simp, by simp, by simp⟩ ∅ (by simp) (by
      have := Fintype.card_pos (α := V)
      rw [Finset.card_empty, Finset.card_univ]; omega)
  refine ⟨⟨⟨g, fun {u w} h => ?_⟩, fun u w h => g1.inj u (by simp) w (by simp) h⟩⟩
  obtain ⟨c, d, h'⟩ := g1.edge u (by simp) w (by simp) h
  exact hF.adj _ _ _ _ h'

theorem two_degenerate (N : Nice G c) : IsTwoDegenerate G := by
  classical
  intro S hS
  have N' : Nice (G.induce (S : Set V)) (fun v => c v) :=
    ⟨fun u v h => N.col _ _ h, fun k hk h => N.hole k hk (h.trans ⟨Embedding.induce _⟩),
      fun a₁ a₂ a₃ b₁ b₂ b₃ h1 h2 h3 h4 h5 h6 => N.noK _ _ _ _ _ _ (Subtype.coe_ne_coe.2 h1)
        (Subtype.coe_ne_coe.2 h2) (Subtype.coe_ne_coe.2 h3) (Subtype.coe_ne_coe.2 h4)
        (Subtype.coe_ne_coe.2 h5) (Subtype.coe_ne_coe.2 h6)⟩
  obtain ⟨s, hs⟩ := hS
  obtain ⟨x, -, -, h⟩ := low_degree N' good_univ ∅ (by simp) (Or.inl rfl)
    (Finset.ne_empty_of_mem (Finset.mem_univ (⟨s, hs⟩ : (S : Set V)))).symm
  refine ⟨x, x.2, le_trans ?_ h⟩
  refine Finset.card_le_card_of_surjOn (fun y => (y : V)) fun y hy => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
  exact ⟨⟨y, h1⟩, by simpa using h2, rfl⟩

omit [DecidableEq V] in
theorem free_of_two_degenerate (h : IsTwoDegenerate G) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free G := by
  classical
  rintro ⟨f⟩
  obtain ⟨x, hx, h⟩ := h (univ.image f) (by simp)
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
  have h3 : ∀ e : Fin 3 → Fin 3 ⊕ Fin 3, Function.Injective e →
      (∀ j, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj y (e j)) → False := by
    intro e he hy
    have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin 3))) (t := {z ∈ univ.image f |
      G.Adj (f y) z}) (fun j => f (e j)) (fun j _ => Finset.mem_filter.2
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), f.toHom.map_adj (hy j)⟩)
      (fun i _ j _ hij => he (f.injective hij))
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  rcases y with i | i
  exacts [h3 Sum.inr Sum.inr_injective (by simp), h3 Sum.inl Sum.inl_injective (by simp)]

theorem chordal_bipartite {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hG : IsChordalBipartite G) :
    (IsTwoDegenerate G ↔ (completeBipartiteGraph (Fin 3) (Fin 3)).Free G) ∧
    ((completeBipartiteGraph (Fin 3) (Fin 3)).Free G →
      ∀ n : ℕ, (extremalNumber n G : ℝ) ≤ √(Fintype.card V) * (n : ℝ) ^ (3 / 2 : ℝ)) ∧
    ((brown : ¬ (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ))
        =O[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) →
      (((fun n : ℕ => (extremalNumber n G : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) ↔
        IsTwoDegenerate G)) := by
  classical
  have deg : IsTwoDegenerate G ↔ (completeBipartiteGraph (Fin 3) (Fin 3)).Free G :=
    ⟨free_of_two_degenerate, fun h => (exists_nice hG h).elim fun _ N => two_degenerate N⟩
  refine ⟨deg, fun h n => (exists_nice hG h).elim fun _ N => extremal_bound N n,
    fun brown => ⟨fun h => deg.2 fun hK => brown ?_, fun h => ?_⟩⟩
  · refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)) h
    simpa using hK.extremalNumber_le
  · obtain ⟨c, N⟩ := exists_nice hG (deg.1 h)
    refine IsBigO.of_bound (√(Fintype.card V)) (Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact extremal_bound N n

end Erdos113.ChordalBipartite
