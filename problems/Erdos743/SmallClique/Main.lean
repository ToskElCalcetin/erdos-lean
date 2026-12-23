import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

namespace Erdos743.ErdosSos

open Finset

universe u v

inductive Shape : Type
  | leaf : Shape
  | graft : Shape → Shape → Shape

def Shape.size : Shape → ℕ
  | .leaf => 1
  | .graft a b => a.size + b.size

def Embeds {V : Type u} (G : SimpleGraph V) : Shape → V → Set V → Prop
  | .leaf, v, S => v ∈ S
  | .graft a b, v, S => ∃ (c : V) (A B : Set V),
      G.Adj v c ∧ Embeds G a c A ∧ Embeds G b v B ∧ Disjoint A B ∧ A ⊆ S ∧ B ⊆ S

theorem embeds_mono {V : Type u} {G : SimpleGraph V} {a : Shape} {v : V} {S S' : Set V}
    (h : Embeds G a v S) (hS : S ⊆ S') : Embeds G a v S' := by
  cases a with
  | leaf => exact hS h
  | graft a b =>
    obtain ⟨c, A, B, h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨c, A, B, h1, h2, h3, h4, h5.trans hS, h6.trans hS⟩

theorem embeds_root {V : Type u} {G : SimpleGraph V} {a : Shape} {v : V} {S : Set V}
    (h : Embeds G a v S) : v ∈ S := by
  induction a generalizing v S with
  | leaf => exact h
  | graft a b _ ihb =>
    obtain ⟨c, A, B, h1, h2, h3, h4, h5, h6⟩ := h
    exact h6 (ihb h3)

def Front {V : Type u} {n : ℕ} (s : Fin (n + 1) ≃ V) (i : Fin (n + 1)) : Set V :=
  {x | ∃ k ≤ i, s k = x}

open Classical in
noncomputable def hits {V : Type u} [Fintype V] (G : SimpleGraph V) (n : ℕ) (a : Shape) :
    Finset ((Fin (n + 1) ≃ V) × Fin (n + 1)) :=
  univ.filter fun p => G.Adj (p.1 0) (p.1 p.2) ∧ Embeds G a (p.1 0) (Front p.1 p.2)

theorem mem_hits {V : Type u} [Fintype V] {G : SimpleGraph V} {n : ℕ} {a : Shape}
    {p : (Fin (n + 1) ≃ V) × Fin (n + 1)} :
    p ∈ hits G n a ↔ G.Adj (p.1 0) (p.1 p.2) ∧ Embeds G a (p.1 0) (Front p.1 p.2) := by
  simp [hits]

theorem mem_hits_leaf {V : Type u} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    {p : (Fin (n + 1) ≃ V) × Fin (n + 1)} :
    p ∈ hits G n .leaf ↔ G.Adj (p.1 0) (p.1 p.2) :=
  mem_hits.trans ⟨fun h => h.1, fun h => ⟨h, 0, Fin.zero_le _, rfl⟩⟩

theorem hits_subset {V : Type u} [Fintype V] (G : SimpleGraph V) (n : ℕ) (a : Shape) :
    hits G n a ⊆ hits G n .leaf :=
  fun _ hp => mem_hits_leaf.2 (mem_hits.1 hp).1

theorem card_le_later {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ} (S : Finset (α × Fin (n + 1))) :
    S.card ≤ (S.filter fun p => ∃ j < p.2, (p.1, j) ∈ S).card + Fintype.card α := by
  rw [← Finset.card_filter_add_card_filter_not (s := S) fun p => ∃ j < p.2, (p.1, j) ∈ S]
  refine Nat.add_le_add_left ?_ _
  refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
  rintro ⟨s, i⟩ hp ⟨s', i'⟩ hq (h : s = s')
  subst h
  simp only [coe_filter, Set.mem_ofPred_eq, not_exists, not_and] at hp hq
  rcases lt_trichotomy i i' with h | h | h
  · exact absurd hp.1 (hq.2 i h)
  · rw [h]
  · exact absurd hq.1 (hp.2 i' h)

def turn {n : ℕ} (i : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  Function.Involutive.toPerm
    (fun k => ⟨if (k : ℕ) ≤ i then i - k else k, by split_ifs <;> omega⟩) (by
      intro k
      ext
      simp only
      split_ifs <;> omega)

theorem turn_val {n : ℕ} (i k : Fin (n + 1)) :
    (turn i k : ℕ) = if (k : ℕ) ≤ i then (i : ℕ) - k else k := rfl

theorem card_orders {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ}
    (hV : Fintype.card V = n + 1) : Fintype.card (Fin (n + 1) ≃ V) = (n + 1).factorial := by
  have e : Fin (n + 1) ≃ V := Fintype.equivOfCardEq (by simp [hV])
  rw [Fintype.card_equiv e, Fintype.card_fin]

theorem hits_le_extend {V : Type u} [Fintype V] (G : SimpleGraph V) {n : ℕ}
    (hV : Fintype.card V = n + 1) (a : Shape) :
    (hits G n a).card ≤ (hits G n (.graft a .leaf)).card + (n + 1).factorial := by
  classical
  refine (card_le_later (hits G n a)).trans ?_
  rw [card_orders hV]
  refine Nat.add_le_add_right ?_ _
  refine Finset.card_le_card_of_injOn (fun p => ((turn p.2).trans p.1, p.2)) ?_ ?_
  · rintro ⟨s, i⟩ hp
    obtain ⟨hp, j, hj, hjS⟩ := (mem_filter.1 (mem_coe.1 hp))
    rw [mem_hits] at hp hjS
    simp only at hp hjS hj
    have h0 : turn i 0 = i := by ext; simp [turn_val]
    have hi : turn i i = 0 := by ext; simp [turn_val]
    refine mem_coe.2 (mem_hits.2 ?_)
    simp only [Equiv.trans_apply, h0, hi]
    refine ⟨hp.1.symm, s 0, Front s j, {s i}, hp.1.symm, hjS.2, rfl, ?_, ?_, ?_⟩
    · rw [Set.disjoint_singleton_right]
      rintro ⟨k, hk, hks⟩
      rw [s.injective hks] at hk
      exact absurd hj (not_lt.2 hk)
    · rintro x ⟨k, hk, rfl⟩
      refine ⟨turn i k, ?_, ?_⟩
      · rw [Fin.le_def, turn_val]
        rw [Fin.le_def] at hk
        rw [Fin.lt_def] at hj
        split_ifs <;> omega
      · simp only [Equiv.trans_apply]
        congr 1
        ext
        rw [turn_val, turn_val]
        rw [Fin.le_def] at hk
        rw [Fin.lt_def] at hj
        split_ifs <;> omega
    · rintro x rfl
      exact ⟨0, Fin.zero_le _, by simp [h0]⟩
  · rintro ⟨s, i⟩ - ⟨s', i'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    refine Prod.ext ?_ rfl
    ext k
    have := congrArg (fun e => e ((turn i).symm k)) h1
    simpa using this

def cycFun {n : ℕ} (i j k : Fin (n + 1)) : Fin (n + 1) :=
  ⟨if (k : ℕ) = 0 then 0 else if (k : ℕ) ≤ i - j then k + j else
    if (k : ℕ) ≤ i then k - (i - j) else k, by split_ifs <;> omega⟩

theorem cycFun_val {n : ℕ} (i j k : Fin (n + 1)) :
    (cycFun i j k : ℕ) = if (k : ℕ) = 0 then 0 else if (k : ℕ) ≤ i - j then (k : ℕ) + j else
      if (k : ℕ) ≤ i then (k : ℕ) - (i - j) else k := rfl

theorem cycFun_injective {n : ℕ} (i j : Fin (n + 1)) : Function.Injective (cycFun i j) := by
  intro k l h
  have h := congrArg Fin.val h
  rw [cycFun_val, cycFun_val] at h
  ext
  split_ifs at h <;> omega

noncomputable def cyc {n : ℕ} (i j : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (cycFun i j) (Finite.injective_iff_bijective.1 (cycFun_injective i j))

theorem cyc_val {n : ℕ} (i j k : Fin (n + 1)) :
    (cyc i j k : ℕ) = if (k : ℕ) = 0 then 0 else if (k : ℕ) ≤ i - j then (k : ℕ) + j else
      if (k : ℕ) ≤ i then (k : ℕ) - (i - j) else k := rfl

def back {n : ℕ} (i j : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(i : ℕ) - j, by omega⟩

theorem back_val {n : ℕ} (i j : Fin (n + 1)) : (back i j : ℕ) = (i : ℕ) - j := rfl

theorem front_congr {V : Type u} {n : ℕ} {s s' : Fin (n + 1) ≃ V} {j : Fin (n + 1)}
    (h : ∀ k ≤ j, s k = s' k) : Front s j = Front s' j := by
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, (h k hk).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, h k hk⟩

theorem mem_hits_congr {V : Type u} [Fintype V] {G : SimpleGraph V} {n : ℕ} {a : Shape}
    {s s' : Fin (n + 1) ≃ V} {j : Fin (n + 1)} (h : ∀ k ≤ j, s k = s' k) :
    (s, j) ∈ hits G n a ↔ (s', j) ∈ hits G n a := by
  rw [mem_hits, mem_hits]
  simp only
  rw [front_congr h, h 0 (Fin.zero_le _), h j le_rfl]

theorem hits_glue {V : Type u} [Fintype V] (G : SimpleGraph V) {n : ℕ}
    (hV : Fintype.card V = n + 1) (a b : Shape) :
    (hits G n (.graft a .leaf)).card + (hits G n b).card ≤
      (hits G n .leaf).card + (hits G n (.graft a b)).card + (n + 1).factorial := by
  classical
  set S := hits G n (.graft a .leaf) \ hits G n (.graft a b) with hS
  set L := S.filter fun p => ∃ j < p.2, (p.1, j) ∈ S with hL
  have hmin : ∀ p ∈ L, ∃ j < p.2, (p.1, j) ∈ S ∧ ∀ k < j, (p.1, k) ∉ S := by
    intro p hp
    obtain ⟨j, hj, hjS⟩ := (mem_filter.1 hp).2
    obtain ⟨m, hm, hmin⟩ := (univ.filter fun k => (p.1, k) ∈ S).exists_minimal ⟨j, by simpa⟩
    have hm := (mem_filter.1 hm).2
    have hmin' : ∀ k < m, (p.1, k) ∉ S := fun k hk hkS =>
      absurd (hmin (mem_filter.2 ⟨mem_univ _, hkS⟩) hk.le) (not_le.2 hk)
    refine ⟨m, lt_of_le_of_lt (not_lt.1 fun h => hmin' j h hjS) hj, hm, hmin'⟩
  choose! J hJlt hJS hJmin using hmin
  have key : L.card ≤ (hits G n .leaf \ hits G n b).card := by
    refine Finset.card_le_card_of_injOn
      (fun p => ((cyc p.2 (J p)).trans p.1, back p.2 (J p))) ?_ ?_
    · rintro ⟨s, i⟩ hp
      have hp := mem_coe.1 hp
      have hlt := hJlt _ hp
      have hjS := hJS _ hp
      have hpS := (mem_filter.1 hp).1
      dsimp only
      generalize J (s, i) = j at hlt hjS ⊢
      simp only at hlt hjS ⊢
      rw [Fin.lt_def] at hlt
      have h0 : cyc i j 0 = 0 := by ext; simp [cyc_val]
      have hi : cyc i j (back i j) = i := by
        ext
        rw [cyc_val, back_val]
        split_ifs <;> omega
      rw [hS, mem_sdiff, mem_hits, mem_hits] at hpS hjS
      simp only at hpS hjS
      obtain ⟨hadj, c, A, B, h1, h2, h3, h4, h5, h6⟩ := hjS.1
      refine mem_coe.2 (mem_sdiff.2 ⟨mem_hits_leaf.2 ?_, fun hb => ?_⟩)
      · simp only [Equiv.trans_apply, h0, hi]
        exact hpS.1.1
      · have hb := (mem_hits.1 hb).2
        simp only [Equiv.trans_apply, h0] at hb
        refine hpS.2 ⟨hpS.1.1, c, A, _, h1, h2, hb, ?_, ?_, ?_⟩
        · rw [Set.disjoint_left]
          intro x hxA hx
          obtain ⟨m, hm, rfl⟩ := h5 hxA
          obtain ⟨k, hk, hkm⟩ := hx
          have hkm := congrArg Fin.val (s.injective hkm)
          rw [Fin.le_def] at hm hk
          rw [back_val] at hk
          rw [cyc_val] at hkm
          have hm0 : m = 0 := by
            ext
            simp only [Fin.val_zero]
            split_ifs at hkm <;> omega
          subst hm0
          exact Set.disjoint_left.1 h4 hxA h3
        · refine h5.trans ?_
          rintro x ⟨m, hm, rfl⟩
          exact ⟨m, hm.trans (Fin.le_def.2 hlt.le), rfl⟩
        · rintro x ⟨k, hk, rfl⟩
          refine ⟨cyc i j k, ?_, rfl⟩
          rw [Fin.le_def] at hk ⊢
          rw [back_val] at hk
          rw [cyc_val]
          split_ifs <;> omega
    · have main : ∀ p ∈ L, ∀ q ∈ L, J p ≤ J q →
          (cyc p.2 (J p)).trans p.1 = (cyc q.2 (J q)).trans q.1 →
          back p.2 (J p) = back q.2 (J q) → p = q := by
        rintro ⟨s, i⟩ hp ⟨s', i'⟩ hq hle h1 h2
        have hp1 := hJlt _ hp
        have hq1 := hJlt _ hq
        have hp2 := hJS _ hp
        have hq3 := hJmin _ hq
        generalize J (s, i) = j at *
        generalize J (s', i') = j' at *
        simp only at h1 h2 hp1 hq1 hp2 hq3
        have h2 := congrArg Fin.val h2
        rw [back_val, back_val] at h2
        rw [Fin.lt_def] at hp1 hq1
        rw [Fin.le_def] at hle
        have hag : ∀ k ≤ j, s k = s' k := by
          intro k hk
          rw [Fin.le_def] at hk
          by_cases hk0 : (k : ℕ) = 0
          · have e := congrArg (fun e => e 0) h1
            have h0 : cyc i j 0 = 0 := by ext; simp [cyc_val]
            have h0' : cyc i' j' 0 = 0 := by ext; simp [cyc_val]
            simp only [Equiv.trans_apply, h0, h0'] at e
            have : k = 0 := by ext; simpa using hk0
            rw [this, e]
          · have e := congrArg (fun e => e ⟨(i : ℕ) - j + k, by omega⟩) h1
            have h0 : cyc i j ⟨(i : ℕ) - j + k, by omega⟩ = k := by
              ext
              rw [cyc_val]
              simp only
              split_ifs <;> omega
            have h0' : cyc i' j' ⟨(i : ℕ) - j + k, by omega⟩ = k := by
              ext
              rw [cyc_val]
              simp only
              split_ifs <;> omega
            simpa only [Equiv.trans_apply, h0, h0'] using e
        have hjj : j = j' := by
          refine le_antisymm (Fin.le_def.2 hle) (not_lt.1 fun h => hq3 j h ?_)
          rw [hS, mem_sdiff] at hp2 ⊢
          rwa [← mem_hits_congr hag, ← mem_hits_congr hag]
        subst hjj
        have hii : i = i' := by ext; omega
        subst hii
        refine Prod.ext ?_ rfl
        ext k
        have := congrArg (fun e => e ((cyc i j).symm k)) h1
        simpa using this
      intro p hp q hq h
      simp only [Prod.mk.injEq] at h
      rcases le_total (J p) (J q) with hle | hle
      · exact main p hp q hq hle h.1 h.2
      · exact (main q hq p hp hle h.1.symm h.2.symm).symm
  have h1 : S.card ≤ L.card + (n + 1).factorial := by
    rw [← card_orders hV]
    convert card_le_later S
  have h2 := Finset.card_sdiff_add_card_eq_card (hits_subset G n b)
  have h3 := Finset.le_card_sdiff (hits G n (.graft a b)) (hits G n (.graft a .leaf))
  rw [← hS] at h3
  omega

theorem hits_bound {V : Type u} [Fintype V] (G : SimpleGraph V) {n : ℕ}
    (hV : Fintype.card V = n + 1) (a : Shape) :
    a = .leaf ∨ (hits G n .leaf).card + 2 * (n + 1).factorial ≤
      (hits G n a).card + a.size * (n + 1).factorial := by
  induction a with
  | leaf => exact Or.inl rfl
  | graft a b iha ihb =>
    right
    have step : (hits G n .leaf).card + 2 * (n + 1).factorial ≤
        (hits G n (.graft a .leaf)).card + (a.size + 1) * (n + 1).factorial := by
      rcases iha with rfl | iha
      · refine Nat.add_le_add_right (Finset.card_le_card fun p hp => ?_) _
        have hp := mem_hits_leaf.1 hp
        refine mem_hits.2 ⟨hp, p.1 p.2, {p.1 p.2}, {p.1 0}, hp, rfl, rfl, ?_, ?_, ?_⟩
        · rw [Set.disjoint_singleton]
          exact hp.ne'
        · rintro x rfl
          exact ⟨p.2, le_rfl, rfl⟩
        · rintro x rfl
          exact ⟨0, Fin.zero_le _, rfl⟩
      · have := hits_le_extend G hV a
        rw [add_mul, one_mul]
        omega
    rcases ihb with rfl | ihb
    · exact step
    · have := hits_glue G hV a b
      have hs : (Shape.graft a b).size = a.size + b.size := rfl
      rw [hs, add_mul]
      rw [add_mul, one_mul] at step
      omega

theorem sum_first {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ} (f : V → ℕ) :
    (n + 1) * ∑ s : Fin (n + 1) ≃ V, f (s 0) =
      Fintype.card (Fin (n + 1) ≃ V) * ∑ x, f x := by
  have h : ∀ k : Fin (n + 1),
      ∑ s : Fin (n + 1) ≃ V, f (s 0) = ∑ s : Fin (n + 1) ≃ V, f (s k) := by
    intro k
    refine Fintype.sum_equiv (Equiv.equivCongr (Equiv.swap 0 k) (Equiv.refl V)) _ _ fun s => ?_
    simp [Equiv.equivCongr]
  calc (n + 1) * ∑ s : Fin (n + 1) ≃ V, f (s 0)
      = ∑ k : Fin (n + 1), ∑ s : Fin (n + 1) ≃ V, f (s k) := by
        rw [← Finset.sum_congr rfl fun k _ => h k]
        simp
    _ = ∑ s : Fin (n + 1) ≃ V, ∑ k : Fin (n + 1), f (s k) := Finset.sum_comm
    _ = ∑ s : Fin (n + 1) ≃ V, ∑ x, f x :=
        Finset.sum_congr rfl fun s _ => Equiv.sum_comp s f
    _ = _ := by simp

theorem card_hits_leaf {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] {n : ℕ}
    (hV : Fintype.card V = n + 1) :
    (n + 1) * (hits G n .leaf).card = (n + 1).factorial * (2 * G.edgeFinset.card) := by
  classical
  have h1 : (hits G n .leaf).card = ∑ s : Fin (n + 1) ≃ V, G.degree (s 0) := by
    have : hits G n .leaf =
        (univ ×ˢ univ).filter fun p : (Fin (n + 1) ≃ V) × Fin (n + 1) =>
          G.Adj (p.1 0) (p.1 p.2) := by
      ext p
      simp [mem_hits_leaf]
    rw [this, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only
    rw [Equiv.sum_comp s fun x => if G.Adj (s 0) x then 1 else 0, ← Finset.card_filter,
      ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  rw [h1, sum_first fun x => G.degree x, card_orders hV, G.sum_degrees_eq_twice_card_edges]
  congr 3
  ext e
  simp

theorem exists_embeds {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (a : Shape)
    (h : a.size * Fintype.card V < 2 * G.edgeFinset.card + 2 * Fintype.card V) :
    ∃ v S, Embeds G a v S := by
  obtain ⟨n, hV⟩ : ∃ n, Fintype.card V = n + 1 := by
    refine Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero fun h0 => ?_)
    have := Fintype.card_eq_zero_iff.1 h0
    have : G.edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e
      induction e with
      | h x y => exact isEmptyElim x
    omega
  have e : Fin (n + 1) ≃ V := Fintype.equivOfCardEq (by simp [hV])
  rcases hits_bound G hV a with rfl | hb
  · exact ⟨e 0, Set.univ, Set.mem_univ _⟩
  · rcases (hits G n a).eq_empty_or_nonempty with h0 | ⟨p, hp⟩
    · exfalso
      rw [h0, Finset.card_empty, zero_add] at hb
      have h1 := card_hits_leaf G hV
      rw [hV] at h
      have h2 := Nat.mul_le_mul_left (n + 1) hb
      have h3 := Nat.mul_lt_mul_of_pos_left h (n + 1).factorial_pos
      nlinarith
    · exact ⟨_, _, (mem_hits.1 hp).2⟩

theorem tree_split {W : Type v} {T : SimpleGraph W} (hT : T.IsTree) {r c : W} (hrc : T.Adj r c) :
    ∃ A B : Set W, r ∈ B ∧ c ∈ A ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
      (T.induce A).IsTree ∧ (T.induce B).IsTree ∧
      ∀ x ∈ A, ∀ y ∈ B, T.Adj x y → x = c ∧ y = r := by
  set T' := T.deleteEdges {s(r, c)} with hT'
  have hbr : ¬ T'.Reachable r c :=
    SimpleGraph.isBridge_iff.1 (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hT.isAcyclic hrc)
  have htree : ∀ z : W, (T.induce {w | T'.Reachable w z}).IsTree := by
    intro z
    have hs : {w | T'.Reachable w z} = (T'.connectedComponentMk z).supp := by
      ext w
      simp
    refine ⟨?_, hT.isAcyclic.induce _⟩
    rw [hs]
    refine (T'.connectedComponentMk z).connected_toSimpleGraph.mono ?_
    intro x y hxy
    exact SimpleGraph.deleteEdges_le (G := T) {s(r, c)} (show T'.Adj x y from hxy)
  have hstep : ∀ x y, T.Adj x y → s(x, y) ≠ s(r, c) → T'.Adj x y := by
    intro x y hxy hne
    rw [hT', SimpleGraph.deleteEdges_adj]
    exact ⟨hxy, hne⟩
  refine ⟨{w | T'.Reachable w c}, {w | T'.Reachable w r}, .rfl, .rfl, ?_, ?_, htree c, htree r, ?_⟩
  · rw [Set.disjoint_left]
    intro w h1 h2
    exact hbr (h2.symm.trans h1)
  · rw [Set.eq_univ_iff_forall]
    intro w
    obtain ⟨p⟩ := hT.connected w r
    induction p with
    | nil => exact Or.inr .rfl
    | cons h p ih =>
      rename_i x y z
      by_cases he : s(x, y) = s(z, c)
      · rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr (h1 ▸ .rfl)
        · exact Or.inl (h1 ▸ .rfl)
      · have hs := (hstep _ _ h he).reachable
        exact (ih hrc hT' hbr htree hstep).imp hs.trans hs.trans
  · intro x hx y hy hxy
    by_cases he : s(x, y) = s(r, c)
    · rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨h1, h2⟩
      · subst h1
        exact absurd hx hbr
      · exact ⟨h1, h2⟩
    · have hx : T'.Reachable x c := hx
      have hy : T'.Reachable y r := hy
      exact absurd (hy.symm.trans ((hstep _ _ hxy he).reachable.symm.trans hx)) hbr

theorem exists_shape (t : ℕ) : ∀ (W : Type v) [Finite W] (T : SimpleGraph W), T.IsTree →
    ∀ r : W, Nat.card W = t → ∃ a : Shape, a.size = t ∧
      ∀ (V : Type u) (G : SimpleGraph V) (x : V) (S : Set V), Embeds G a x S →
        ∃ f : W → V, Function.Injective f ∧ f r = x ∧ (∀ w, f w ∈ S) ∧
          ∀ y z, T.Adj y z → G.Adj (f y) (f z) := by
  classical
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro W _ T hT r ht
    by_cases hc : ∃ c, T.Adj r c
    · obtain ⟨c, hrc⟩ := hc
      obtain ⟨A, B, hrB, hcA, hdis, hun, hA, hB, hcross⟩ := tree_split hT hrc
      have hcard : Nat.card A + Nat.card B = t := by
        rw [← ht, ← Set.ncard_univ W, ← hun, Set.ncard_union_eq hdis (Set.toFinite _)
          (Set.toFinite _)]
        rfl
      have hApos : 0 < Nat.card A := Nat.card_pos_iff.2 ⟨⟨⟨c, hcA⟩⟩, inferInstance⟩
      have hBpos : 0 < Nat.card B := Nat.card_pos_iff.2 ⟨⟨⟨r, hrB⟩⟩, inferInstance⟩
      obtain ⟨a, ha, hfa⟩ := ih _ (by omega) A _ hA ⟨c, hcA⟩ rfl
      obtain ⟨b, hb, hfb⟩ := ih _ (by omega) B _ hB ⟨r, hrB⟩ rfl
      refine ⟨.graft a b, by rw [← hcard, ← ha, ← hb]; rfl, ?_⟩
      rintro V G x S ⟨d, P, Q, h1, h2, h3, h4, h5, h6⟩
      obtain ⟨f, f1, f2, f3, f4⟩ := hfa V G d P h2
      obtain ⟨g, g1, g2, g3, g4⟩ := hfb V G x Q h3
      have hor : ∀ w, w ∉ A → w ∈ B := fun w hw =>
        ((Set.eq_univ_iff_forall.1 hun w).resolve_left hw)
      have hrA : r ∉ A := fun h => Set.disjoint_left.1 hdis h hrB
      have hne : ∀ y z, f y ≠ g z := fun y z h =>
        Set.disjoint_left.1 h4 (f3 y) (h ▸ g3 z)
      refine ⟨fun w => if h : w ∈ A then f ⟨w, h⟩ else g ⟨w, hor w h⟩, ?_, ?_, ?_, ?_⟩
      · intro y z hyz
        simp only at hyz
        split_ifs at hyz with h h' h'
        · exact congrArg Subtype.val (f1 hyz)
        · exact absurd hyz (hne _ _)
        · exact absurd hyz.symm (hne _ _)
        · exact congrArg Subtype.val (g1 hyz)
      · simp only [hrA, dite_false]
        exact g2
      · intro w
        simp only
        split_ifs with h
        · exact h5 (f3 _)
        · exact h6 (g3 _)
      · intro y z hyz
        simp only
        split_ifs with h h' h'
        · exact f4 _ _ hyz
        · obtain ⟨rfl, rfl⟩ := hcross y h z (hor z h') hyz
          rw [f2, g2]
          exact h1.symm
        · obtain ⟨rfl, rfl⟩ := hcross z h' y (hor y h) hyz.symm
          rw [f2, g2]
          exact h1
        · exact g4 _ _ hyz
    · have hsub : ∀ w, w = r := by
        intro w
        obtain ⟨p⟩ := hT.connected r w
        cases p with
        | nil => rfl
        | cons h _ => exact absurd ⟨_, h⟩ hc
      have : Subsingleton W := ⟨fun y z => (hsub y).trans (hsub z).symm⟩
      have : Nonempty W := ⟨r⟩
      refine ⟨.leaf, by rw [← ht, Nat.card_unique]; rfl, ?_⟩
      intro V G x S hx
      exact ⟨fun _ => x, Function.injective_of_subsingleton _, rfl, fun _ => hx,
        fun y z h => absurd (Subsingleton.elim y z) h.ne⟩

theorem erdos_sos_add {V : Type u} {W : Type v} [Fintype V] [Fintype W] {G : SimpleGraph V}
    [Fintype G.edgeSet] {T : SimpleGraph W} (hT : T.IsTree)
    (h : Fintype.card W * Fintype.card V < 2 * G.edgeFinset.card + 2 * Fintype.card V) :
    T.IsContained G := by
  obtain ⟨r⟩ := hT.connected.nonempty
  obtain ⟨a, ha, hf⟩ := exists_shape.{u, v} _ W T hT r rfl
  rw [Nat.card_eq_fintype_card] at ha
  obtain ⟨x, S, hx⟩ := exists_embeds G a (by rwa [ha])
  obtain ⟨f, f1, -, -, f4⟩ := hf V G x S hx
  exact ⟨⟨⟨f, fun h => f4 _ _ h⟩, f1⟩⟩

theorem erdos_sos {V : Type u} {W : Type v} [Fintype V] [Fintype W] {G : SimpleGraph V}
    [Fintype G.edgeSet] {T : SimpleGraph W} (hT : T.IsTree) (ht : 2 ≤ Fintype.card W)
    (h : (Fintype.card W - 2) * Fintype.card V < 2 * G.edgeFinset.card) :
    T.IsContained G := by
  refine erdos_sos_add hT ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
  rw [hk] at h ⊢
  rw [Nat.add_sub_cancel_left] at h
  rw [add_mul]
  omega

end Erdos743.ErdosSos

open SimpleGraph

universe u

namespace Erdos743.SmallClique

section Matchings

variable {V : Type u} [DecidableEq V]

inductive PM (F : SimpleGraph V) : Finset V → Prop
  | empty : PM F ∅
  | pair {A : Finset V} {a b : V} (hA : PM F A) (hab : F.Adj a b) (ha : a ∉ A) (hb : b ∉ A) :
      PM F (insert a (insert b A))

theorem card_pair {A : Finset V} {a b : V} (hab : a ≠ b) (ha : a ∉ A) (hb : b ∉ A) :
    (insert a (insert b A)).card = A.card + 2 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]

theorem PM.even {F : SimpleGraph V} {A : Finset V} (h : PM F A) : ∃ m, A.card = 2 * m := by
  induction h with
  | empty => exact ⟨0, rfl⟩
  | pair hA hab ha hb ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, by rw [card_pair hab.ne ha hb, hm]; ring⟩

theorem PM.extract {F : SimpleGraph V} {A : Finset V} (h : PM F A) {w : V} (hw : w ∈ A) :
    ∃ (x : V) (A' : Finset V), F.Adj w x ∧ w ∉ A' ∧ x ∉ A' ∧ PM F A' ∧
      A = insert w (insert x A') := by
  induction h with
  | empty => simp at hw
  | @pair A a b hA hab ha hb ih =>
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨b, A, hab, ha, hb, hA, rfl⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨a, A, hab.symm, hb, ha, hA, Finset.insert_comm _ _ _⟩
    obtain ⟨x, A', h1, h2, h3, h4, rfl⟩ := ih hw
    simp only [Finset.mem_insert, not_or] at ha hb
    refine ⟨x, insert a (insert b A'), h1, ?_, ?_, h4.pair hab ha.2.2 hb.2.2, ?_⟩
    · simp only [Finset.mem_insert, not_or]
      exact ⟨Ne.symm ha.1, Ne.symm hb.1, h2⟩
    · simp only [Finset.mem_insert, not_or]
      exact ⟨Ne.symm ha.2.1, Ne.symm hb.2.1, h3⟩
    · ext z
      simp only [Finset.mem_insert]
      tauto

theorem two_matchings {F : SimpleGraph V} (n : ℕ) : ∀ (A B : Finset V) (u v w : V),
    A.card = n → B.card = n → PM F A → PM F B → u ∉ A → v ∉ A → u ≠ v → w ∉ B →
    ∃ C ⊆ A ∪ B, PM F C ∧ (C.card = n + 2 ∨ (C.card = n ∧ w ∉ C ∧ (u ∉ C ∨ v ∉ C))) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A B u v w hAn hBn hA hB hu hv huv hw
    by_cases hwA : w ∈ A
    swap
    · exact ⟨A, Finset.subset_union_left, hA, Or.inr ⟨hAn, hwA, Or.inl hu⟩⟩
    obtain ⟨x, A', hwx, hwA', hxA', hA', rfl⟩ := hA.extract hwA
    rw [card_pair hwx.ne hwA' hxA'] at hAn
    by_cases hxB : x ∈ B
    swap
    · refine ⟨insert w (insert x B), ?_, hB.pair hwx hw hxB, Or.inl ?_⟩
      · intro z
        simp only [Finset.mem_insert, Finset.mem_union]
        tauto
      · rw [card_pair hwx.ne hw hxB, hBn]
    obtain ⟨y, B', hxy, hxB', hyB', hB', rfl⟩ := hB.extract hxB
    rw [card_pair hxy.ne hxB' hyB'] at hBn
    simp only [Finset.mem_insert, not_or] at hu hv hw
    by_cases hyA : y ∈ A'
    swap
    · refine ⟨insert x (insert y A'), ?_, hA'.pair hxy hxA' hyA, Or.inr ⟨?_, ?_, ?_⟩⟩
      · intro z
        simp only [Finset.mem_insert, Finset.mem_union]
        tauto
      · rw [card_pair hxy.ne hxA' hyA, hAn]
      · simp only [Finset.mem_insert, not_or]
        exact ⟨hw.1, hw.2.1, hwA'⟩
      · simp only [Finset.mem_insert, not_or]
        by_cases huy : u = y
        · exact Or.inr ⟨hv.2.1, fun h => huv (huy.trans h.symm), hv.2.2⟩
        · exact Or.inl ⟨hu.2.1, huy, hu.2.2⟩
    obtain ⟨C, hCs, hC, hcase⟩ := ih (n - 2) (by omega) A' B' u v y (by omega) (by omega) hA' hB'
      hu.2.2 hv.2.2 huv hyB'
    have hwC : w ∉ C := fun h => (Finset.mem_union.1 (hCs h)).elim hwA' hw.2.2
    have hxC : x ∉ C := fun h => (Finset.mem_union.1 (hCs h)).elim hxA' hxB'
    rcases hcase with hc | ⟨hc, hyC, huvC⟩
    · refine ⟨insert w (insert x C), ?_, hC.pair hwx hwC hxC, Or.inl ?_⟩
      · intro z
        have := @hCs z
        simp only [Finset.mem_insert, Finset.mem_union] at this ⊢
        tauto
      · rw [card_pair hwx.ne hwC hxC]
        omega
    · refine ⟨insert x (insert y C), ?_, hC.pair hxy hxC hyC, Or.inr ⟨?_, ?_, ?_⟩⟩
      · intro z
        have := @hCs z
        simp only [Finset.mem_insert, Finset.mem_union] at this ⊢
        tauto
      · rw [card_pair hxy.ne hxC hyC]
        omega
      · simp only [Finset.mem_insert, not_or]
        exact ⟨hw.1, hw.2.1, hwC⟩
      · simp only [Finset.mem_insert, not_or]
        have huy : u ≠ y := fun h => hu.2.2 (h ▸ hyA)
        have hvy : v ≠ y := fun h => hv.2.2 (h ▸ hyA)
        exact huvC.imp (fun h => ⟨hu.2.1, huy, h⟩) fun h => ⟨hv.2.1, hvy, h⟩

theorem free_structure {F : SimpleGraph V} {S M : Finset V} {r : ℕ}
    (hmax : ∀ A ⊆ S, PM F A → A.card ≤ 2 * r)
    (hfree : ∀ v ∈ S, ∃ A ⊆ S, v ∉ A ∧ PM F A ∧ A.card = 2 * r)
    (hMS : M ⊆ S) (hM : PM F M) (hMr : M.card = 2 * r) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (huM : u ∉ M) (hvM : v ∉ M) (huv : u ≠ v) :
    ¬ F.Adj u v ∧ ∀ w ∈ S, F.Adj u w → ¬ F.Adj v w := by
  have key : ∀ C ⊆ S, PM F C → C.card = 2 * r → ∀ a ∈ S, ∀ b ∈ S, a ∉ C → b ∉ C → ¬ F.Adj a b := by
    intro C hCS hC hCr a ha b hb haC hbC hab
    have := hmax _ (Finset.insert_subset ha (Finset.insert_subset hb hCS)) (hC.pair hab haC hbC)
    rw [card_pair hab.ne haC hbC] at this
    omega
  refine ⟨key M hMS hM hMr u hu v hv huM hvM, fun w hw huw hvw => ?_⟩
  obtain ⟨B, hBS, hwB, hB, hBr⟩ := hfree w hw
  obtain ⟨C, hCs, hC, hcase⟩ := two_matchings _ M B u v w hMr hBr hM hB huM hvM huv hwB
  have hCS := hCs.trans (Finset.union_subset hMS hBS)
  rcases hcase with hc | ⟨hc, hwC, huC | hvC⟩
  · have := hmax C hCS hC
    omega
  · exact key C hCS hC hc u hu w hw huC hwC huw
  · exact key C hCS hC hc v hv w hw hvC hwC hvw

theorem exists_max {F : SimpleGraph V} (S : Finset V) :
    ∃ M ⊆ S, PM F M ∧ ∀ A ⊆ S, PM F A → A.card ≤ M.card := by
  classical
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image (S.powerset.filter (PM F)) Finset.card
    ⟨∅, by simp [PM.empty]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hM hmax
  exact ⟨M, hM.1, hM.2, fun A h1 h2 => hmax A ⟨h1, h2⟩⟩

theorem exists_indep {F : SimpleGraph V} {S : Finset V} {r : ℕ}
    (hmax : ∀ A ⊆ S, PM F A → A.card ≤ 2 * r) :
    ∃ I ⊆ S, (∀ a ∈ I, ∀ b ∈ I, ¬ F.Adj a b) ∧ S.card ≤ I.card + 2 * r := by
  obtain ⟨M, hMS, hM, hMm⟩ := exists_max (F := F) S
  refine ⟨S \ M, Finset.sdiff_subset, ?_, ?_⟩
  · intro a ha b hb hab
    rw [Finset.mem_sdiff] at ha hb
    have := hMm _ (Finset.insert_subset ha.1 (Finset.insert_subset hb.1 hMS))
      (hM.pair hab ha.2 hb.2)
    rw [card_pair hab.ne ha.2 hb.2] at this
    omega
  · have := hmax M hMS hM
    rw [Finset.card_sdiff_of_subset hMS]
    omega

open Classical in
noncomputable def dg (F : SimpleGraph V) (S : Finset V) (v : V) : ℕ :=
  (S.filter fun w => F.Adj v w).card

noncomputable def dsum (F : SimpleGraph V) (S : Finset V) : ℕ := ∑ v ∈ S, dg F S v

theorem dg_mono {V : Type u} {F : SimpleGraph V} {S S' : Finset V} (h : S ⊆ S') (v : V) :
    dg F S v ≤ dg F S' v := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

open Classical in
theorem dg_insert (F : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∉ S) (w : V) :
    dg F (insert v S) w = dg F S w + if F.Adj w v then 1 else 0 := by
  unfold dg
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hv])]
  · rfl

theorem dsum_insert (F : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∉ S) :
    dsum F (insert v S) = dsum F S + 2 * dg F S v := by
  classical
  have h1 : ∑ w ∈ S, (if F.Adj w v then 1 else 0) = dg F S v := by
    rw [dg, Finset.card_filter]
    exact Finset.sum_congr rfl fun w _ => by simp only [F.adj_comm]
  rw [dsum, Finset.sum_insert hv, Finset.sum_congr rfl fun w _ => dg_insert F hv w,
    Finset.sum_add_distrib, h1, dg_insert F hv v, ite_eq_right (F.loopless.irrefl v), dsum]
  ring

theorem dsum_erase (F : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∈ S) :
    dsum F S ≤ dsum F (S.erase v) + 2 * dg F S v := by
  conv_lhs => rw [← Finset.insert_erase hv]
  rw [dsum_insert F (Finset.notMem_erase v S)]
  have := dg_mono (F := F) (Finset.erase_subset v S) v
  omega

theorem dsum_le {F : SimpleGraph V} (p : ℕ) (S : Finset V) : ∀ r : ℕ,
    (∀ v ∈ S, dg F S v ≤ p) → (∀ A ⊆ S, PM F A → A.card ≤ 2 * r) →
    dsum F S ≤ 2 * (r * (p + 1)) := by
  classical
  induction S using Finset.strongInduction with
  | _ S ih =>
    intro r hdeg hmax
    by_cases hdrop : ∃ v ∈ S, ∀ A ⊆ S.erase v, PM F A → A.card + 2 ≤ 2 * r
    · obtain ⟨v, hv, hdrop⟩ := hdrop
      have h0 := hdrop ∅ (Finset.empty_subset _) PM.empty
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at h0; omega⟩
      have h1 := ih (S.erase v) (Finset.erase_ssubset hv) r
        (fun w hw => (dg_mono (Finset.erase_subset v S) w).trans (hdeg w (Finset.mem_of_mem_erase hw)))
        fun A hA hPA => by have := hdrop A hA hPA; omega
      have h2 := dsum_erase F hv
      have h3 := hdeg v hv
      nlinarith
    push Not at hdrop
    have hfree : ∀ v ∈ S, ∃ A ⊆ S, v ∉ A ∧ PM F A ∧ A.card = 2 * r := by
      intro v hv
      obtain ⟨A, hA, hPA, hc⟩ := hdrop v hv
      have hAS := hA.trans (Finset.erase_subset v S)
      refine ⟨A, hAS, fun h => Finset.notMem_erase v S (hA h), hPA, ?_⟩
      have h1 := hmax A hAS hPA
      obtain ⟨m, hm⟩ := hPA.even
      omega
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp [dsum]
    obtain ⟨M, hMS, -, hM, hMr⟩ := hfree v hv
    have hst := fun u hu v hv => free_structure hmax hfree hMS hM hMr (u := u) (v := v) hu hv
    have h1 : ∑ v ∈ M, dg F S v ≤ 2 * r * p := by
      rw [← hMr, ← smul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun v hv => hdeg v (hMS hv)
    have h2 : ∑ u ∈ S \ M, dg F S u ≤ 2 * r := by
      have e : ∑ u ∈ S \ M, dg F S u =
          ∑ w ∈ S, ((S \ M).filter fun u => F.Adj u w).card := by
        simp only [dg, Finset.card_filter]
        exact Finset.sum_comm
      rw [e, ← hMr, Finset.card_eq_sum_ones, ← Finset.sum_sdiff hMS]
      have e0 : ∑ w ∈ S \ M, ((S \ M).filter fun u => F.Adj u w).card = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u hu huw
        rw [Finset.mem_sdiff] at hu hw
        exact (hst u hu.1 w hw.1 hu.2 hw.2 huw.ne).1 huw
      rw [e0, zero_add]
      refine Finset.sum_le_sum fun w hw => Finset.card_le_one.2 ?_
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_sdiff] at ha hb
      by_contra hab
      exact (hst a ha.1.1 b hb.1.1 ha.1.2 hb.1.2 hab).2 w (hMS hw) ha.2 hb.2
    have h3 : dsum F S = ∑ u ∈ S \ M, dg F S u + ∑ v ∈ M, dg F S v :=
      (Finset.sum_sdiff hMS).symm
    rw [h3]
    nlinarith

theorem dsum_le_of_triangleFree {F : SimpleGraph V} (p : ℕ) (S : Finset V) : ∀ r y : ℕ,
    (∀ v ∈ S, dg F S v ≤ p) → r ≤ p →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, F.Adj a b → F.Adj b c → ¬ F.Adj a c) →
    (∀ A ⊆ S, PM F A → A.card ≤ 2 * r) →
    (∀ I ⊆ S, (∀ a ∈ I, ∀ b ∈ I, ¬ F.Adj a b) → I.card + 2 * r ≤ S.card + y) →
    dsum F S ≤ 2 * (y * p + 2 * r) := by
  classical
  induction S using Finset.strongInduction with
  | _ S ih =>
    intro r y hdeg hrp htri hmax hind
    by_cases hdrop : ∃ v ∈ S, ∀ A ⊆ S.erase v, PM F A → A.card + 2 ≤ 2 * r
    · obtain ⟨v, hv, hdrop⟩ := hdrop
      have h0 := hdrop ∅ (Finset.empty_subset _) PM.empty
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at h0; omega⟩
      have hmax' : ∀ A ⊆ S.erase v, PM F A → A.card ≤ 2 * r := fun A hA hPA => by
        have := hdrop A hA hPA
        omega
      have hc := Finset.card_erase_add_one hv
      have hsub := Finset.erase_subset v S
      obtain ⟨I, hI, hI2, hI3⟩ := exists_indep hmax'
      have hy := hind I (hI.trans hsub) hI2
      obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      have h1 := ih (S.erase v) (Finset.erase_ssubset hv) r y
        (fun w hw => (dg_mono hsub w).trans (hdeg w (hsub hw))) (by omega)
        (fun a ha b hb c hc => htri a (hsub ha) b (hsub hb) c (hsub hc)) hmax'
        fun J hJ hJ2 => by have := hind J (hJ.trans hsub) hJ2; omega
      have h2 := dsum_erase F hv
      have h3 := hdeg v hv
      nlinarith
    push Not at hdrop
    have hfree : ∀ v ∈ S, ∃ A ⊆ S, v ∉ A ∧ PM F A ∧ A.card = 2 * r := by
      intro v hv
      obtain ⟨A, hA, hPA, hc⟩ := hdrop v hv
      have hAS := hA.trans (Finset.erase_subset v S)
      refine ⟨A, hAS, fun h => Finset.notMem_erase v S (hA h), hPA, ?_⟩
      have h1 := hmax A hAS hPA
      obtain ⟨m, hm⟩ := hPA.even
      omega
    have hdeg' : ∀ v ∈ S, dg F S v ≤ y + 1 := by
      intro v hv
      obtain ⟨M, hMS, hvM, hM, hMr⟩ := hfree v hv
      have hst := fun u hu v hv => free_structure hmax hfree hMS hM hMr (u := u) (v := v) hu hv
      have hdis : Disjoint (S.filter fun w => F.Adj v w) ((S \ M).erase v) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff] at ha hb
        exact (hst v hv a ha.1 hvM hb.2.2 hb.1.symm).1 ha.2
      have := hind ((S.filter fun w => F.Adj v w) ∪ (S \ M).erase v) ?_ ?_
      · rw [Finset.card_union_of_disjoint hdis, Finset.card_erase_of_mem (by simp [hv, hvM]),
          Finset.card_sdiff_of_subset hMS] at this
        have h1 : M.card + 1 ≤ S.card := by
          rw [← Finset.card_insert_of_notMem hvM]
          exact Finset.card_le_card (Finset.insert_subset hv hMS)
        have h2 : dg F S v = (S.filter fun w => F.Adj v w).card := by
          unfold dg
          congr
        omega
      · intro a
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff]
        tauto
      · have hmix : ∀ a, a ∈ S ∧ F.Adj v a → ∀ b, b ≠ v ∧ b ∈ S ∧ b ∉ M → ¬ F.Adj b a :=
          fun a ha b hb hab => (hst v hv b hb.2.1 hvM hb.2.2 hb.1.symm).2 a ha.1 ha.2 hab
        intro a ha b hb hab
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact htri v hv a ha.1 b hb.1 ha.2 hab hb.2
        · exact hmix a ha b hb hab.symm
        · exact hmix b hb a ha hab
        · exact (hst a ha.2.1 b hb.2.1 ha.2.2 hb.2.2 hab.ne).1 hab
    have h1 := dsum_le (y + 1) S r hdeg' hmax
    nlinarith [Nat.mul_le_mul_left y hrp]

end Matchings

section Colourings

variable {V : Type u} [DecidableEq V]

def Col (H : SimpleGraph V) (S : Finset V) (m : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ a ∈ S, c a < m) ∧ ∀ a ∈ S, ∀ b ∈ S, H.Adj a b → c a ≠ c b

theorem Col.mono {V : Type u} {H : SimpleGraph V} {S : Finset V} {m m' : ℕ} (h : Col H S m) (hm : m ≤ m') :
    Col H S m' := by
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, fun a ha => (h1 a ha).trans_le hm, h2⟩

theorem Col.step {H : SimpleGraph V} {S S' T : Finset V} {m : ℕ} (h : Col H S m)
    (hT : ∀ a ∈ T, ∀ b ∈ T, ¬ H.Adj a b) (hS : ∀ a ∈ S', a ∉ T → a ∈ S) : Col H S' (m + 1) := by
  obtain ⟨c, h1, h2⟩ := h
  refine ⟨fun a => if a ∈ T then m else c a, ?_, ?_⟩
  · intro a ha
    by_cases haT : a ∈ T
    · simp [haT]
    · simpa [haT] using (h1 a (hS a ha haT)).trans (Nat.lt_succ_self m)
  · intro a ha b hb hab
    by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T
    · exact absurd hab (hT a haT b hbT)
    · simpa [haT, hbT] using (h1 b (hS b hb hbT)).ne'
    · simpa [haT, hbT] using (h1 a (hS a ha haT)).ne
    · simpa [haT, hbT] using h2 a (hS a ha haT) b (hS b hb hbT) hab

theorem Col.add {H : SimpleGraph V} {S : Finset V} {m : ℕ} (h : Col H S m) (B : Finset V) :
    Col H (S ∪ B) (m + B.card) := by
  induction B using Finset.induction_on with
  | empty => simpa using h
  | insert b B hb ih =>
    rw [Finset.card_insert_of_notMem hb, ← add_assoc]
    refine ih.step (T := {b}) ?_ ?_
    · intro x hx y hy hxy
      rw [Finset.mem_singleton] at hx hy
      exact hxy.ne (hx.trans hy.symm)
    · intro x hx hxb
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hxb ⊢
      tauto

theorem Col.trivial (H : SimpleGraph V) (S : Finset V) : Col H S S.card := by
  have h : Col H (∅ : Finset V) 0 := ⟨fun _ => 0, by simp, by simp⟩
  simpa using h.add S

theorem PM.col {H : SimpleGraph V} {A : Finset V} (h : PM Hᶜ A) :
    ∃ m, A.card = 2 * m ∧ Col H A m := by
  induction h with
  | empty => exact ⟨0, rfl, Col.trivial H ∅⟩
  | @pair A a b hA hab ha hb ih =>
    obtain ⟨m, hm, hc⟩ := ih
    refine ⟨m + 1, by rw [card_pair hab.ne ha hb, hm]; ring, hc.step (T := {a, b}) ?_ ?_⟩
    · have h1 := (SimpleGraph.compl_adj H a b).1 hab
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy.ne rfl
      · exact h1.2 hxy
      · exact h1.2 hxy.symm
      · exact hxy.ne rfl
    · intro x hx hxT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hxT
      tauto

theorem matching_le {H : SimpleGraph V} {S : Finset V} {κ q : ℕ}
    (hcol : ∀ m, Col H S m → κ ≤ m) (hS : S.card = κ + q) :
    ∀ A ⊆ S, PM Hᶜ A → A.card ≤ 2 * q := by
  intro A hAS hA
  obtain ⟨m, hm, hc⟩ := hA.col
  have h1 := hc.add (S \ A)
  rw [Finset.union_sdiff_of_subset hAS, Finset.card_sdiff_of_subset hAS] at h1
  have h2 := hcol _ h1
  have h3 := Finset.card_le_card hAS
  omega

theorem missing_le {H : SimpleGraph V} (p : ℕ) (S : Finset V) : ∀ κ q x : ℕ,
    S.card = κ + q → q ≤ p → q < κ → (∀ v ∈ S, dg Hᶜ S v ≤ p) → (∀ m, Col H S m → κ ≤ m) →
    (∀ I ⊆ S, (∀ a ∈ I, ∀ b ∈ I, ¬ Hᶜ.Adj a b) → I.card + q ≤ x + κ) →
    dsum Hᶜ S ≤ 2 * ((3 * x + 2) * p) := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    intro κ q x hS hqp hqκ hdeg hcol hind
    by_cases htri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, Hᶜ.Adj a b → Hᶜ.Adj b c → ¬ Hᶜ.Adj a c
    · have := dsum_le_of_triangleFree p S q x hdeg hqp htri (matching_le hcol hS)
        fun I hI hI2 => by have := hind I hI hI2; omega
      nlinarith
    push Not at htri
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac⟩ := htri
    obtain ⟨κ, rfl⟩ : ∃ κ', κ = κ' + 1 := ⟨κ - 1, by omega⟩
    have hb' : b ∈ S.erase a := Finset.mem_erase.2 ⟨hab.ne', hb⟩
    have hc' : c ∈ (S.erase a).erase b :=
      Finset.mem_erase.2 ⟨hbc.ne', Finset.mem_erase.2 ⟨hac.ne', hc⟩⟩
    have s1 := Finset.erase_subset a S
    have s2 := Finset.erase_subset b (S.erase a)
    have s3 := Finset.erase_subset c ((S.erase a).erase b)
    have c1 := Finset.card_erase_add_one ha
    have c2 := Finset.card_erase_add_one hb'
    have c3 := Finset.card_erase_add_one hc'
    have d1 := dsum_erase Hᶜ ha
    have d2 := dsum_erase Hᶜ hb'
    have d3 := dsum_erase Hᶜ hc'
    have e1 := hdeg a ha
    have e2 := (dg_mono (F := Hᶜ) s1 b).trans (hdeg b hb)
    have e3 := (dg_mono (F := Hᶜ) (s2.trans s1) c).trans (hdeg c hc)
    have hss : ((S.erase a).erase b).erase c ⊂ S :=
      Finset.ssubset_of_subset_of_ssubset (s3.trans s2) (Finset.erase_ssubset ha)
    have hmem : ∀ x ∈ S, x ∉ ({a, b, c} : Finset V) → x ∈ ((S.erase a).erase b).erase c := by
      intro x hx hxT
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase] at hxT ⊢
      tauto
    generalize ((S.erase a).erase b).erase c = S' at c3 d3 hss hmem
    have hcol' : ∀ m, Col H S' m → κ ≤ m := by
      intro m hm
      have := hcol _ (hm.step (T := {a, b, c}) ?_ hmem)
      · omega
      · have h1 := ((SimpleGraph.compl_adj H a b).1 hab).2
        have h2 := ((SimpleGraph.compl_adj H b c).1 hbc).2
        have h3 := ((SimpleGraph.compl_adj H a c).1 hac).2
        have h1' : ¬ H.Adj b a := fun h => h1 h.symm
        have h2' : ¬ H.Adj c b := fun h => h2 h.symm
        have h3' : ¬ H.Adj c a := fun h => h3 h.symm
        intro x hx y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | assumption | exact H.loopless.irrefl _
    have h0 := hcol' _ (Col.trivial H S')
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
    have hS' : S'.card = κ + q := by omega
    obtain ⟨I, hI, hI2, hI3⟩ := exists_indep (matching_le hcol' hS')
    have hx := hind I (hI.trans hss.subset) hI2
    obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    have := ih S' hss κ q x hS' (by omega) (by omega)
      (fun v hv => (dg_mono hss.subset v).trans (hdeg v (hss.subset hv))) hcol'
      fun J hJ hJ2 => by have := hind J (hJ.trans hss.subset) hJ2; omega
    nlinarith

theorem exists_critical {H : SimpleGraph V} {k : ℕ} (S : Finset V)
    (h : ∀ m, Col H S m → k ≤ m) :
    ∃ S', (∀ m, Col H S' m → k ≤ m) ∧ ∀ v ∈ S', k ≤ dg H S' v + 1 := by
  classical
  induction S using Finset.strongInduction with
  | _ S ih =>
    by_cases hc : ∃ v ∈ S, ∀ m, Col H (S.erase v) m → k ≤ m
    · obtain ⟨v, hv, hc⟩ := hc
      exact ih _ (Finset.erase_ssubset hv) hc
    push Not at hc
    refine ⟨S, h, fun v hv => ?_⟩
    obtain ⟨m, hm, hmk⟩ := hc v hv
    by_contra hlt
    obtain ⟨c, h1, h2⟩ := hm
    have hcard : ((S.filter fun w => H.Adj v w).image c).card < (Finset.range (k - 1)).card := by
      rw [Finset.card_range]
      refine Finset.card_image_le.trans_lt ?_
      have : dg H S v = (S.filter fun w => H.Adj v w).card := by
        unfold dg
        congr
      omega
    obtain ⟨r, hr, hr2⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    rw [Finset.mem_range] at hr
    have hnew : ∀ w ∈ S, H.Adj v w → r ≠ c w := fun w hw hvw h =>
      hr2 (Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hw, hvw⟩, h.symm⟩)
    have := h (k - 1) ⟨fun a => if a = v then r else c a, ?_, ?_⟩
    · omega
    · intro a ha
      by_cases hav : a = v
      · simpa [hav] using hr
      · have := h1 a (Finset.mem_erase.2 ⟨hav, ha⟩)
        simp only [hav, ite_false]
        omega
    · intro a ha b hb hab
      by_cases hav : a = v <;> by_cases hbv : b = v
      · exact absurd (hav.trans hbv.symm) hab.ne
      · simpa [hav, hbv] using hnew b hb (hav ▸ hab)
      · simpa [hav, hbv] using (hnew a ha (hbv ▸ hab.symm)).symm
      · simpa [hav, hbv] using
          h2 a (Finset.mem_erase.2 ⟨hav, ha⟩) b (Finset.mem_erase.2 ⟨hbv, hb⟩) hab

end Colourings

section Packing

theorem edges_copy_le {V : Type u} {i : ℕ} {T : SimpleGraph (Fin i)} (hT : T.IsTree)
    {G : SimpleGraph V} (f : T.Copy G) : f.toSubgraph.edgeSet.ncard + 1 ≤ i := by
  classical
  have h1 := hT.card_edgeFinset
  rw [Fintype.card_fin] at h1
  have h2 : f.toSubgraph.edgeSet = Sym2.map f '' T.edgeSet := by
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_top]
    rfl
  have h3 := Set.ncard_image_le (f := Sym2.map f) (Set.toFinite T.edgeSet)
  have h4 : T.edgeSet.ncard = T.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  rw [← h2, h4] at h3
  omega

theorem edges_comp_ofLE {V : Type u} {i : ℕ} {T : SimpleGraph (Fin i)} {G G' : SimpleGraph V}
    (h : G' ≤ G) (f : T.Copy G') :
    ((Copy.ofLE G' G h).comp f).toSubgraph.edgeSet = f.toSubgraph.edgeSet := by
  rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
  rfl

theorem greedy {V : Type u} [Fintype V] (T : (i : ℕ) → SimpleGraph (Fin i)) (m : ℕ) :
    ∀ G : SimpleGraph V, (∀ i ∈ Set.Icc 2 m, (T i).IsTree) →
    (∀ j, j + 2 ≤ m → j * Fintype.card V + m * (m - 1) <
      2 * G.edgeSet.ncard + (j + 2) * (j + 1)) →
    ∃ E : ℕ → Set (Sym2 V), (∀ i ∈ Set.Icc 2 m, ∃ f : (T i).Copy G, f.toSubgraph.edgeSet = E i) ∧
      ∀ i ∈ Set.Icc 2 m, ∀ j ∈ Set.Icc 2 m, i ≠ j → Disjoint (E i) (E j) := by
  classical
  induction m with
  | zero =>
    intro G _ _
    refine ⟨fun _ => ∅, ?_, ?_⟩
    · rintro i ⟨h1, h2⟩
      omega
    · rintro i ⟨h1, h2⟩
      omega
  | succ m ih =>
    intro G hT hG
    rcases Nat.lt_or_ge m 1 with hm | hm
    · refine ⟨fun _ => ∅, ?_, ?_⟩
      · rintro i ⟨h1, h2⟩
        omega
      · rintro i ⟨h1, h2⟩
        omega
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hTm := hT (m + 2) ⟨by omega, le_rfl⟩
    have h0 := hG m le_rfl
    have hc : ∀ G' : SimpleGraph V, G'.edgeSet.ncard = G'.edgeFinset.card := fun G' =>
      Set.ncard_eq_toFinset_card' _
    obtain ⟨f⟩ := ErdosSos.erdos_sos (G := G) hTm (by simp) (by
      rw [Fintype.card_fin, ← hc]
      simp only [Nat.add_sub_cancel] at h0 ⊢
      rw [show m + 1 + 1 = m + 2 from rfl] at h0
      nlinarith)
    set X := f.toSubgraph.edgeSet with hX
    have hXm : X.ncard + 1 ≤ m + 2 := edges_copy_le hTm f
    have hle : G.deleteEdges X ≤ G := SimpleGraph.deleteEdges_le X
    have hcard : G.edgeSet.ncard ≤ (G.deleteEdges X).edgeSet.ncard + X.ncard := by
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact Set.ncard_le_ncard_sdiff_add_ncard _ _ (Set.toFinite _)
    obtain ⟨E, hE1, hE2⟩ := ih (G.deleteEdges X) (fun i hi => hT i ⟨hi.1, by have := hi.2; omega⟩) (by
      intro j hj
      have := hG j (by omega)
      simp only [Nat.add_sub_cancel] at this ⊢
      nlinarith)
    have hEX : ∀ i ∈ Set.Icc 2 (m + 1), Disjoint X (E i) := by
      intro i hi
      obtain ⟨g, hg⟩ := hE1 i hi
      rw [← hg, Set.disjoint_left]
      intro e he he'
      have := g.toSubgraph.edgeSet_subset he'
      rw [SimpleGraph.edgeSet_deleteEdges] at this
      exact this.2 he
    refine ⟨fun i => if i = m + 2 then X else E i, ?_, ?_⟩
    · intro i hi
      by_cases him : i = m + 2
      · subst him
        exact ⟨f, by simp [hX]⟩
      · obtain ⟨g, hg⟩ := hE1 i ⟨hi.1, by have := hi.2; omega⟩
        exact ⟨(Copy.ofLE _ _ hle).comp g, by rw [edges_comp_ofLE, hg]; simp [him]⟩
    · intro i hi j hj hij
      by_cases him : i = m + 2 <;> by_cases hjm : j = m + 2
      · exact absurd (him.trans hjm.symm) hij
      · simpa [him, hjm] using hEX j ⟨hj.1, by have := hj.2; omega⟩
      · simpa [him, hjm] using (hEX i ⟨hi.1, by have := hi.2; omega⟩).symm
      · simpa [him, hjm] using
          hE2 i ⟨hi.1, by have := hi.2; omega⟩ j ⟨hj.1, by have := hj.2; omega⟩ hij

theorem count_of_missing {k p D E j : ℤ} (hE : E + D + (k + p) = (k + p) * (k + p))
    (h : 0 < 6 * k * p + 3 * p ^ 2 + 2 * p + 6 * k - k ^ 2 - 1 - 4 * D) :
    j * (k + p) + k * (k - 1) < E + (j + 2) * (j + 1) := by
  nlinarith [sq_nonneg (2 * j + 3 - k - p)]

theorem count_large {k p D E j : ℤ} (hE : E + D + (k + p) = (k + p) * (k + p))
    (hD : D ≤ (k + p) * p) (hk : 2 ≤ k) (hp : k ≤ p) (hj : j + 2 ≤ k) :
    j * (k + p) + k * (k - 1) < E + (j + 2) * (j + 1) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hj), sq_nonneg (k - j - 2)]

theorem count_middle {k p D E j : ℤ} (hE : E + D + (k + p) = (k + p) * (k + p))
    (hD : D ≤ 2 * (p * (p + 1))) (hp : p < k) (hp5 : k ≤ 5 * p + 4) :
    j * (k + p) + k * (k - 1) < E + (j + 2) * (j + 1) := by
  refine count_of_missing hE ?_
  nlinarith [mul_nonneg (show 0 ≤ k - p - 1 by omega) (show 0 ≤ 5 * p + 4 - k by omega)]

theorem count_small {k w z D E j : ℤ} (hE : E + D + (k + (w + z)) = (k + (w + z)) * (k + (w + z)))
    (hD : D ≤ 2 * ((3 * z + 2) * (w + z))) (hw : 0 ≤ w) (hz : 0 ≤ z) (hk : 2 ≤ k)
    (hkw : 4 * k ^ 2 ≤ 3 * (k + w) ^ 2) (hp : 7 * (w + z) ≤ 2 * k) :
    j * (k + (w + z)) + k * (k - 1) < E + (j + 2) * (j + 1) := by
  refine count_of_missing hE ?_
  nlinarith [mul_nonneg hz (show 0 ≤ 6 * k - 18 * w - 21 * z by omega)]

theorem dsum_univ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    2 * G.edgeSet.ncard = dsum G Finset.univ := by
  classical
  have h : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  rw [h, ← G.sum_degrees_eq_twice_card_edges, dsum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  unfold dg
  congr

theorem dg_compl {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) :
    dg G Finset.univ v + dg Gᶜ Finset.univ v + 1 = Fintype.card V := by
  classical
  have h1 : dg G Finset.univ v = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    unfold dg
    congr
  have h2 : dg Gᶜ Finset.univ v = Gᶜ.degree v := by
    rw [← Gᶜ.card_neighborFinset_eq_degree, Gᶜ.neighborFinset_eq_filter]
    unfold dg
    congr
  rw [h1, h2, SimpleGraph.degree_compl]
  have := G.degree_lt_card_verts v
  omega

theorem edges_enough {V : Type u} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {k p w : ℕ}
    (hk : 2 ≤ k) (hn : Fintype.card V = k + p) (hdeg : ∀ v, dg Hᶜ Finset.univ v ≤ p)
    (hcol : ∀ m, Col H Finset.univ m → k ≤ m) (hw : w ≤ k)
    (hcl : ∀ I : Finset V, H.IsClique I → I.card ≤ w)
    (hkw : 4 * k ^ 2 ≤ 3 * (2 * k - w) ^ 2) (j : ℕ) (hj : j + 2 ≤ k) :
    j * Fintype.card V + k * (k - 1) < 2 * H.edgeSet.ncard + (j + 2) * (j + 1) := by
  have hE : dsum H Finset.univ + dsum Hᶜ Finset.univ + (k + p) = (k + p) * (k + p) := by
    have h1 : ∑ v : V, (dg H Finset.univ v + dg Hᶜ Finset.univ v + 1) = ∑ _v : V, (k + p) :=
      Finset.sum_congr rfl fun v _ => (dg_compl H v).trans hn
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    simpa [dsum, hn] using h1
  have hS : (Finset.univ : Finset V).card = k + p := by rw [Finset.card_univ, hn]
  rw [dsum_univ, hn]
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hgoal : (j : ℤ) * (k + p) + k * (k - 1) <
      dsum H Finset.univ + (j + 2) * (j + 1) →
      j * (k + p) + k * (k - 1) < dsum H Finset.univ + (j + 2) * (j + 1) := by
    intro h
    subst hk'
    rw [Nat.add_sub_cancel]
    push_cast at h
    zify
    linarith
  apply hgoal
  have hE' : (dsum H Finset.univ : ℤ) + dsum Hᶜ Finset.univ + (k + p) = (k + p) * (k + p) := by
    exact_mod_cast hE
  rcases Nat.lt_or_ge p k with hpk | hpk
  swap
  · have hD : dsum Hᶜ Finset.univ ≤ (k + p) * p := by
      rw [← hS, ← smul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun v _ => hdeg v
    exact count_large hE' (by exact_mod_cast hD) (by exact_mod_cast hk) (by exact_mod_cast hpk)
      (by exact_mod_cast hj)
  have hmat := matching_le hcol hS
  rcases Nat.lt_or_ge (5 * p + 4) k with h5 | h5
  swap
  · have hD := dsum_le p Finset.univ p (fun v _ => hdeg v) hmat
    exact count_middle hE' (by exact_mod_cast hD) (by exact_mod_cast hpk) (by exact_mod_cast h5)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hw
  have hclique : ∀ I : Finset V, (∀ a ∈ I, ∀ b ∈ I, ¬ Hᶜ.Adj a b) → I.card ≤ w := by
    intro I hI
    refine hcl I fun a ha b hb hab => ?_
    by_contra h
    exact hI a ha b hb ((SimpleGraph.compl_adj H a b).2 ⟨hab, h⟩)
  obtain ⟨I, -, hI, hI2⟩ := exists_indep hmat
  have hI3 := hclique I hI
  obtain ⟨z, rfl⟩ : ∃ z, p = t + z := ⟨p - t, by omega⟩
  have hD := missing_le (H := H) (t + z) Finset.univ (w + t) (t + z) z hS le_rfl hpk
    (fun v _ => hdeg v) hcol fun J _ hJ => by have := hclique J hJ; omega
  rw [show 2 * (w + t) - w = w + t + t by omega] at hkw
  push_cast at hE' ⊢
  exact count_small hE' (by exact_mod_cast hD) (by positivity) (by positivity)
    (by exact_mod_cast hk) (by exact_mod_cast hkw) (by exact_mod_cast (by omega))

end Packing

theorem trees_pack (k : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hχ : (k : ℕ∞) ≤ G.chromaticNumber) (hω : G.cliqueNum ≤ k)
    (hw : 4 * k ^ 2 ≤ 3 * (2 * k - G.cliqueNum) ^ 2)
    (T : (i : ℕ) → SimpleGraph (Fin i)) (hT : ∀ i ∈ Set.Icc 2 k, (T i).IsTree) :
    ∃ f : (i : Set.Icc 2 k) → (T i).Copy G,
      Pairwise fun i j => Disjoint (f i).toSubgraph.edgeSet (f j).toSubgraph.edgeSet := by
  classical
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have he : IsEmpty (Set.Icc 2 k) := ⟨fun i => by have h1 := i.2.1; have h2 := i.2.2; omega⟩
    exact ⟨fun i => he.elim i, fun i => he.elim i⟩
  have hcolG : ∀ m, Col G Finset.univ m → k ≤ m := by
    rintro m ⟨c, h1, h2⟩
    have hc : G.Colorable m := ⟨SimpleGraph.Coloring.mk (fun v => (⟨c v, h1 v (Finset.mem_univ v)⟩ : Fin m))
      fun {a b} hab h => h2 a (Finset.mem_univ a) b (Finset.mem_univ b) hab (congrArg Fin.val h)⟩
    exact_mod_cast hχ.trans hc.chromaticNumber_le
  obtain ⟨S, hcolS, hdegS⟩ := exists_critical Finset.univ hcolG
  let emb : {x // x ∈ S} ↪ V := Function.Embedding.subtype _
  let H : SimpleGraph {x // x ∈ S} := G.comap emb
  have hcard : Fintype.card {x // x ∈ S} = S.card := Fintype.card_coe S
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le (hcolS _ (Col.trivial G S))
  have hcolH : ∀ m, Col H Finset.univ m → k ≤ m := by
    rintro m ⟨c, h1, h2⟩
    refine hcolS m ⟨fun a => if h : a ∈ S then c ⟨a, h⟩ else 0, ?_, ?_⟩
    · intro a ha
      simpa [ha] using h1 ⟨a, ha⟩ (Finset.mem_univ _)
    · intro a ha b hb hab
      simpa [ha, hb] using h2 ⟨a, ha⟩ (Finset.mem_univ _) ⟨b, hb⟩ (Finset.mem_univ _) hab
  have hdegH : ∀ v, dg Hᶜ Finset.univ v ≤ p := by
    intro v
    have h1 := dg_compl H v
    have h2 := hdegS v.1 v.2
    have h3 : dg G S v.1 ≤ dg H Finset.univ v := by
      refine Finset.card_le_card_of_surjOn emb ?_
      intro w hw
      obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
      exact ⟨⟨w, hw1⟩, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw2⟩), rfl⟩
    omega
  have hclH : ∀ I : Finset {x // x ∈ S}, H.IsClique I → I.card ≤ G.cliqueNum := by
    intro I hI
    rw [← Finset.card_map emb]
    refine SimpleGraph.IsClique.card_le_cliqueNum ?_
    intro a ha b hb hab
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    exact hI ha hb fun h => hab (congrArg emb h)
  obtain ⟨E, hE1, hE2⟩ := greedy T k H hT
    (edges_enough hk (hcard.trans hp) hdegH hcolH hω hclH hw)
  choose f hf using fun i : Set.Icc 2 k => hE1 i i.2
  let g : H.Copy G := (SimpleGraph.Embedding.comap emb G).toCopy
  have hg : ∀ i, (g.comp (f i)).toSubgraph.edgeSet = Sym2.map emb '' E i := by
    intro i
    rw [← hf i, Subgraph.edgeSet_map, Subgraph.edgeSet_map, ← Set.image_comp, ← Sym2.map_comp]
    rfl
  refine ⟨fun i => g.comp (f i), fun i j hij => ?_⟩
  change Disjoint (g.comp (f i)).toSubgraph.edgeSet (g.comp (f j)).toSubgraph.edgeSet
  rw [hg, hg, Set.disjoint_image_iff (Sym2.map.injective emb.injective)]
  exact hE2 i i.2 j j.2 fun h => hij (Subtype.ext h)

end Erdos743.SmallClique
