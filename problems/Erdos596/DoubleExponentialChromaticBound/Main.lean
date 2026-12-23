import Mathlib

open SimpleGraph Finset

namespace Erdos596Five

def F (n : ℕ) : SimpleGraph (Fin n × Bool) where
  Adj p q := p.1 ≠ q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def HasGluedPair {V : Type} (n : ℕ) (H : SimpleGraph V) : Prop :=
  ∃ f g : Copy (F n) H, ∃ u v : V,
    f.toSubgraph.Adj u v ∧ g.toSubgraph.Adj u v ∧ Set.range f ∩ Set.range g = {u, v}

def Forces {V : Type} (n R : ℕ) (H : SimpleGraph V) : Prop :=
  ∀ c : H.EdgeLabeling (Fin R), ∃ k, F n ⊑ c.labelGraph k

def TriangleFreeColourable (M r : ℕ) : Prop :=
  ∃ h : (⊤ : SimpleGraph (Fin M)).EdgeLabeling (Fin r), ∀ k, (h.labelGraph k).CliqueFree 3

noncomputable def triangleRamsey (r : ℕ) : ℕ :=
  sInf {M : ℕ | ¬ TriangleFreeColourable M r}

lemma kernel (k l : ℕ) : ∃ g : ℕ, ∀ {V : Type} [DecidableEq V] (𝒜 ℬ : Set (Finset V)),
    (∀ A ∈ 𝒜, #A ≤ k) → (∀ B ∈ ℬ, #B ≤ l) → (∀ A ∈ 𝒜, ∀ B ∈ ℬ, ∃ x ∈ A, x ∈ B) →
      ∃ K : Finset V, #K ≤ g ∧ ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ∃ x ∈ K, x ∈ A ∧ x ∈ B := by
  induction l with
  | zero =>
    refine ⟨0, fun 𝒜 ℬ _ hB h => ⟨∅, by simp, fun A hA B hB' => ?_⟩⟩
    obtain ⟨x, _, hx⟩ := h A hA B hB'
    have := hB B hB'
    simp_all
  | succ l ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨k + k * g, fun 𝒜 ℬ hA hB h => ?_⟩
    by_cases hne : 𝒜.Nonempty
    · obtain ⟨A₀, h₀⟩ := hne
      have key : ∀ x, ∃ K : Finset _, #K ≤ g ∧ ∀ A ∈ 𝒜, x ∉ A → ∀ B ∈ ℬ, x ∈ B →
          ∃ y ∈ K, y ∈ A ∧ y ∈ B := by
        intro x
        obtain ⟨K, hK, hK'⟩ := hg {A | A ∈ 𝒜 ∧ x ∉ A} {B | ∃ C ∈ ℬ, x ∈ C ∧ B = C.erase x}
          (fun A h => hA A h.1) (by
            rintro _ ⟨C, hC, hx, rfl⟩
            have := hB C hC
            rw [card_erase_of_mem hx]
            omega) (by
            rintro A ⟨hA', hx⟩ _ ⟨C, hC, hx', rfl⟩
            obtain ⟨y, hy, hy'⟩ := h A hA' C hC
            exact ⟨y, hy, mem_erase.2 ⟨fun e => hx (e ▸ hy), hy'⟩⟩)
        refine ⟨K, hK, fun A hA' hx B hB' hx' => ?_⟩
        obtain ⟨y, h1, h2, h3⟩ := hK' A ⟨hA', hx⟩ _ ⟨B, hB', hx', rfl⟩
        exact ⟨y, h1, h2, mem_of_mem_erase h3⟩
      choose K hK hK' using key
      refine ⟨A₀ ∪ A₀.biUnion K, ?_, fun A hA' B hB' => ?_⟩
      · calc _ ≤ #A₀ + #(A₀.biUnion K) := card_union_le _ _
          _ ≤ #A₀ + #A₀ * g := by gcongr; exact card_biUnion_le_card_mul _ _ _ fun x _ => hK x
          _ ≤ _ := by have := hA _ h₀; gcongr
      · obtain ⟨x, hx, hx'⟩ := h _ h₀ B hB'
        by_cases hxA : x ∈ A
        · exact ⟨x, by simp [hx], hxA, hx'⟩
        · obtain ⟨y, h1, h2⟩ := hK' x A hA' hxA B hB' hx'
          exact ⟨y, by simp only [mem_union, mem_biUnion]; exact .inr ⟨x, hx, h1⟩, h2⟩
    · exact ⟨∅, by simp, fun A hA' => (hne ⟨A, hA'⟩).elim⟩

lemma dig (D : ℕ) {E : Type} [DecidableEq E] (o : E → Finset E) (ho : ∀ e, #(o e) ≤ D)
    (S : Finset E) :
    ∃ c : E → Fin (2 * D + 1), ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → e' ∈ o e → c e ≠ c e' := by
  induction S using Finset.strongInduction with
  | H S ih =>
    obtain rfl | hS := S.eq_empty_or_nonempty
    · exact ⟨fun _ => 0, by simp⟩
    obtain ⟨x, hx, hd⟩ : ∃ x ∈ S, #{e ∈ S | x ∈ o e} ≤ D := by
      by_contra! h
      have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := S)
        (fun e x => x ∈ o e)
      have h2 : ∑ e ∈ S, #(S.bipartiteAbove (fun e x => x ∈ o e) e) ≤ #S * D :=
        sum_le_card_nsmul _ _ _ fun e _ => (card_le_card fun y hy => (mem_filter.1 hy).2).trans (ho e)
      have h3 : #S • (D + 1) ≤ ∑ x ∈ S, #(S.bipartiteBelow (fun e x => x ∈ o e) x) :=
        card_nsmul_le_sum _ _ _ fun x hx => h x hx
      have := hS.card_pos
      rw [smul_eq_mul] at h3
      nlinarith
    obtain ⟨c, hc⟩ := ih _ (erase_ssubset hx)
    obtain ⟨k, hk⟩ : ∃ k, k ∉ (o x ∪ {e ∈ S | x ∈ o e}).image c := by
      by_contra! h
      have h1 := card_le_card (fun k _ => h k : (univ : Finset (Fin (2 * D + 1))) ⊆ _)
      have h2 := card_image_le (s := o x ∪ {e ∈ S | x ∈ o e}) (f := c)
      have h3 := card_union_le (o x) {e ∈ S | x ∈ o e}
      have := ho x
      simp only [card_univ, Fintype.card_fin] at h1
      omega
    simp only [mem_image, mem_union, mem_filter, not_exists, not_and] at hk
    refine ⟨Function.update c x k, fun e he e' he' hne ho' => ?_⟩
    grind [Function.update_apply]

lemma delta : ∃ δ : ℕ → ℕ → ℕ, ∀ x y i, x / 2 ^ i = y / 2 ^ i ↔ δ x y ≤ i := by
  have h : ∀ x y : ℕ, ∃ i, x / 2 ^ i = y / 2 ^ i := fun x y => ⟨x + y, by
    have := Nat.lt_two_pow_self (n := x + y)
    rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]⟩
  classical
  refine ⟨fun x y => Nat.find (h x y), fun x y i => ⟨fun q => Nat.find_min' _ q, fun hi => ?_⟩⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.find_spec (h x y)]

lemma no_fork {δ : ℕ → ℕ → ℕ} (hδ : ∀ x y i, x / 2 ^ i = y / 2 ^ i ↔ δ x y ≤ i)
    (W : ℕ → ℕ → Prop) (hW : ∀ a b c, W a b → W a c → W b c → False) (p a b c d : ℕ)
    (h1 : δ a d < δ p a ∧ W (δ p a) (δ a d)) (h2 : δ b c < δ p b ∧ W (δ p b) (δ b c))
    (h3 : δ b c < δ a b ∧ W (δ a b) (δ b c)) (h4 : δ c d < δ b c ∧ W (δ b c) (δ c d)) : False := by
  have key : ∀ x y z, δ y z < δ x y → δ x z = δ x y := by
    intro x y z h
    refine le_antisymm ((hδ _ _ _).1 (((hδ _ _ _).2 le_rfl).trans ((hδ _ _ _).2 h.le))) ?_
    by_contra! h'
    have := (hδ x y (max (δ x z) (δ y z))).1
      (((hδ _ _ _).2 (le_max_left _ _)).trans ((hδ _ _ _).2 (le_max_right _ _)).symm)
    omega
  have e1 := key _ _ _ h4.1
  have e2 := key a b d (by omega)
  have e3 := key p a b (by omega)
  rw [e2] at h1
  rw [e3] at h2
  exact hW _ _ _ h1.2 h2.2 h3.2

lemma ne_delta {δ : ℕ → ℕ → ℕ} (hδ : ∀ x y i, x / 2 ^ i = y / 2 ^ i ↔ δ x y ≤ i) {x y z : ℕ}
    (h1 : x < y) (h2 : y < z) : δ x y ≠ δ y z := by
  intro h
  rcases hi : δ x y with _ | i
  · have := (hδ x y 0).2 hi.le
    simp at this
    omega
  have a1 := (hδ x y _).2 hi.le
  have a2 := (hδ y z _).2 (h ▸ hi).le
  have a3 := mt (hδ x y i).1 (by omega)
  have a4 := mt (hδ y z i).1 (by omega)
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at a1 a2
  have a5 := Nat.div_le_div_right (c := 2 ^ i) h1.le
  have a6 := Nat.div_le_div_right (c := 2 ^ i) h2.le
  omega

lemma low {n : ℕ} (hn : 2 ≤ n) {V β : Type} [LinearOrder β] (ψ : V → β)
    (hψ : Function.Injective ψ) (f : Fin n × Bool → V) (hf : Function.Injective f)
    (s : Fin n → Fin n → V)
    (hs : ∀ i j, i ≠ j → s i j = f (j, false) ∨ s i j = f (i, true))
    (P : Prop) (hc : ∀ i j, i ≠ j →
      (ψ (f (i, false)) < ψ (s i j) ∨ ψ (f (j, true)) < ψ (s i j) ↔ P)) : P := by
  by_contra h
  have h' := fun i j q => not_or.1 (mt (hc i j q).1 h)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨⟨k, b⟩, hk⟩ := Finite.exists_min (ψ ∘ f)
  obtain ⟨m, hm⟩ := exists_ne k
  have q := fun p q (h : ψ (f p) = ψ (f q)) => hf (hψ h)
  cases b
  · have a := (h' k m hm.symm).1
    rcases hs k m hm.symm with e | e <;> rw [e] at a <;>
      have := q _ _ (le_antisymm (not_lt.1 a) (hk _)) <;> simp_all
  · have a := (h' m k hm).2
    rcases hs m k hm with e | e <;> rw [e] at a <;>
      have := q _ _ (le_antisymm (not_lt.1 a) (hk _)) <;> simp_all

lemma exists_s (n : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ (V : Type) [Finite V] (H : SimpleGraph V),
    ¬ HasGluedPair n H → ∃ (c : Sym2 V → Fin C) (s : Sym2 V → V), ∀ (f : Copy (F n) H) (k : Fin C),
      (∀ p q, (F n).Adj p q → c s(f p, f q) = k) → ∀ i j, i ≠ j →
        s s(f (i, false), f (j, true)) = f (j, false) ∨
          s s(f (i, false), f (j, true)) = f (i, true) := by
  classical
  obtain ⟨g, hg⟩ := kernel (n * 2) (n * 2)
  refine ⟨2 * (g + 3).choose 2 + 1, by omega, fun V _ H hH => ?_⟩
  have := Fintype.ofFinite V
  let A : Sym2 V → Set (Finset V) := fun e => {B | ∃ f : Copy (F n) H,
    (∃ p q, (F n).Adj p q ∧ e = s(f p, f q)) ∧ B = {x ∈ univ.image f | x ∉ e}}
  have hA : ∀ e, ∀ B ∈ A e, #B ≤ n * 2 := by
    rintro e _ ⟨f, _, rfl⟩
    exact ((card_filter_le _ _).trans card_image_le).trans (by simp)
  have hAA : ∀ e, ∀ B ∈ A e, ∀ B' ∈ A e, ∃ x ∈ B, x ∈ B' := by
    rintro _ _ ⟨f, ⟨p, q, hpq, rfl⟩, rfl⟩ _ ⟨f', ⟨p', q', hpq', he⟩, rfl⟩
    by_contra! h
    have ha : f'.toSubgraph.Adj (f p) (f q) := by
      rw [← Subgraph.mem_edgeSet, he]
      exact ⟨p', q', hpq', rfl, rfl⟩
    refine hH ⟨f, f', f p, f q, ⟨p, q, hpq, rfl, rfl⟩, ha, Set.Subset.antisymm ?_ ?_⟩
    · rintro x ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
      by_contra hx
      have hx' : f a ∉ s(f p, f q) := by simpa using hx
      exact h (f a) (by simp only [mem_filter, mem_image]; exact ⟨⟨a, mem_univ _, rfl⟩, hx'⟩)
        (by simp only [mem_filter, mem_image]; exact ⟨⟨b, mem_univ _, hb⟩, hx'⟩)
    · obtain ⟨a, b, _, h1, h2⟩ := ha
      rintro x (rfl | rfl)
      · exact ⟨⟨p, rfl⟩, ⟨a, h1⟩⟩
      · exact ⟨⟨q, rfl⟩, ⟨b, h2⟩⟩
  choose K hK hK' using fun e => hg (A e) (A e) (hA e) (hA e) (hAA e)
  obtain ⟨c, hc⟩ := dig ((g + 3).choose 2) (fun e => (K e ∪ e.toFinset).sym2) (fun e => by
    rw [card_sym2]
    have h1 := card_union_le (K e) e.toFinset
    have h2 := hK e
    have h3 := Sym2.card_toFinset e
    exact Nat.choose_le_choose 2 (by split_ifs at h3 <;> omega)) univ
  have hc' : ∀ e x y, e ≠ s(x, y) → (x ∈ K e ∨ x ∈ e) → (y ∈ K e ∨ y ∈ e) → c e ≠ c s(x, y) := by
    intro e x y h h1 h2
    refine hc e (mem_univ _) _ (mem_univ _) h (mk_mem_sym2_iff.2 ⟨?_, ?_⟩) <;>
      simpa [Sym2.mem_toFinset]
  have Z : ∀ (f : Copy (F n) H) k, (∀ p q, (F n).Adj p q → c s(f p, f q) = k) → ∀ i j, i ≠ j →
      (∀ z, f z ∈ K s(f (i, false), f (j, true)) → f z ∉ s(f (i, false), f (j, true)) →
        z = (j, false) ∨ z = (i, true)) ∧
      ¬ (f (j, false) ∈ K s(f (i, false), f (j, true)) ∧
        f (i, true) ∈ K s(f (i, false), f (j, true))) := by
    intro f k hm i j hij
    have h0 := hm (i, false) (j, true) ⟨hij, by simp⟩
    have hf : ∀ p q, f p = f q ↔ p = q := fun p q => f.injective.eq_iff
    refine ⟨fun ⟨m, b⟩ hz hz' => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · by_contra! h
      cases b
      · exact hc' _ (f (m, false)) (f (j, true)) (fun e => hz' (by rw [e]; simp)) (.inl hz)
          (.inr (Sym2.mem_mk_right _ _)) (h0.trans (hm (m, false) (j, true) ⟨by grind, by simp⟩).symm)
      · exact hc' _ (f (i, false)) (f (m, true)) (fun e => hz' (by rw [e]; simp))
          (.inr (Sym2.mem_mk_left _ _)) (.inl hz)
          (h0.trans (hm (i, false) (m, true) ⟨by grind, by simp⟩).symm)
    · refine hc' _ _ _ (fun e => ?_) (.inl h1) (.inl h2)
        (h0.trans (hm (j, false) (i, true) ⟨hij.symm, by simp⟩).symm)
      have : f (j, false) ∈ s(f (i, false), f (j, true)) := e ▸ Sym2.mem_mk_left _ _
      simp [Sym2.mem_iff, hf, hij.symm] at this
  have : ∀ e : Sym2 V, ∃ v, ∀ (f : Copy (F n) H) k, (∀ p q, (F n).Adj p q → c s(f p, f q) = k) →
      ∀ i j, i ≠ j → e = s(f (i, false), f (j, true)) → v = f (j, false) ∨ v = f (i, true) := by
    intro e
    by_cases h : ∃ (f : Copy (F n) H) (k : _) (i j : Fin n),
      (∀ p q, (F n).Adj p q → c s(f p, f q) = k) ∧ i ≠ j ∧ e = s(f (i, false), f (j, true))
    · obtain ⟨f, k, i, j, hm, hij, he⟩ := h
      have hfA : ∀ (f : Copy (F n) H) i j, i ≠ j → e = s(f (i, false), f (j, true)) →
          {x ∈ univ.image f | x ∉ e} ∈ A e := fun f i j hij he =>
        ⟨f, ⟨(i, false), (j, true), ⟨hij, by simp⟩, he⟩, rfl⟩
      obtain ⟨v, hv, hv1, -⟩ := hK' _ _ (hfA f i j hij he) _ (hfA f i j hij he)
      refine ⟨v, fun f' k' hm' i' j' hij' he' => ?_⟩
      obtain ⟨w, hw, hw1, hw2⟩ := hK' _ _ (hfA f i j hij he) _ (hfA f' i' j' hij' he')
      simp only [mem_filter, mem_image, mem_univ, true_and] at hv1 hw1 hw2
      obtain ⟨⟨a, rfl⟩, hv2⟩ := hv1
      obtain ⟨⟨b, rfl⟩, hw3⟩ := hw1
      obtain ⟨⟨d, hd⟩, -⟩ := hw2
      have z := Z f k hm i j hij
      have z' := (Z f' k' hm' i' j' hij').1 d
      rw [← he] at z
      rw [← he', hd] at z'
      have hab : a = b := by
        rcases z.1 a hv hv2 with rfl | rfl <;> rcases z.1 b hw hw3 with rfl | rfl
        · rfl
        · exact (z.2 ⟨hv, hw⟩).elim
        · exact (z.2 ⟨hw, hv⟩).elim
        · rfl
      rw [hab, ← hd]
      exact (z' hw hw3).imp (congrArg f') (congrArg f')
    · exact ⟨e.out.1, fun f k hm i j hij he => (h ⟨f, k, i, j, hm, hij, he⟩).elim⟩
  choose s hs using this
  exact ⟨c, s, fun f k hm i j hij => hs _ f k hm i j hij rfl⟩

lemma fork {α : Type} [LinearOrder α] (x y : Fin 4 → α) (T : α → α → α → Prop)
    (hT : ∀ a b c, T a b c → a < b ∧ b < c)
    (h : ∀ i j, i ≠ j → ∃ t, (t = x j ∨ t = y i) ∧ (T (x i) t (y j) ∨ T (y j) t (x i)))
    (hF : ∀ p a b c d, T p a d → T p b c → T a b c → T b c d → False) : False := by
  let u i : Bool := x i < y i
  let l i := min (x i) (y i)
  let r i := max (x i) (y i)
  let N i j := T (l i) (l j) (r j) ∧ T (l j) (r j) (r i)
  let S i j := T (l i) (r i) (l j) ∧ T (r i) (l j) (r j)
  have key : ∀ i j, i ≠ j → (u i = u j → N i j ∨ N j i) ∧ (u i ≠ u j → S i j ∨ S j i) := by
    intro i j hij
    obtain ⟨t, ht, h1⟩ := h i j hij
    obtain ⟨u, hu, h2⟩ := h j i hij.symm
    simp only [l, r, N, S]
    grind
  have F1 : ∀ i j k, N i j → N i k → N j k → False := fun i j k a b c =>
    hF _ _ _ _ _ a.1 b.1 c.1 c.2
  have F2 : ∀ i j k, S i j → S i k → N j k → False := fun i j k a b c =>
    hF _ _ _ _ _ a.2 b.2 c.1 c.2
  have hN : ∀ i j, N i j → l i < l j ∧ l j < r j ∧ r j < r i := fun i j a =>
    ⟨(hT _ _ _ a.1).1, (hT _ _ _ a.1).2, (hT _ _ _ a.2).2⟩
  have hS : ∀ i j, S i j → r i < l j := fun i j a => (hT _ _ _ a.2).1
  clear_value N S l r u
  have G1 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → u i = u j → u i = u k → False := by
    intro i j k a b c d e
    have a1 := (key i j a).1 d
    have a2 := (key i k b).1 e
    have a3 := (key j k c).1 (d.symm.trans e)
    clear key h hF hT hS F2
    grind
  have G2 : ∀ i j k m, N i j → N k m → u i ≠ u k → u i = u j → u k = u m → False := by
    intro i j k m a b c g g'
    have a1 := (key i k fun e => c (e ▸ rfl)).2 c
    have a2 := (key i m fun e => c (e ▸ g'.symm)).2 (g' ▸ c)
    have a3 := (key j k fun e => c (e ▸ g)).2 (g ▸ c)
    have := hN _ _ a
    have := hN _ _ b
    clear key h hF hT hN F1 G1
    grind
  have G3 : ∀ i j k m, i ≠ j → k ≠ m → u i = u j → u k = u m → u i ≠ u k → False := by
    intro i j k m a b g g' c
    rcases (key i j a).1 g with v | v <;> rcases (key k m b).1 g' with w | w
    · exact G2 i j k m v w c g g'
    · exact G2 i j m k v w (g' ▸ c) g g'.symm
    · exact G2 j i k m v w (g ▸ c) g.symm g'
    · exact G2 j i m k v w (g ▸ g' ▸ c) g.symm g'.symm
  have P : ∀ u : Fin 4 → Bool, (∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ u i = u j ∧ u i = u k) ∨
      ∃ i j k m, i ≠ j ∧ k ≠ m ∧ u i = u j ∧ u k = u m ∧ u i ≠ u k := by decide
  obtain ⟨i, j, k, a, b, c, d, e⟩ | ⟨i, j, k, m, a, b, c, d, e⟩ := P u
  · exact G1 i j k a b c d e
  · exact G3 i j k m a b c d e

set_option maxHeartbeats 1000000 in
theorem core (n : ℕ) (hn : 4 ≤ n) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M r : ℕ), 1 ≤ r → TriangleFreeColourable M r →
      ∀ (V : Type) [Finite V] (H : SimpleGraph V),
        ¬ HasGluedPair n H → H.Colorable (2 ^ M) → ¬ Forces n (C * r) H := by
  classical
  obtain ⟨C, hC, hs⟩ := exists_s n
  refine ⟨C * 32, by omega, fun M r hr ⟨h, hh⟩ V _ H hG ⟨φ'⟩ hF => ?_⟩
  obtain ⟨c, s, hs⟩ := hs V H hG
  obtain ⟨δ, hδ⟩ := delta
  obtain ⟨τ, hτ⟩ := exists_injective_nat V
  let φ : V → ℕ := fun v => φ' v
  have hφ : ∀ {u v}, H.Adj u v → φ u ≠ φ v := fun h e => φ'.valid h (Fin.ext e)
  have hφ2 : ∀ v, φ v < 2 ^ M := fun v => (φ' v).2
  have hq : ∀ a b : ℕ, ∃ k : Fin r, ∀ (ha : a - 1 < M) (hb : b - 1 < M), a - 1 ≠ b - 1 →
      (h.labelGraph k).Adj ⟨a - 1, ha⟩ ⟨b - 1, hb⟩ := by
    intro a b
    by_cases hab : ∃ (_ : a - 1 < M) (_ : b - 1 < M), a - 1 ≠ b - 1
    · obtain ⟨ha, hb, hne⟩ := hab
      exact ⟨h ⟨s(⟨a - 1, ha⟩, ⟨b - 1, hb⟩), by simpa using hne⟩, fun _ _ _ =>
        (EdgeLabeling.labelGraph_adj _ _).2 ⟨_, rfl⟩⟩
    · exact ⟨⟨0, hr⟩, fun ha hb hne => (hab ⟨ha, hb, hne⟩).elim⟩
  choose q hq using hq
  let ψ : Bool × Bool → V → ℤ ×ₗ ℤ := fun b v =>
    toLex (if b.1 then (φ v : ℤ) else -φ v, if b.2 then (τ v : ℤ) else -τ v)
  have hψ : ∀ b, Function.Injective (ψ b) := by
    intro b u v e
    have := congrArg (fun p => (ofLex p).2) e
    apply hτ
    simp only [ψ, ofLex_toLex] at this
    split_ifs at this <;> omega
  let D : ℕ → ℕ → ℕ → Bool × Fin r := fun a t b =>
    if a < b then (decide (δ t b < δ a t), q (δ a t) (δ t b))
    else (decide (δ t a < δ b t), q (δ b t) (δ t a))
  have hD : ∀ a t b, a ≠ b → D a t b = D b t a := by
    intro a t b hab
    rcases lt_or_gt_of_ne hab with h | h <;> simp [D, h, h.not_gt]
  let col : H.EdgeLabeling (Fin C × (Bool × Bool → Bool) × Bool × Fin r) := EdgeLabeling.mk
    (fun u v _ => (c s(u, v), fun b => decide (ψ b u < ψ b (s s(u, v)) ∨ ψ b v < ψ b (s s(u, v))),
      D (φ u) (φ (s s(u, v))) (φ v)))
    (fun u v e => by
      rw [Sym2.eq_swap (a := v) (b := u)]
      exact Prod.ext rfl (Prod.ext (funext fun b => decide_eq_decide.2 or_comm)
        (hD _ _ _ (hφ e).symm)))
  let ε := Fintype.equivFinOfCardEq
    (show Fintype.card (Fin C × (Bool × Bool → Bool) × Bool × Fin r) = C * 32 * r by simp; ring)
  obtain ⟨k, ⟨f'⟩⟩ := hF (col.compRight ε)
  obtain ⟨⟨k1, kb, sg, kq⟩, hw⟩ := ε.surjective k
  have hf : ∀ p p', (F n).Adj p p' → H.Adj (f' p) (f' p') ∧ (c s(f' p, f' p'),
      (fun b => decide (ψ b (f' p) < ψ b (s s(f' p, f' p')) ∨ ψ b (f' p') < ψ b (s s(f' p, f' p')))),
      D (φ (f' p)) (φ (s s(f' p, f' p'))) (φ (f' p'))) = (k1, kb, sg, kq) := by
    intro p p' h
    obtain ⟨h1, h2⟩ := (EdgeLabeling.labelGraph_adj _ _).1 (f'.toHom.map_adj h)
    exact ⟨h1, ε.injective (h2.trans hw.symm)⟩
  simp only [Prod.mk.injEq] at hf
  let f : Copy (F n) H := ⟨⟨f', fun h => (hf _ _ h).1⟩, f'.injective⟩
  have hs' := hs f k1 fun p p' h => (hf p p' h).2.1
  let S : Fin n → Fin n → V := fun i j => s s(f (i, false), f (j, true))
  have hij := fun (i j : Fin n) (h : i ≠ j) => hf (i, false) (j, true) ⟨h, by simp⟩
  have hb : ∀ b i j, i ≠ j →
      (ψ b (f (i, false)) < ψ b (S i j) ∨ ψ b (f (j, true)) < ψ b (S i j) ↔ kb b = true) := by
    intro b i j h
    rw [← congrFun (hij i j h).2.2.1 b, decide_eq_true_iff]
    rfl
  have mid : ∀ i j, i ≠ j → φ (f (i, false)) < φ (S i j) ∧ φ (S i j) < φ (f (j, true)) ∨
      φ (f (j, true)) < φ (S i j) ∧ φ (S i j) < φ (f (i, false)) := by
    intro i j h
    have h0 : φ (f (i, false)) ≠ φ (f (j, true)) := hφ (hij i j h).1
    have h1 := fun b => (hb b i j h).2 (low (by omega) (ψ b) (hψ b) f f.injective S hs' _ (hb b))
    have a1 := h1 (true, true)
    have a2 := h1 (true, false)
    have a3 := h1 (false, true)
    have a4 := h1 (false, false)
    simp only [ψ, Prod.Lex.toLex_lt_toLex, ite_true, Bool.false_eq_true, ite_false] at a1 a2 a3 a4
    omega
  have hsymm : ∀ a b, δ a b = δ b a := fun a b =>
    le_antisymm ((hδ _ _ _).1 ((hδ _ _ _).2 le_rfl).symm) ((hδ _ _ _).1 ((hδ _ _ _).2 le_rfl).symm)
  have hδ0 : ∀ a b, a ≠ b → a < 2 ^ M → b < 2 ^ M → 1 ≤ δ a b ∧ δ a b ≤ M := by
    intro a b h h1 h2
    refine ⟨?_, (hδ a b M).1 (by rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2])⟩
    by_contra! h'
    exact h (by simpa using (hδ a b 0).2 (by omega))
  let W : ℕ → ℕ → Prop := fun a b => ∃ (ha : a - 1 < M) (hb : b - 1 < M),
    (h.labelGraph kq).Adj ⟨a - 1, ha⟩ ⟨b - 1, hb⟩
  let T : ℕ → ℕ → ℕ → Prop := fun a b c => δ b c < δ a b ∧ W (δ a b) (δ b c)
  have hT : ∀ p a b c d, T p a d → T p b c → T a b c → T b c d → False := no_fork hδ W
    fun a b c ⟨_, _, h1⟩ ⟨_, _, h2⟩ ⟨_, _, h3⟩ => hh kq _ (is3Clique_triple_iff.2 ⟨h1, h2, h3⟩)
  have main : ∀ a t b, a < t → t < b → b < 2 ^ M → D a t b = (sg, kq) →
      cond sg (T a t b) (T b t a) := by
    intro a t b h1 h2 h3 h4
    have e := ne_delta hδ h1 h2
    have e1 := hδ0 a t h1.ne (by omega) (by omega)
    have e2 := hδ0 t b h2.ne (by omega) (by omega)
    simp only [D, h1.trans h2, ite_true, Prod.mk.injEq] at h4
    have w := hq (δ a t) (δ t b) (by omega) (by omega) (by omega)
    rw [h4.2] at w
    cases sg
    · have := of_decide_eq_false h4.1
      simp only [T, Bool.cond_false, hsymm b t, hsymm t a]
      exact ⟨by omega, _, _, w.symm⟩
    · exact ⟨of_decide_eq_true h4.1, _, _, w⟩
  let ι : Fin 4 → Fin n := Fin.castLE hn
  have hι : ∀ {i j}, i ≠ j → ι i ≠ ι j := fun h e => h (Fin.castLE_injective hn e)
  let x : Fin 4 → ℕ := fun i => φ (f (ι i, false))
  let y : Fin 4 → ℕ := fun i => φ (f (ι i, true))
  let t : Fin 4 → Fin 4 → ℕ := fun i j => φ (S (ι i) (ι j))
  have hS : ∀ i j, i ≠ j → t i j = x j ∨ t i j = y i := fun i j h =>
    (hs' _ _ (hι h)).imp (congrArg φ) (congrArg φ)
  have G : ∀ i j, i ≠ j →
      (x i < t i j ∧ t i j < y j) ∧ cond sg (T (x i) (t i j) (y j)) (T (y j) (t i j) (x i)) ∨
      (y j < t i j ∧ t i j < x i) ∧ cond sg (T (y j) (t i j) (x i)) (T (x i) (t i j) (y j)) :=
    fun i j h =>
      have a := (hij _ _ (hι h)).2.2.2
      (mid _ _ (hι h)).imp (fun m => ⟨m, main _ _ _ m.1 m.2 (hφ2 _) a⟩)
        fun m => ⟨m, main _ _ _ m.1 m.2 (hφ2 _) ((hD _ _ _ (m.1.trans m.2).ne).trans a)⟩
  cases sg
  · exact fork (α := ℕᵒᵈ) x y (fun (a b c : ℕ) => (c < b ∧ b < a) ∧ T a b c)
      (fun _ _ _ h => h.1.symm) (fun i j h => ⟨t i j, hS i j h, (G i j h).symm⟩)
      fun p a b c d h1 h2 h3 h4 => hT p a b c d h1.2 h2.2 h3.2 h4.2
  · exact fork x y (fun a b c => (a < b ∧ b < c) ∧ T a b c)
      (fun _ _ _ h => h.1) (fun i j h => ⟨t i j, hS i j h, G i j h⟩)
      fun p a b c d h1 h2 h3 h4 => hT p a b c d h1.2 h2.2 h3.2 h4.2

lemma Forces.mono {V : Type} {n R R' : ℕ} (hn : 2 ≤ n) {H : SimpleGraph V} (h : R ≤ R')
    (hF : Forces n R' H) : Forces n R H := by
  intro c
  obtain ⟨k, ⟨f⟩⟩ := hF (c.compRight (Fin.castLE h))
  have hf := fun {p q} (h : (F n).Adj p q) =>
    (EdgeLabeling.labelGraph_adj _ _).1 (f.toHom.map_adj h)
  obtain ⟨h1, h2⟩ := hf (p := (⟨0, by omega⟩, false)) (q := (⟨1, by omega⟩, true)) (by simp [F])
  refine ⟨c ⟨s(_, _), h1⟩, ⟨⟨⟨f, fun {p q} e => ?_⟩, f.injective⟩⟩⟩
  obtain ⟨h3, h4⟩ := hf e
  exact (EdgeLabeling.labelGraph_adj _ _).2 ⟨h3, Fin.castLE_injective h (h4.trans h2.symm)⟩

lemma growth {c : ℝ} (hc : 0 < c) : ∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
    2 * Real.exp (r * Real.log r / 6) ≤ (c * (r : ℝ) ^ ((1 : ℝ) / 3) / Real.log r) ^ r := by
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).def
    (half_pos hc)).natCast_atTop
  obtain ⟨r₀, h₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨max r₀ 2, le_max_right _ _, fun r hr => ?_⟩
  have h1 := h₀ r (le_trans (le_max_left _ _) hr)
  have h2 : (2 : ℝ) ≤ r := by exact_mod_cast (le_max_right _ _).trans hr
  have hl : 0 < Real.log r := Real.log_pos (by linarith)
  have hp : 0 < (r : ℝ) ^ ((1 : ℝ) / 6) := by positivity
  rw [Real.norm_of_nonneg hl.le, Real.norm_of_nonneg hp.le] at h1
  have h3 : (r : ℝ) ^ ((1 : ℝ) / 3) = (r : ℝ) ^ ((1 : ℝ) / 6) * (r : ℝ) ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have h4 : 2 * (r : ℝ) ^ ((1 : ℝ) / 6) ≤ c * (r : ℝ) ^ ((1 : ℝ) / 3) / Real.log r := by
    rw [le_div_iff₀ hl, h3]
    nlinarith
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h4 r)
  rw [mul_pow]
  refine mul_le_mul (le_self_pow₀ (by norm_num) (by rintro rfl; norm_num at h2)) (le_of_eq ?_)
    (Real.exp_pos _).le (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Real.rpow_def_of_pos (by linarith)]
  congr 1
  ring

theorem lower
    (openai : ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r →
      (c * (r : ℝ) ^ ((1 : ℝ) / 3) / Real.log r) ^ r ≤ (triangleRamsey r : ℝ))
    (n : ℕ) (hn : 4 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      ∀ (V : Type) [Finite V] (H : SimpleGraph V),
        ¬ HasGluedPair n H → Forces n R H →
          ∀ k : ℕ, H.Colorable k →
            (2 : ℝ) ^ ((2 : ℝ) ^ (c * R * Real.log R)) ≤ (k : ℝ) := by
  obtain ⟨c, hc, hT⟩ := openai
  obtain ⟨C, hC, hcore⟩ := core n hn
  obtain ⟨r₀, h₀, hr₀⟩ := growth hc
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  refine ⟨1 / (24 * C), by positivity, C * (r₀ + 2 * C), fun R hR V _ H hG hF k hk => ?_⟩
  have hr : r₀ + 2 * C ≤ R / C := (Nat.le_div_iff_mul_le hC).2 (by linarith)
  have hR1 : C * (R / C) ≤ R := Nat.mul_div_le R C
  have hR2 : R < C * (R / C) + C := by
    have := Nat.div_add_mod R C
    have := Nat.mod_lt R hC
    omega
  generalize R / C = r at *
  have h2 : (2 : ℝ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
  have hrC : (2 * C : ℝ) ≤ r := by exact_mod_cast (by omega : 2 * C ≤ r)
  have hl : 0 < Real.log r := Real.log_pos (by linarith)
  have hRr : (R : ℝ) ≤ 2 * C * r := by
    have : (R : ℝ) < C * r + C := by exact_mod_cast hR2
    nlinarith
  have hR0 : (0 : ℝ) < R := by
    have : (C * r : ℝ) ≤ R := by exact_mod_cast hR1
    nlinarith
  have hlR : Real.log R ≤ 2 * Real.log r := by
    rw [← Real.log_rpow (by linarith), Real.rpow_two]
    exact Real.log_le_log hR0 (by nlinarith)
  have hexp : (1 / (24 * C) : ℝ) * R * Real.log R ≤ r * Real.log r / 6 := by
    have : (R : ℝ) * Real.log R ≤ 2 * C * r * (2 * Real.log r) := by gcongr
    rw [mul_assoc, one_div, inv_mul_le_iff₀ (by positivity)]
    linarith
  have hX : (2 : ℝ) ^ (1 / (24 * C) * R * Real.log R : ℝ) ≤ Real.exp (r * Real.log r / 6) := by
    rw [Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.2 ?_
    have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have : 0 ≤ r * Real.log r / 6 := by positivity
    nlinarith [Real.log_pos one_lt_two]
  have hX1 : 1 ≤ Real.exp (r * Real.log r / 6) := Real.one_le_exp (by positivity)
  have hM := (hr₀ r (by omega)).trans (hT r (by omega))
  obtain ⟨M, hMr⟩ : ∃ M, triangleRamsey r = M + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => by rw [h] at hM; norm_num at hM; linarith
  rw [hMr] at hM
  push_cast at hM
  have hTF : TriangleFreeColourable M r := by
    by_contra h
    have : triangleRamsey r ≤ M := Nat.sInf_le h
    omega
  by_contra! hlt
  refine hcore M r (by omega) hTF V H hG (hk.mono ?_) (hF.mono (by omega) hR1)
  have : (k : ℝ) < 2 ^ M := hlt.trans_le (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
  exact_mod_cast this.le

end Erdos596Five
