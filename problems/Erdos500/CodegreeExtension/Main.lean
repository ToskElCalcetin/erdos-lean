import Mathlib

open Finset

namespace Erdos500.CodegreeExtension

variable {n : ℕ}

def codegree (G : Finset (Finset (Fin n))) (T : Finset (Fin n)) : ℕ :=
  #{e ∈ G | T ⊆ e}

noncomputable def minCodegree (r : ℕ) (G : Finset (Finset (Fin n))) : ℕ :=
  sInf {d | ∃ T : Finset (Fin n), #T = r - 1 ∧ codegree G T = d}

def InCompleteCopy (r : ℕ) (G : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  ∃ K : Finset (Fin n), #K = r + 1 ∧ A ⊆ K ∧ ∀ e ⊆ K, #e = r → e ∈ G

def missing (G : Finset (Finset (Fin n))) (T : Finset (Fin n)) : Finset (Fin n) :=
  {w ∈ Tᶜ | insert w T ∉ G}

lemma mem_missing {G : Finset (Finset (Fin n))} {T : Finset (Fin n)} {w : Fin n} :
    w ∈ missing G T ↔ w ∉ T ∧ insert w T ∉ G := by
  simp [missing]

lemma codegree_eq {r : ℕ} {G : Finset (Finset (Fin n))} (hG : ∀ e ∈ G, #e = r)
    {T : Finset (Fin n)} (hT : #T + 1 = r) :
    codegree G T = #{w ∈ Tᶜ | insert w T ∈ G} := by
  symm
  apply card_bij (fun w _ => insert w T)
  · intro w hw
    rw [mem_filter] at hw ⊢
    exact ⟨hw.2, subset_insert _ _⟩
  · intro a ha b _ hab
    rw [mem_filter, mem_compl] at ha
    have : a ∈ insert b T := hab ▸ mem_insert_self a T
    exact (mem_insert.1 this).resolve_right ha.1
  · intro e he
    rw [mem_filter] at he
    obtain ⟨w, hw, h⟩ := exists_eq_insert_iff.2 ⟨he.2, hT.trans (hG e he.1).symm⟩
    exact ⟨w, by rw [mem_filter, mem_compl]; exact ⟨hw, h ▸ he.1⟩, h⟩

lemma codegree_add_missing {r : ℕ} {G : Finset (Finset (Fin n))} (hG : ∀ e ∈ G, #e = r)
    {T : Finset (Fin n)} (hT : #T + 1 = r) : codegree G T + #(missing G T) + #T = n := by
  have h := card_filter_add_card_filter_not (s := Tᶜ) (fun w => insert w T ∈ G)
  have h2 := card_compl_add_card T
  rw [Fintype.card_fin] at h2
  rw [codegree_eq hG hT, missing]
  omega

lemma missing_add_min {r : ℕ} {G : Finset (Finset (Fin n))} (hG : ∀ e ∈ G, #e = r)
    {T : Finset (Fin n)} (hT : #T + 1 = r) : minCodegree r G + #(missing G T) + #T ≤ n := by
  have h := codegree_add_missing hG hT
  have h2 : minCodegree r G ≤ codegree G T := Nat.sInf_le ⟨T, by omega, rfl⟩
  omega

lemma le_minCodegree {r D : ℕ} (hr : 1 ≤ r) (hn : r ≤ n) {G : Finset (Finset (Fin n))}
    (hG : ∀ e ∈ G, #e = r) (h : ∀ T : Finset (Fin n), #T + 1 = r → #(missing G T) ≤ D) :
    n + 1 ≤ minCodegree r G + D + r := by
  have hne : {d | ∃ T : Finset (Fin n), #T = r - 1 ∧ codegree G T = d}.Nonempty := by
    obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := r - 1)
      (by rw [card_univ, Fintype.card_fin]; omega)
    exact ⟨_, T, hT, rfl⟩
  obtain ⟨T, hT, h1⟩ := Nat.sInf_mem hne
  have h2 := codegree_add_missing hG (T := T) (by omega)
  have h3 := h T (by omega)
  rw [minCodegree]
  omega

lemma missing_le_one {G : Finset (Finset (Fin n))} {T F : Finset (Fin n)}
    (h : ∀ w ∈ missing G T, insert w T = F) : #(missing G T) ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  have : a ∈ insert b T := by rw [h b hb, ← h a ha]; exact mem_insert_self a T
  exact (mem_insert.1 this).resolve_right (mem_missing.1 ha).1

lemma eq_erase {f K : Finset (Fin n)} (h : f ⊆ K) (hc : #f + 1 = #K) :
    ∃ y ∈ K, f = K.erase y := by
  obtain ⟨y, hy, rfl⟩ := exists_eq_insert_iff.2 ⟨h, hc⟩
  exact ⟨y, mem_insert_self _ _, (erase_insert hy).symm⟩

lemma exists_missing {r : ℕ} {G : Finset (Finset (Fin n))} {e : Finset (Fin n)} (he : e ∈ G)
    (hr : #e = r) (hK : ¬ InCompleteCopy r G e) {w : Fin n} (hw : w ∉ e) :
    ∃ x ∈ e, w ∈ missing G (e.erase x) := by
  by_contra! h
  refine hK ⟨insert w e, by rw [card_insert_of_notMem hw, hr], subset_insert _ _, ?_⟩
  intro f hf hfr
  obtain ⟨y, hy, rfl⟩ := eq_erase hf (by rw [card_insert_of_notMem hw, hr, hfr])
  by_cases hyw : y = w
  · rw [hyw, erase_insert hw]
    exact he
  · have hye := (mem_insert.1 hy).resolve_left hyw
    have h1 := h y hye
    rw [mem_missing, not_and_not_right] at h1
    rw [erase_insert_of_ne (Ne.symm hyw)]
    exact h1 fun h2 => hw (mem_of_mem_erase h2)

lemma edge_upper {r : ℕ} (hr : 2 ≤ r) {G : Finset (Finset (Fin n))} (hG : ∀ e ∈ G, #e = r)
    {e : Finset (Fin n)} (he : e ∈ G) (hK : ¬ InCompleteCopy r G e) :
    minCodegree r G + (n - 1) / r + r ≤ n + 1 := by
  have her := hG e he
  have h1 : ∀ x ∈ e, minCodegree r G + #(missing G (e.erase x)) + (r - 1) ≤ n := by
    intro x hx
    have h := missing_add_min hG (T := e.erase x) (by rw [card_erase_of_mem hx]; omega)
    rwa [card_erase_of_mem hx, her] at h
  have h2 : #eᶜ ≤ #e * (n - (r - 1) - minCodegree r G) := by
    refine (card_le_card (t := e.biUnion fun x => missing G (e.erase x)) ?_).trans
      (card_biUnion_le_card_mul _ _ _ fun x hx => by have := h1 x hx; omega)
    intro w hw
    obtain ⟨x, hx, h⟩ := exists_missing he her hK (mem_compl.1 hw)
    exact mem_biUnion.2 ⟨x, hx, h⟩
  have h3 := card_compl_add_card e
  rw [Fintype.card_fin] at h3
  obtain ⟨x, hx⟩ : e.Nonempty := card_pos.1 (by omega)
  have h4 := h1 x hx
  have h5 : (n - 1) / r < n - (r - 1) - minCodegree r G + 1 := by
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_succ]
    rw [her] at h2
    omega
  omega

lemma value_eq {r : ℕ} (hr : 2 ≤ r) (hn : r + 1 ≤ n) :
    (r - 1) * n / r + 2 - r + (n - 1) / r + r = n + 1 ∧ 1 ≤ (n - 1) / r ∧
      1 ≤ (r - 1) * n / r + 2 - r := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 := Nat.div_add_mod m (s + 1)
  have h2 := Nat.mod_lt m (Nat.succ_pos s)
  have h3 : 1 ≤ m / (s + 1) := (Nat.one_le_div_iff (Nat.succ_pos s)).2 (by omega)
  set q := m / (s + 1)
  set p := m % (s + 1)
  have h4 : q + s ≤ (s + 1) * q := by nlinarith
  have h5 : s * (m + 1) / (s + 1) = m - q := by
    apply Nat.div_eq_of_lt_le
    · obtain ⟨u, hu⟩ : ∃ u, m = q + u := ⟨m - q, by omega⟩
      have : m - q = u := by omega
      rw [this]
      nlinarith
    · obtain ⟨u, hu⟩ : ∃ u, m = q + u := ⟨m - q, by omega⟩
      have : m - q = u := by omega
      rw [this]
      nlinarith
  rw [h5]
  have h6 : 2 * q ≤ (s + 1) * q := Nat.mul_le_mul_right _ (by omega)
  omega

lemma exists_map {α β : Type} [Nonempty β] {s : Finset α} {t : Finset β} (h : #s ≤ #t) :
    ∃ f : α → β, (∀ a ∈ s, f a ∈ t) ∧ ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b := by
  obtain ⟨f, h1, h2⟩ := (finite_toSet s).exists_injOn_of_encard_le (t := (t : Set β))
    (by rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast h)
  exact ⟨f, fun a ha => h1 ha, fun a ha b hb hab => h2 ha hb hab⟩

lemma fiber_le {A : Type} (s : Finset A) (f : A → ℕ) (hf : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b)
    {D : ℕ} (hD : 1 ≤ D) (i : ℕ) : #{b ∈ s | f b / D = i} ≤ D := by
  have h : #{b ∈ s | f b / D = i} ≤ #(Ico (i * D) (i * D + D)) := by
    apply card_le_card_of_injOn f
    · intro b hb
      have hb := (mem_filter.1 hb).2
      have h1 := Nat.div_add_mod (f b) D
      have h2 := Nat.mod_lt (f b) hD
      rw [hb, mul_comm] at h1
      exact mem_coe.2 (mem_Ico.2 (by omega))
    · intro a ha b hb hab
      exact hf a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 hab
  rwa [Nat.card_Ico, Nat.add_sub_cancel_left] at h

lemma edge_lower {r : ℕ} (hr : 2 ≤ r) (hn : r + 1 ≤ n) :
    ∃ G : Finset (Finset (Fin n)), (∀ e ∈ G, #e = r) ∧
      n + 1 ≤ minCodegree r G + (n - 1) / r + r ∧ ∃ e ∈ G, ¬ InCompleteCopy r G e := by
  obtain ⟨-, hD, -⟩ := value_eq hr hn
  set D := (n - 1) / r with hDdef
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e, -, he⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := r)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have hec := card_compl_add_card e
  rw [Fintype.card_fin] at hec
  have hsize : #eᶜ ≤ r * D := by
    have h1 := Nat.div_add_mod (n - 1) r
    have h2 := Nat.mod_lt (n - 1) (show 0 < r by omega)
    rw [← hDdef] at h1
    omega
  obtain ⟨f, hf1, hf2⟩ := exists_map (s := eᶜ) (t := range (r * D)) (by rwa [card_range])
  obtain ⟨φ, hφ1, hφ2⟩ := exists_map (s := range r) (t := e) (by rw [card_range, he])
  have hlt : ∀ w ∉ e, f w / D ∈ range r := fun w hw =>
    mem_range.2 (Nat.div_lt_of_lt_mul (mul_comm r D ▸ mem_range.1 (hf1 w (mem_compl.2 hw))))
  obtain ⟨c, hc⟩ : ∃ c : Fin n → Fin n, ∀ w, c w = φ (f w / D) := ⟨_, fun _ => rfl⟩
  have hce : ∀ w ∉ e, c w ∈ e := fun w hw => by rw [hc]; exact hφ1 _ (hlt w hw)
  have hcD : ∀ x, #{w ∈ eᶜ | c w = x} ≤ D := by
    intro x
    rcases eq_empty_or_nonempty {w ∈ eᶜ | c w = x} with h | ⟨w, hw⟩
    · rw [h, card_empty]; omega
    · refine (card_le_card ?_).trans (fiber_le eᶜ f hf2 hD (f w / D))
      intro u hu
      rw [mem_filter, mem_compl] at hu hw ⊢
      refine ⟨hu.1, hφ2 _ (hlt u hu.1) _ (hlt w hw.1) ?_⟩
      rw [← hc, ← hc, hu.2, hw.2]
  set G : Finset (Finset (Fin n)) :=
    {g ∈ powersetCard r univ | ∀ w ∉ e, g ≠ insert w (e.erase (c w))} with hGdef
  have hG : ∀ g ∈ G, #g = r := fun g hg => (mem_powersetCard.1 (mem_filter.1 hg).1).2
  have hbad : ∀ g : Finset (Fin n), #g = r → g ∉ G → ∃ w ∉ e, g = insert w (e.erase (c w)) := by
    intro g hg hgG
    by_contra! h
    exact hgG (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hg⟩, h⟩)
  refine ⟨G, hG, le_minCodegree (by omega) (by omega) hG ?_, e, ?_, ?_⟩
  · intro T hT
    have key : ∀ v ∈ missing G T, ∃ w ∉ e, insert v T = insert w (e.erase (c w)) := by
      intro v hv
      rw [mem_missing] at hv
      exact hbad _ (by rw [card_insert_of_notMem hv.1, hT]) hv.2
    by_cases hTe : T ⊆ e
    · obtain ⟨x, hx, rfl⟩ := eq_erase hTe (by rw [hT, he])
      refine (card_le_card ?_).trans (hcD x)
      intro v hv
      obtain ⟨w, hw, h⟩ := key v hv
      have hwv : w = v := by
        have : w ∈ insert v (e.erase x) := h ▸ mem_insert_self _ _
        exact (mem_insert.1 this).resolve_right fun h2 => hw (mem_of_mem_erase h2)
      subst hwv
      rw [mem_filter, mem_compl]
      refine ⟨hw, ?_⟩
      by_contra hne
      have : x ∈ insert w (e.erase x) :=
        h ▸ mem_insert_of_mem (mem_erase.2 ⟨fun h2 => hne h2.symm, hx⟩)
      rcases mem_insert.1 this with h2 | h2
      · exact hw (h2 ▸ hx)
      · exact (mem_erase.1 h2).1 rfl
    · obtain ⟨u, huT, hue⟩ := not_subset.1 hTe
      refine (missing_le_one (F := insert u (e.erase (c u))) ?_).trans hD
      intro v hv
      obtain ⟨w, hw, h⟩ := key v hv
      have : u ∈ insert w (e.erase (c w)) := h ▸ mem_insert_of_mem huT
      have huw : u = w := (mem_insert.1 this).resolve_right fun h2 => hue (mem_of_mem_erase h2)
      rw [h, huw]
  · refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, he⟩, fun w hw h => hw ?_⟩
    rw [h]
    exact mem_insert_self _ _
  · rintro ⟨K, hK, heK, h⟩
    obtain ⟨w, hwK, hwe⟩ := exists_mem_notMem_of_card_lt_card (s := e) (t := K) (by omega)
    have h1 := h (insert w (e.erase (c w)))
      (insert_subset hwK ((erase_subset _ _).trans heK)) (by
        rw [card_insert_of_notMem fun h2 => hwe (mem_of_mem_erase h2),
          card_erase_of_mem (hce w hwe)]
        omega)
    exact (mem_filter.1 h1).2 w hwe rfl

lemma set_lower {r D : ℕ} (hr : 2 ≤ r) (hn : r + 1 ≤ n) (hD : 1 ≤ D) {S N : Finset (Fin n)}
    (hS : #S + 1 = r) (hSN : Disjoint S N) (hN : n + 1 = #N + D + r) (c : Fin n → Fin n → Fin n)
    (hc : ∀ a b, c a b = c b a) (hcS : ∀ a ∈ N, ∀ b ∈ N, b ≠ a → c a b ∈ S)
    (hcD : ∀ a ∈ N, ∀ x ∈ S, #{b ∈ N | b ≠ a ∧ c a b = x} ≤ D) :
    ∃ G : Finset (Finset (Fin n)), (∀ e ∈ G, #e = r) ∧ n + 1 ≤ minCodegree r G + D + r ∧
      ¬ InCompleteCopy r G S := by
  have hNS : ∀ a ∈ N, a ∉ S := fun a ha h => disjoint_left.1 hSN h ha
  set G : Finset (Finset (Fin n)) :=
    {g ∈ powersetCard r univ | (∀ w ∉ S ∪ N, g ≠ insert w S) ∧
      ∀ a ∈ N, ∀ b ∈ N, b ≠ a → g ≠ insert a (insert b (S.erase (c a b)))} with hGdef
  have hG : ∀ g ∈ G, #g = r := fun g hg => (mem_powersetCard.1 (mem_filter.1 hg).1).2
  have hbad : ∀ g : Finset (Fin n), #g = r → g ∉ G → (∃ w, w ∉ S ∧ w ∉ N ∧ g = insert w S) ∨
      ∃ a ∈ N, ∃ b ∈ N, b ≠ a ∧ g = insert a (insert b (S.erase (c a b))) := by
    intro g hg hgG
    by_contra! h
    refine hgG (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hg⟩, ?_, h.2⟩)
    intro w hw
    rw [mem_union, not_or] at hw
    exact h.1 w hw.1 hw.2
  refine ⟨G, hG, le_minCodegree (by omega) (by omega) hG ?_, ?_⟩
  · intro T hT
    have key : ∀ v ∈ missing G T, (∃ w, w ∉ S ∧ w ∉ N ∧ insert v T = insert w S) ∨
        ∃ a ∈ N, ∃ b ∈ N, b ≠ a ∧ insert v T = insert a (insert b (S.erase (c a b))) := by
      intro v hv
      rw [mem_missing] at hv
      exact hbad _ (by rw [card_insert_of_notMem hv.1, hT]) hv.2
    have two : ∀ z ∈ T, z ∉ S → ∀ v ∈ missing G T, (z ∉ N ∧ insert v T = insert z S) ∨
        ∃ b ∈ N, z ∈ N ∧ b ≠ z ∧ insert v T = insert z (insert b (S.erase (c z b))) := by
      intro z hzT hzS v hv
      have hz : z ∈ insert v T := mem_insert_of_mem hzT
      rcases key v hv with ⟨w, hwS, hwN, h⟩ | ⟨a, ha, b, hb, hab, h⟩
      · have : z = w := (mem_insert.1 (h ▸ hz)).resolve_right hzS
        subst this
        exact Or.inl ⟨hwN, h⟩
      · rcases mem_insert.1 (h ▸ hz) with h1 | h1
        · subst h1
          exact Or.inr ⟨b, hb, ha, hab, h⟩
        · have h2 : z = b := (mem_insert.1 h1).resolve_right fun h3 => hzS (mem_of_mem_erase h3)
          subst h2
          exact Or.inr ⟨a, ha, hb, hab.symm, by rw [h, hc, insert_comm]⟩
    by_cases hTS : T ⊆ S
    · have hTS' : T = S := eq_of_subset_of_card_le hTS (by omega)
      subst hTS'
      have hsub : missing G T ⊆ (T ∪ N)ᶜ := by
        intro v hv
        have hvT := (mem_missing.1 hv).1
        rw [mem_compl, mem_union, not_or]
        refine ⟨hvT, ?_⟩
        rcases key v hv with ⟨w, hwS, hwN, h⟩ | ⟨a, ha, b, hb, hab, h⟩
        · have : w = v := (mem_insert.1 (h ▸ mem_insert_self w T : w ∈ insert v T)).resolve_right hwS
          exact this ▸ hwN
        · have h1 : c a b ∈ insert a (insert b (T.erase (c a b))) :=
            h ▸ mem_insert_of_mem (hcS a ha b hb hab)
          rcases mem_insert.1 h1 with h2 | h2
          · exact absurd (h2 ▸ hcS a ha b hb hab) (hNS a ha)
          · rcases mem_insert.1 h2 with h3 | h3
            · exact absurd (h3 ▸ hcS a ha b hb hab) (hNS b hb)
            · exact absurd rfl (mem_erase.1 h3).1
      have h1 := card_le_card hsub
      have h2 := card_compl_add_card (T ∪ N)
      rw [Fintype.card_fin, card_union_of_disjoint hSN] at h2
      omega
    · obtain ⟨z, hzT, hzS⟩ := not_subset.1 hTS
      by_cases hzN : z ∈ N
      swap
      · refine (missing_le_one (F := insert z S) ?_).trans hD
        intro v hv
        rcases two z hzT hzS v hv with ⟨-, h⟩ | ⟨b, -, h, -⟩
        · exact h
        · exact absurd h hzN
      by_cases hone : ∃ y ∈ T, y ∉ S ∧ y ≠ z
      · obtain ⟨y, hyT, hyS, hyz⟩ := hone
        refine (missing_le_one (F := insert z (insert y (S.erase (c z y)))) ?_).trans hD
        intro v hv
        rcases two z hzT hzS v hv with ⟨h, -⟩ | ⟨b, hb, -, hbz, h⟩
        · exact absurd hzN h
        · have h1 : y ∈ insert v T := mem_insert_of_mem hyT
          rw [h] at h1
          have h2 := (mem_insert.1 h1).resolve_left hyz
          have h3 : y = b := (mem_insert.1 h2).resolve_right fun h4 => hyS (mem_of_mem_erase h4)
          rw [h, h3]
      · push Not at hone
        have hsub : T.erase z ⊆ S := by
          intro y hy
          rw [mem_erase] at hy
          by_contra hyS
          exact hy.1 (hone y hy.2 hyS)
        have hpos : 1 ≤ #T := card_pos.2 ⟨z, hzT⟩
        obtain ⟨x, hx, hTx⟩ := eq_erase hsub (by rw [card_erase_of_mem hzT]; omega)
        have hxT : x ∉ T := by
          intro h
          have : x ∈ T.erase z := mem_erase.2 ⟨fun h2 => hzS (h2 ▸ hx), h⟩
          rw [hTx] at this
          exact (mem_erase.1 this).1 rfl
        refine (card_le_card ?_).trans (hcD z hzN x hx)
        intro v hv
        have hvT := (mem_missing.1 hv).1
        rcases two z hzT hzS v hv with ⟨h, -⟩ | ⟨b, hb, -, hbz, h⟩
        · exact absurd hzN h
        · have hbS := hNS b hb
          have h1 : b ∈ insert v T := by
            rw [h]
            exact mem_insert_of_mem (mem_insert_self _ _)
          have hbv : b = v := by
            refine (mem_insert.1 h1).resolve_right fun h2 => hbS (hsub (mem_erase.2 ⟨hbz, h2⟩))
          subst hbv
          refine mem_filter.2 ⟨hb, hbz, ?_⟩
          by_contra hne
          have h2 : x ∈ insert b T := by
            rw [h]
            exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.2 ⟨fun h3 => hne h3.symm, hx⟩))
          rcases mem_insert.1 h2 with h3 | h3
          · exact hbS (h3 ▸ hx)
          · exact hxT h3
  · rintro ⟨K, hK, hSK, h⟩
    have hins : ∀ w ∈ K, w ∉ S → insert w S ∈ G := fun w hw hwS =>
      h _ (insert_subset hw hSK) (by rw [card_insert_of_notMem hwS, hS])
    have hin : ∀ w ∈ K, w ∉ S → w ∈ N := by
      intro w hw hwS
      by_contra hwN
      exact (mem_filter.1 (hins w hw hwS)).2.1 w (by rw [mem_union]; tauto) rfl
    obtain ⟨a, haK, haS⟩ := exists_mem_notMem_of_card_lt_card (s := S) (t := K) (by omega)
    obtain ⟨b, hbK, hb⟩ := exists_mem_notMem_of_card_lt_card (s := insert a S) (t := K)
      (by rw [card_insert_of_notMem haS]; omega)
    rw [mem_insert, not_or] at hb
    have haN := hin a haK haS
    have hbN := hin b hbK hb.2
    have hx := hcS a haN b hbN hb.1
    refine (mem_filter.1 (h (insert a (insert b (S.erase (c a b)))) ?_ ?_)).2.2
      a haN b hbN hb.1 rfl
    · exact insert_subset haK (insert_subset hbK ((erase_subset _ _).trans hSK))
    · rw [card_insert_of_notMem, card_insert_of_notMem, card_erase_of_mem hx]
      · have : 1 ≤ #S := card_pos.2 ⟨_, hx⟩
        omega
      · exact fun h2 => hb.2 (mem_of_mem_erase h2)
      · rw [mem_insert, not_or]
        exact ⟨Ne.symm hb.1, fun h2 => haS (mem_of_mem_erase h2)⟩

lemma exists_colouring {k t D : ℕ} (hD : 1 ≤ D)
    (h : t ≤ k * D ∨ t = k * D + 1 ∧ (Even t ∨ Even D)) :
    ∃ κ : ℕ → ℕ → ℕ, (∀ a b, κ a b = κ b a) ∧
      (∀ a ∈ range t, ∀ b ∈ range t, b ≠ a → κ a b < k) ∧
      ∀ a ∈ range t, ∀ i, #{b ∈ range t | b ≠ a ∧ κ a b = i} ≤ D := by
  have main : ∀ f : ℕ → ℕ → ℕ, (∀ a b, f a b = f b a) →
      (∀ a ∈ range t, ∀ b ∈ range t, b ≠ a → f a b < k * D) →
      (∀ a ∈ range t, ∀ b ∈ (range t).erase a, ∀ b' ∈ (range t).erase a,
        f a b = f a b' → b = b') →
      ∃ κ : ℕ → ℕ → ℕ, (∀ a b, κ a b = κ b a) ∧
        (∀ a ∈ range t, ∀ b ∈ range t, b ≠ a → κ a b < k) ∧
        ∀ a ∈ range t, ∀ i, #{b ∈ range t | b ≠ a ∧ κ a b = i} ≤ D := by
    intro f h1 h2 h3
    refine ⟨fun a b => f a b / D, fun a b => congrArg (· / D) (h1 a b), fun a ha b hb hab =>
      Nat.div_lt_of_lt_mul (mul_comm k D ▸ h2 a ha b hb hab), fun a ha i => ?_⟩
    refine (card_le_card ?_).trans (fiber_le _ (f a) (h3 a ha) hD i)
    intro b hb
    rw [mem_filter] at hb ⊢
    exact ⟨mem_erase.2 ⟨hb.2.1, hb.1⟩, hb.2.2⟩
  have cancel : ∀ m a b b' : ℕ, b < m → b' < m → (a + b) % m = (a + b') % m → b = b' :=
    fun m a b b' hb hb' hab =>
      (Nat.ModEq.add_left_cancel' a (show a + b ≡ a + b' [MOD m] from hab)).eq_of_lt_of_lt hb hb'
  rcases h with h | ⟨h, h2 | h2⟩
  · refine main (fun a b => (a + b) % t) (fun a b => by rw [add_comm]) ?_ ?_
    · intro a ha b _ _
      rw [mem_range] at ha
      exact (Nat.mod_lt _ (by omega)).trans_le h
    · intro a _ b hb b' hb' hab
      exact cancel t a b b' (mem_range.1 (mem_of_mem_erase hb))
        (mem_range.1 (mem_of_mem_erase hb')) hab
  · obtain ⟨m, hm⟩ : ∃ m, m = k * D := ⟨_, rfl⟩
    rw [← hm] at h main
    have hodd : m % 2 = 1 := by
      obtain ⟨u, hu⟩ := h2
      omega
    have hdouble : ∀ b b' : ℕ, b < m → b' < m → (b + b) % m = (b' + b') % m → b = b' := by
      intro b b' hb hb' hab
      have h3 : 2 * b ≡ 2 * b' [MOD m] := by
        rw [two_mul, two_mul]
        exact hab
      exact (Nat.ModEq.cancel_left_of_coprime
        ((Nat.coprime_comm.1 (Nat.coprime_two_left.2 (Nat.odd_iff.2 hodd)))) h3).eq_of_lt_of_lt
          hb hb'
    refine main (fun a b => if a = m then (b + b) % m else if b = m then (a + a) % m else
      (a + b) % m) ?_ ?_ ?_
    · intro a b
      by_cases h3 : a = m <;> by_cases h4 : b = m <;> simp [h3, h4, add_comm]
    · intro a _ b _ _
      have := fun x => Nat.mod_lt x (show 0 < m by omega)
      split_ifs <;> exact this _
    · intro a ha b hb b' hb' hab
      rw [mem_erase, mem_range] at hb hb'
      rw [mem_range] at ha
      split_ifs at hab with h3 h4 h5 h5
      · exact hdouble b b' (by omega) (by omega) hab
      · omega
      · exact absurd (cancel m a a b' (by omega) (by omega) hab).symm hb'.1
      · exact absurd (cancel m a b a (by omega) (by omega) hab) hb.1
      · exact cancel m a b b' (by omega) (by omega) hab
  · obtain ⟨j, hj⟩ := h2
    obtain ⟨m, hm⟩ : ∃ m, m = k * j := ⟨_, rfl⟩
    have ht : t = 2 * m + 1 := by rw [h, hj, hm]; ring
    refine ⟨fun a b => (min ((a - b) + (b - a)) (t - ((a - b) + (b - a))) - 1) / j,
      fun a b => by simp only [add_comm (a - b)], ?_, ?_⟩
    · intro a ha b hb hab
      rw [mem_range] at ha hb
      apply Nat.div_lt_of_lt_mul
      rw [mul_comm, ← hm]
      omega
    · intro a ha i
      rw [mem_range] at ha
      have hcard : #(Ico (i * j + 1) (i * j + 1 + j) ∪ Ico (t - (i * j + j)) (t - i * j)) ≤ D := by
        refine (card_union_le _ _).trans ?_
        rw [Nat.card_Ico, Nat.card_Ico]
        omega
      refine le_trans ?_ hcard
      apply card_le_card_of_injOn fun b => if a ≤ b then b - a else b + t - a
      · intro b hb
        rw [mem_coe, mem_filter, mem_range] at hb
        obtain ⟨hb, hba, hi⟩ := hb
        have h1 := Nat.div_add_mod (min ((a - b) + (b - a)) (t - ((a - b) + (b - a))) - 1) j
        have h2 := Nat.mod_lt (min ((a - b) + (b - a)) (t - ((a - b) + (b - a))) - 1)
          (show 0 < j by omega)
        replace hi : (min ((a - b) + (b - a)) (t - ((a - b) + (b - a))) - 1) / j = i := hi
        rw [hi, mul_comm] at h1
        rw [mem_coe, mem_union, mem_Ico, mem_Ico]
        dsimp only
        split_ifs <;> omega
      · intro b hb b' hb' hab
        rw [mem_coe, mem_filter, mem_range] at hb hb'
        dsimp only at hab
        split_ifs at hab <;> omega

lemma exists_set_graph {r t D : ℕ} (hr : 2 ≤ r) (hn : r + 1 ≤ n) (hD : 1 ≤ D)
    (ht : n + 1 = t + D + r)
    (h : t ≤ (r - 1) * D ∨ t = (r - 1) * D + 1 ∧ (Even t ∨ Even D)) :
    ∃ G : Finset (Finset (Fin n)), (∀ e ∈ G, #e = r) ∧ n + 1 ≤ minCodegree r G + D + r ∧
      ∃ S : Finset (Fin n), #S = r - 1 ∧ ¬ InCompleteCopy r G S := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨κ, h1, h2, h3⟩ := exists_colouring hD h
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := r - 1)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have hSc := card_compl_add_card S
  rw [Fintype.card_fin] at hSc
  obtain ⟨N, hNS, hN⟩ := exists_subset_card_eq (s := Sᶜ) (n := t) (by omega)
  obtain ⟨g, hg1, hg2⟩ := exists_map (s := N) (t := range t) (by rw [card_range, hN])
  obtain ⟨φ, hφ1, hφ2⟩ := exists_map (s := range (r - 1)) (t := S) (by rw [card_range, hS])
  have hκ : ∀ a ∈ N, ∀ b ∈ N, b ≠ a → κ (g a) (g b) ∈ range (r - 1) := fun a ha b hb hab =>
    mem_range.2 (h2 _ (hg1 a ha) _ (hg1 b hb) fun h4 => hab (hg2 b hb a ha h4))
  have hcD : ∀ a ∈ N, ∀ x ∈ S, #{b ∈ N | b ≠ a ∧ φ (κ (g a) (g b)) = x} ≤ D := by
    intro a ha x _
    rcases eq_empty_or_nonempty {b ∈ N | b ≠ a ∧ φ (κ (g a) (g b)) = x} with h4 | ⟨b₀, hb₀⟩
    · rw [h4, card_empty]; omega
    · refine le_trans ?_ (h3 (g a) (hg1 a ha) (κ (g a) (g b₀)))
      rw [mem_filter] at hb₀
      apply card_le_card_of_injOn g
      · intro b hb
        rw [mem_coe, mem_filter] at hb ⊢
        exact ⟨hg1 b hb.1, fun h5 => hb.2.1 (hg2 b hb.1 a ha h5),
          hφ2 _ (hκ a ha b hb.1 hb.2.1) _ (hκ a ha b₀ hb₀.1 hb₀.2.1) (hb.2.2.trans hb₀.2.2.symm)⟩
      · intro b hb b' hb' hab
        exact hg2 b (mem_filter.1 hb).1 b' (mem_filter.1 hb').1 hab
  obtain ⟨G, hG1, hG2, hG3⟩ := set_lower hr hn hD (S := S) (N := N) (by omega)
    (disjoint_left.2 fun x hx hxN => mem_compl.1 (hNS hxN) hx) (by omega)
    (fun a b => φ (κ (g a) (g b))) (fun a b => by rw [h1])
    (fun a ha b hb hab => hφ1 _ (hκ a ha b hb hab)) hcD
  exact ⟨G, hG1, hG2, S, hS, hG3⟩

lemma set_upper {r : ℕ} (hr : 2 ≤ r) (hn : r + 1 ≤ n) {G : Finset (Finset (Fin n))}
    (hG : ∀ e ∈ G, #e = r) {S : Finset (Fin n)} (hS : #S = r - 1)
    (hK : ¬ InCompleteCopy r G S) : minCodegree r G + (n - 1) / r + r ≤ n + 1 := by
  rcases Nat.eq_zero_or_pos (minCodegree r G) with h0 | h0
  · have := value_eq hr hn
    omega
  · have h1 : minCodegree r G ≤ codegree G S := Nat.sInf_le ⟨S, hS, rfl⟩
    obtain ⟨e, he⟩ : {e ∈ G | S ⊆ e}.Nonempty := card_pos.1 (h0.trans_le h1)
    rw [mem_filter] at he
    exact edge_upper hr hG he.1 fun ⟨K, h2, h3, h4⟩ => hK ⟨K, h2, he.2.trans h3, h4⟩

lemma set_upper_odd {r : ℕ} (hr : 2 ≤ r) (hn : r + 1 ≤ n) (hodd : Odd r) (hdvd : 2 * r ∣ n)
    {G : Finset (Finset (Fin n))} (hG : ∀ e ∈ G, #e = r) {S : Finset (Fin n)}
    (hS : #S = r - 1) (hK : ¬ InCompleteCopy r G S) :
    minCodegree r G + (n - 1) / r + r ≤ n := by
  classical
  by_contra hlt
  have hup := set_upper hr hn hG hS hK
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨j, hj⟩ := hdvd
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, mul_zero] at hj
      omega
    · omega⟩
  have hD : (n - 1) / r = 2 * i + 1 := by
    have : n - 1 = r * (2 * i + 1) + (r - 1) := by
      have : n = r * (2 * i + 1) + r := by rw [hj]; ring
      omega
    rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  rw [hD] at hlt hup
  have hδ : minCodegree r G = 2 * k * (2 * i + 1) + 1 := by
    have : n = 2 * k * (2 * i + 1) + 2 * k + 2 * i + 2 := by rw [hj, hk]; ring
    omega
  have hmin := codegree_add_missing hG (T := S) (by omega)
  have hmin2 := missing_add_min hG (T := S) (by omega)
  have hcod := codegree_eq hG (T := S) (by omega)
  set N : Finset (Fin n) := {w ∈ Sᶜ | insert w S ∈ G} with hNdef
  have hN : ∀ z ∈ N, z ∉ S ∧ insert z S ∈ G := fun z hz => by
    rwa [hNdef, mem_filter, mem_compl] at hz
  set M : Fin n → Fin n → Finset (Fin n) := fun z x =>
    {b ∈ N | b ≠ z ∧ insert b (insert z (S.erase x)) ∉ G} with hMdef
  have hM : ∀ z ∈ N, ∀ x ∈ S, #(M z x) ≤ 2 * i + 1 := by
    intro z hz x hx
    have hT : #(insert z (S.erase x)) = r - 1 := by
      rw [card_insert_of_notMem fun h => (hN z hz).1 (mem_of_mem_erase h), card_erase_of_mem hx]
      omega
    have h1 := missing_add_min hG (T := insert z (S.erase x)) (by omega)
    have h2 : #(M z x) ≤ #(missing G (insert z (S.erase x))) := by
      apply card_le_card
      intro b hb
      rw [hMdef, mem_filter] at hb
      rw [mem_missing, mem_insert, not_or]
      exact ⟨⟨hb.2.1, fun h => (hN b hb.1).1 (mem_of_mem_erase h)⟩, hb.2.2⟩
    omega
  have hcover : ∀ z ∈ N, #N ≤ 1 + ∑ x ∈ S, #(M z x) := by
    intro z hz
    have h1 : N.erase z ⊆ S.biUnion (M z) := by
      intro b hb
      rw [mem_erase] at hb
      by_contra hcon
      simp only [mem_biUnion, not_exists, not_and, hMdef, mem_filter, not_not] at hcon
      have hbS := (hN b hb.2).1
      have hzS := (hN z hz).1
      have hbz : b ∉ insert z S := by
        rw [mem_insert, not_or]
        exact ⟨hb.1, hbS⟩
      have hcard : #(insert b (insert z S)) = r + 1 := by
        rw [card_insert_of_notMem hbz, card_insert_of_notMem hzS]
        omega
      refine hK ⟨insert b (insert z S), hcard,
        (subset_insert _ _).trans (subset_insert _ _), ?_⟩
      intro f hf hfr
      obtain ⟨y, hy, rfl⟩ := eq_erase hf (by rw [hcard, hfr])
      by_cases hyb : y = b
      · rw [hyb, erase_insert hbz]
        exact (hN z hz).2
      · have hy2 := (mem_insert.1 hy).resolve_left hyb
        rw [erase_insert_of_ne (Ne.symm hyb)]
        by_cases hyz : y = z
        · rw [hyz, erase_insert hzS]
          exact (hN b hb.2).2
        · rw [erase_insert_of_ne (Ne.symm hyz)]
          exact hcon y ((mem_insert.1 hy2).resolve_left hyz) hb.2 hb.1
    have h2 := (card_le_card h1).trans card_biUnion_le
    rw [card_erase_of_mem hz] at h2
    omega
  obtain ⟨x, hx⟩ : S.Nonempty := card_pos.1 (by omega)
  have hrest : ∀ z ∈ N, ∑ y ∈ S, #(M z y) ≤ #(M z x) + (2 * k - 1) * (2 * i + 1) := by
    intro z hz
    rw [← add_sum_erase S (fun y => #(M z y)) hx]
    refine Nat.add_le_add_left ?_ _
    have := sum_le_card_nsmul (S.erase x) (fun y => #(M z y)) (2 * i + 1)
      fun y hy => hM z hz y (mem_of_mem_erase hy)
    rwa [card_erase_of_mem hx, smul_eq_mul, hS, show r - 1 - 1 = 2 * k - 1 by omega] at this
  have hsplit : 2 * k * (2 * i + 1) = (2 * k - 1) * (2 * i + 1) + (2 * i + 1) := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have hpos : 1 ≤ #N := by omega
  have hdeg : ∀ z ∈ N, #(M z x) = 2 * i + 1 := by
    intro z hz
    have h1 := hM z hz x hx
    have h2 := hcover z hz
    have h3 := hrest z hz
    omega
  have hNcard : #N = 2 * k * (2 * i + 1) + 1 := by
    obtain ⟨z, hz⟩ := card_pos.1 hpos
    have h1 := hdeg z hz
    have h2 := hcover z hz
    have h3 := hrest z hz
    omega
  let H : SimpleGraph (Fin n) :=
    { Adj := fun a b => a ∈ N ∧ b ∈ M a x
      symm := ⟨by
        rintro a b ⟨ha, hb⟩
        rw [hMdef, mem_filter] at hb
        exact ⟨hb.1, by
          rw [hMdef, mem_filter, insert_comm]
          exact ⟨ha, hb.2.1.symm, hb.2.2⟩⟩⟩
      loopless := ⟨by
        rintro a ⟨-, ha⟩
        rw [hMdef, mem_filter] at ha
        exact ha.2.1 rfl⟩ }
  have hH : ∀ z, H.degree z = if z ∈ N then 2 * i + 1 else 0 := by
    intro z
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with hz
    · rw [← hdeg z hz]
      congr 1
      ext b
      rw [SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro b hb
      rw [SimpleGraph.mem_neighborFinset] at hb
      exact hz hb.1
  have heven := H.even_card_odd_degree_vertices
  have hfin : ({v | Odd (H.degree v)} : Finset (Fin n)) = N := by
    ext z
    rw [mem_filter, hH]
    by_cases hz : z ∈ N
    · simp [hz]
    · simp [hz]
  rw [hfin, hNcard] at heven
  obtain ⟨u, hu⟩ := heven
  have : 2 * k * (2 * i + 1) = 2 * (k * (2 * i + 1)) := by ring
  omega

theorem codegree_extension_thresholds (r n : ℕ) (hr : 2 ≤ r) (hn : r + 1 ≤ n) :
    IsGreatest {d | ∃ G : Finset (Finset (Fin n)), (∀ e ∈ G, #e = r) ∧ minCodegree r G = d ∧
        ∃ e ∈ G, ¬ InCompleteCopy r G e}
      ((r - 1) * n / r + 2 - r) ∧
    IsGreatest {d | ∃ G : Finset (Finset (Fin n)), (∀ e ∈ G, #e = r) ∧ minCodegree r G = d ∧
        ∃ S : Finset (Fin n), #S = r - 1 ∧ ¬ InCompleteCopy r G S}
      (if Odd r ∧ 2 * r ∣ n then (r - 1) * n / r + 1 - r else (r - 1) * n / r + 2 - r) := by
  obtain ⟨hv, hD, hE⟩ := value_eq hr hn
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨G, h1, h2, e, he, h3⟩ := edge_lower hr hn
    have h4 := edge_upper hr h1 he h3
    exact ⟨G, h1, by omega, e, he, h3⟩
  · rintro d ⟨G, h1, rfl, e, he, h3⟩
    have h4 := edge_upper hr h1 he h3
    omega
  · have hdm := Nat.div_add_mod (n - 1) r
    have hml := Nat.mod_lt (n - 1) (show 0 < r by omega)
    set D := (n - 1) / r with hDdef
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [Nat.succ_mul] at hdm
    rw [Nat.add_sub_cancel] at hv hE ⊢
    split_ifs with h
    · obtain ⟨G, h1, h2, S, hS, h3⟩ := exists_set_graph (t := s * n / (s + 1) + 1 - (s + 1))
        (D := D + 1) hr hn (by omega) (by omega) (Or.inl (by
          rw [Nat.add_sub_cancel, Nat.mul_succ]
          omega))
      have h4 := set_upper_odd hr hn h.1 h.2 h1 hS h3
      exact ⟨G, h1, by omega, S, hS, h3⟩
    · obtain ⟨G, h1, h2, S, hS, h3⟩ := exists_set_graph (t := s * n / (s + 1) + 2 - (s + 1))
        (D := D) hr hn hD (by omega) (by
          rw [Nat.add_sub_cancel]
          rcases Nat.lt_or_ge ((n - 1) % (s + 1)) s with hρ | hρ
          · left
            omega
          · right
            refine ⟨by omega, ?_⟩
            rcases Nat.even_or_odd D with h5 | h5
            · exact Or.inr h5
            · left
              have hs : Odd s := by
                by_contra hs
                rw [Nat.not_odd_iff_even] at hs
                obtain ⟨u, hu⟩ := h5
                refine h ⟨hs.add_one, u + 1, ?_⟩
                have : 2 * (s + 1) * (u + 1) = s * D + D + (s + 1) := by rw [hu]; ring
                omega
              have h6 : Even (s * D + 1) := (hs.mul h5).add_one
              have h7 : s * n / (s + 1) + 2 - (s + 1) = s * D + 1 := by omega
              rwa [h7])
      have h4 := set_upper hr hn h1 hS h3
      exact ⟨G, h1, by omega, S, hS, h3⟩
  · rintro d ⟨G, h1, rfl, S, hS, h3⟩
    split_ifs with h
    · have h4 := set_upper_odd hr hn h.1 h.2 h1 hS h3
      omega
    · have h4 := set_upper hr hn h1 hS h3
      omega

theorem tetrahedron_extension_thresholds (n : ℕ) (hn : 4 ≤ n) :
    IsGreatest {d | ∃ G : Finset (Finset (Fin n)), (∀ e ∈ G, #e = 3) ∧ minCodegree 3 G = d ∧
        ∃ e ∈ G, ¬ InCompleteCopy 3 G e}
      ((2 * n - 3) / 3) ∧
    IsGreatest {d | ∃ G : Finset (Finset (Fin n)), (∀ e ∈ G, #e = 3) ∧ minCodegree 3 G = d ∧
        ∃ S : Finset (Fin n), #S = 2 ∧ ¬ InCompleteCopy 3 G S}
      (if 6 ∣ n then (2 * n - 6) / 3 else (2 * n - 3) / 3) := by
  have h := codegree_extension_thresholds 3 n (by norm_num) hn
  have h1 : (3 - 1) * n / 3 + 2 - 3 = (2 * n - 3) / 3 := by omega
  have h2 : (3 - 1) * n / 3 + 1 - 3 = (2 * n - 6) / 3 := by omega
  have h3 : (Odd 3 ∧ 2 * 3 ∣ n) ↔ 6 ∣ n := ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩
  rw [h1, h2] at h
  simp only [h3] at h
  exact h

end Erdos500.CodegreeExtension
