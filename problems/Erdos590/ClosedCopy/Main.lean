import Mathlib

namespace Erdos590.ClosedCopy

open Filter

noncomputable def U : Ultrafilter ℕ := hyperfilter ℕ

noncomputable def W : ℕ → Ultrafilter (List ℕ)
  | 0 => pure []
  | n + 1 => U.bind fun a => (W n).map (a :: ·)

noncomputable def E (s : List ℕ) (c : ℕ) : Ultrafilter (List ℕ) :=
  (W (c - s.length)).map (s ++ ·)

theorem W_zero {p : List ℕ → Prop} : (∀ᶠ u in W 0, p u) ↔ p [] := by
  simp [W]

theorem W_succ {n : ℕ} {p : List ℕ → Prop} : (∀ᶠ u in W (n + 1), p u) ↔
      ∀ᶠ a in U, ∀ᶠ u in W n, p (a :: u) := by
  rw [W]
  exact Iff.rfl

theorem W_add {m n : ℕ} {p : List ℕ → Prop} : (∀ᶠ u in W (m + n), p u) ↔
      ∀ᶠ u in W m, ∀ᶠ v in W n, p (u ++ v) := by
  induction m generalizing p with
  | zero => simp [W_zero]
  | succ m ih =>
    rw [show m + 1 + n = m + n + 1 by omega, W_succ, W_succ]
    simp only [ih, List.cons_append]

theorem W_len (n : ℕ) : ∀ᶠ u : List ℕ in W n, u.length = n := by
  induction n with
  | zero => simp [W_zero]
  | succ n ih =>
    rw [W_succ]
    exact Eventually.of_forall fun a => ih.mono fun u hu => by simp [hu]

theorem W_big (n b : ℕ) : ∀ᶠ u : List ℕ in W n, u.Pairwise (· < ·) ∧ ∀ x ∈ u, b < x := by
  induction n generalizing b with
  | zero => simp [W_zero]
  | succ n ih =>
    rw [W_succ]
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop b)] with a ha
    filter_upwards [ih a] with u hu
    exact ⟨List.pairwise_cons.2 ⟨hu.2, hu.1⟩,
      List.forall_mem_cons.2 ⟨ha, fun x hx => ha.trans (hu.2 x hx)⟩⟩

theorem W_sub {k : ℕ} {p : List ℕ → Prop} (h : ∀ᶠ u in W k, p u) (n : ℕ) :
    ∀ᶠ A in W n, ∀ L, L.Sublist A → L.length = k → p L := by
  induction n generalizing k p with
  | zero =>
    rw [W_zero]
    intro L hL hk
    obtain rfl := List.sublist_nil.1 hL
    obtain rfl : k = 0 := by simpa using hk.symm
    exact W_zero.1 h
  | succ n ih =>
    rw [W_succ]
    have h1 := ih h
    cases k with
    | zero =>
      refine Eventually.of_forall fun a => Eventually.of_forall fun A L _ hk => ?_
      obtain rfl := List.length_eq_zero_iff.1 hk
      exact W_zero.1 h
    | succ k =>
      filter_upwards [W_succ.1 h] with a ha
      filter_upwards [h1, ih ha] with A hA hA' L hL hk
      cases hL with
      | cons _ h' => exact hA L h' hk
      | cons_cons _ h' => exact hA' _ h' (by simpa using hk)

theorem E_iff {s : List ℕ} {c : ℕ} {p : List ℕ → Prop} : (∀ᶠ x in E s c, p x) ↔
      ∀ᶠ u in W (c - s.length), p (s ++ u) := Iff.rfl

theorem E_triv {s : List ℕ} {c : ℕ} {p : List ℕ → Prop} (h : c ≤ s.length) :
    (∀ᶠ x in E s c, p x) ↔ p s := by
  rw [E_iff, Nat.sub_eq_zero_of_le h, W_zero, List.append_nil]

theorem E_len (s : List ℕ) (c : ℕ) : ∀ᶠ x : List ℕ in E s c, x.length = max s.length c := by
  rw [E_iff]
  filter_upwards [W_len (c - s.length)] with u hu
  rw [List.length_append, hu]
  omega

theorem E_max {s : List ℕ} {c c' : ℕ} {p : List ℕ → Prop} : (∀ᶠ x in E s (max c c'), p x) ↔
      ∀ᶠ x in E s c, ∀ᶠ z in E x c', p z := by
  rw [E_iff, E_iff,
    show max c c' - s.length = (c - s.length) + (c' - (s.length + (c - s.length))) by omega, W_add]
  refine eventually_congr ?_
  filter_upwards [W_len (c - s.length)] with u hu
  rw [E_iff, List.length_append, hu]
  simp only [List.append_assoc]

theorem E_merge {s : List ℕ} {c c' : ℕ} {p : List ℕ → Prop} (h : c ≤ c') : (∀ᶠ x in E s c', p x) ↔
      ∀ᶠ x in E s c, ∀ᶠ z in E x c', p z := by
  rw [← E_max, max_eq_right h]

def Run (Φ : List ℕ → List ℕ → Prop) : List (Bool × ℕ) → List ℕ → List ℕ → Prop
  | [], x, y => Φ x y
  | (true, c) :: w, x, y => ∀ᶠ z in E x c, Run Φ w z y
  | (false, c) :: w, x, y => ∀ᶠ z in E y c, Run Φ w x z

theorem Run_not {Φ : List ℕ → List ℕ → Prop} (w : List (Bool × ℕ)) (x y : List ℕ) :
    Run (fun x y => ¬ Φ x y) w x y ↔ ¬ Run Φ w x y := by
  induction w generalizing x y with
  | nil => exact Iff.rfl
  | cons a w ih =>
    rcases a with ⟨_ | _, c⟩ <;> simp only [Run, ih, Ultrafilter.eventually_not]

theorem Run_mono {Φ Ψ : List ℕ → List ℕ → Prop} (h : ∀ x y, Φ x y → Ψ x y)
    (w : List (Bool × ℕ)) (x y : List ℕ) (hw : Run Φ w x y) : Run Ψ w x y := by
  induction w generalizing x y with
  | nil => exact h _ _ hw
  | cons a w ih =>
    rcases a with ⟨_ | _, c⟩ <;> exact Eventually.mono hw fun z hz => ih _ _ hz

theorem Run_and {Φ Ψ : List ℕ → List ℕ → Prop} (w : List (Bool × ℕ)) (x y : List ℕ)
    (h : Run Φ w x y) (h' : Run Ψ w x y) : Run (fun x y => Φ x y ∧ Ψ x y) w x y := by
  induction w generalizing x y with
  | nil => exact ⟨h, h'⟩
  | cons a w ih =>
    rcases a with ⟨_ | _, c⟩ <;>
      exact Eventually.mp h (Eventually.mono h' fun z hz' hz => ih _ _ hz hz')

theorem Run_ex {Φ : List ℕ → List ℕ → Prop} (w : List (Bool × ℕ)) (x y : List ℕ)
    (h : Run Φ w x y) : ∃ x' y', Φ x' y' := by
  induction w generalizing x y with
  | nil => exact ⟨_, _, h⟩
  | cons a w ih =>
    rcases a with ⟨_ | _, c⟩ <;>
    · obtain ⟨z, hz⟩ := Eventually.exists h
      exact ih _ _ hz

theorem Run_append {Φ : List ℕ → List ℕ → Prop} (w w' : List (Bool × ℕ)) (x y : List ℕ) :
    Run Φ (w ++ w') x y ↔ Run (Run Φ w') w x y := by
  induction w generalizing x y with
  | nil => exact Iff.rfl
  | cons a w ih =>
    rcases a with ⟨_ | _, c⟩ <;> simp only [List.cons_append, Run, ih]

def flip2 (w : List (Bool × ℕ)) : List (Bool × ℕ) := w.map fun a => (!a.1, a.2)

theorem Run_flip {Φ : List ℕ → List ℕ → Prop} (w : List (Bool × ℕ)) (x y : List ℕ) :
    Run Φ (flip2 w) x y ↔ Run (fun x y => Φ y x) w y x := by
  induction w generalizing x y with
  | nil => exact Iff.rfl
  | cons a w ih =>
    rcases a with ⟨_ | _, c⟩ <;> exact eventually_congr (Eventually.of_forall fun z => ih _ _)

def top (p : Bool) : List (Bool × ℕ) → ℕ
  | [] => 0
  | a :: w => if a.1 = p then max a.2 (top p w) else top p w

theorem Run_fst {Ψ : List ℕ → Prop} (w : List (Bool × ℕ)) (x y : List ℕ) :
    Run (fun x _ => Ψ x) w x y ↔ ∀ᶠ z in E x (top true w), Ψ z := by
  induction w generalizing x y with
  | nil => exact (E_triv (s := x) (p := Ψ) (Nat.zero_le _)).symm
  | cons a w ih =>
    rcases a with ⟨_ | _, c⟩
    · simp [Run, top, ih]
    · simp [Run, top, ih, E_max]

theorem Run_snd {Ψ : List ℕ → Prop} (w : List (Bool × ℕ)) (x y : List ℕ) :
    Run (fun _ y => Ψ y) w x y ↔ ∀ᶠ z in E y (top false w), Ψ z := by
  induction w generalizing x y with
  | nil => exact (E_triv (s := y) (p := Ψ) (Nat.zero_le _)).symm
  | cons a w ih =>
    rcases a with ⟨_ | _, c⟩
    · simp [Run, top, ih, E_max]
    · simp [Run, top, ih]

theorem Run_still {Φ : List ℕ → List ℕ → Prop} (w : List (Bool × ℕ)) (x y : List ℕ)
    (hx : top true w ≤ x.length) :
    Run Φ w x y ↔ ∀ᶠ z in E y (top false w), Φ x z := by
  induction w generalizing y with
  | nil => exact (E_triv (s := y) (p := fun z => Φ x z) (Nat.zero_le _)).symm
  | cons a w ih =>
    rcases a with ⟨_ | _, c⟩
    · simp only [top, Bool.false_eq_true, ite_false, ite_true] at hx ⊢
      simp only [Run, ih _ hx, E_max]
    · simp only [top, ite_true, Bool.true_eq_false, ite_false, max_le_iff] at hx ⊢
      rw [Run, E_triv hx.1, ih _ hx.2]

theorem top_mem {p : Bool} {c : ℕ} {w : List (Bool × ℕ)} (h : (p, c) ∈ w) : c ≤ top p w := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp [top]
    · have := ih h
      rw [top]
      split_ifs <;> omega

theorem top_cases (p : Bool) (w : List (Bool × ℕ)) : top p w = 0 ∨ (p, top p w) ∈ w := by
  induction w with
  | nil => exact Or.inl rfl
  | cons a w ih =>
    rcases a with ⟨q, c⟩
    by_cases hq : q = p
    · subst hq
      rcases le_total c (top q w) with h | h
      · rw [top, ite_eq_left rfl, max_eq_right h]
        exact ih.imp id fun h => List.mem_cons_of_mem _ h
      · rw [top, ite_eq_left rfl, max_eq_left h]
        exact Or.inr List.mem_cons_self
    · rw [top, ite_eq_right hq]
      exact ih.imp id fun h => List.mem_cons_of_mem _ h

theorem Run_all {ι : Type} {Φ : ι → List ℕ → List ℕ → Prop} (S : Finset ι)
    (w : List (Bool × ℕ)) (x y : List ℕ) (h : ∀ i ∈ S, Run (Φ i) w x y) :
    Run (fun x y => ∀ i ∈ S, Φ i x y) w x y := by
  induction w generalizing x y with
  | nil => exact h
  | cons a w ih =>
    rcases a with ⟨_ | _, c⟩ <;> exact ((eventually_all_finset S).2 h).mono fun z hz => ih _ _ hz

theorem top_le {p : Bool} {b : ℕ} {w : List (Bool × ℕ)} (h : ∀ c, (p, c) ∈ w → c ≤ b) :
    top p w ≤ b := by
  rcases top_cases p w with h0 | h0
  · omega
  · exact h _ h0

def ap (w : List (Bool × ℕ)) (f : ℕ → ℕ) : List (Bool × ℕ) := w.map fun a => (a.1, f a.2)

theorem mem_ap {w : List (Bool × ℕ)} {f : ℕ → ℕ} {p : Bool} {c : ℕ} :
    (p, c) ∈ ap w f ↔ ∃ i, (p, i) ∈ w ∧ f i = c := by
  cases p <;> simp [ap]

theorem top_congr {p : Bool} {w : List (Bool × ℕ)} {f f' : ℕ → ℕ}
    (h : ∀ i, (p, i) ∈ w → f i = f' i) : top p (ap w f) = top p (ap w f') := by
  apply le_antisymm <;> refine top_le fun c hc => ?_
  · obtain ⟨i, hi, rfl⟩ := mem_ap.1 hc
    exact top_mem (mem_ap.2 ⟨i, hi, (h i hi).symm⟩)
  · obtain ⟨i, hi, rfl⟩ := mem_ap.1 hc
    exact top_mem (mem_ap.2 ⟨i, hi, h i hi⟩)

theorem chain {B : List ℕ → List ℕ → Prop} (hs : ∀ x y, B x y → B y x) (F : Finset ℕ)
    (e c M : ℕ → ℕ) (w : ℕ → List (Bool × ℕ)) (m Ns : ℕ)
    (he : ∀ i j, i ≤ j → j ≤ m → e i ≤ e j)
    (h1 : ∀ j < m, e j ≤ c j) (h2 : ∀ j < m, max (c j) (top true (w j)) ≤ e (j + 1))
    (h3 : ∀ j < m, max (max (c j) (top false (w j))) (M j) ∈ F)
    (hN : Ns ∈ F) (hN' : e m ≤ Ns) (k : ℕ) :
    ∀ j, j + k = m → ∀ (t : List ℕ) (Q : List ℕ → Prop), t.length ≤ e j →
      (∀ i ∈ Finset.range m, j ≤ i → ∀ N ∈ F, e (i + 1) ≤ N → ∀ᶠ u in E t (c i),
          Run (fun x y => ∀ᶠ x' in E x N, ∀ᶠ z in E y (M i), B x' z) (w i) u u) →
      (∀ N ∈ F, e j ≤ N → ∀ᶠ x in E t N, Q x) →
      ∃ x : ℕ → List ℕ, (∀ i ≤ k, Q (x i)) ∧ ∀ i i', i < i' → i' ≤ k → B (x i) (x i') := by
  induction k with
  | zero =>
    intro j hj t Q _ _ hQ
    obtain ⟨z, hz⟩ := (hQ Ns hN (by rw [show j = m by omega]; exact hN')).exists
    exact ⟨fun _ => z, fun _ _ => hz, fun i i' h h' => by omega⟩
  | succ k ih =>
    intro j hj t Q ht hblue hQ
    have hjm : j < m := by omega
    have hce : ∀ i, j + 1 ≤ i → i < m → max (c j) (top true (w j)) ≤ c i := fun i hi him =>
      (h2 j hjm).trans ((he _ _ hi him.le).trans (h1 i him))
    have hee : e j ≤ e (j + 1) := he _ _ (Nat.le_succ j) hjm
    have hx : ∀ α : List ℕ → Prop, (∀ᶠ z in E t (max (c j) (top true (w j))), α z) →
        ∀ᶠ u in E t (c j), Run (fun x _ => α x) (w j) u u := fun α h =>
      (E_max.1 h).mono fun u hu => (Run_fst _ _ _).2 hu
    have a1 := hx (fun x => x.length ≤ e (j + 1)) ((E_len _ _).mono fun z hz => by
      rw [hz]; exact max_le (ht.trans hee) (h2 j hjm))
    have a2 := hx (fun x => ∀ i ∈ Finset.range m, j + 1 ≤ i → ∀ N ∈ F, e (i + 1) ≤ N →
        ∀ᶠ u in E x (c i), Run (fun x y => ∀ᶠ x' in E x N, ∀ᶠ z in E y (M i), B x' z) (w i) u u) (by
      refine (eventually_all_finset _).2 fun i hi => eventually_imp_distrib_left.2 fun hi' =>
        (eventually_all_finset _).2 fun N hNF => eventually_imp_distrib_left.2 fun hNe => ?_
      exact (E_merge (hce i hi' (Finset.mem_range.1 hi))).1 (hblue i hi (by omega) N hNF hNe))
    have a3 := hx (fun x => ∀ N ∈ F, e (j + 1) ≤ N → ∀ᶠ x' in E x N, Q x') (by
      refine (eventually_all_finset _).2 fun N hNF => eventually_imp_distrib_left.2 fun hNe => ?_
      exact (E_merge ((h2 j hjm).trans hNe)).1 (hQ N hNF (hee.trans hNe)))
    have a4 : ∀ᶠ u in E t (c j), Run (fun x y => ∀ N ∈ F.filter (e (j + 1) ≤ ·), ∀ᶠ x' in E x N,
          ∀ᶠ z in E y (M j), B x' z) (w j) u u := by
      refine ((eventually_all_finset (F.filter (e (j + 1) ≤ ·))).2 fun N hNF => ?_).mono
        fun u hu => Run_all _ _ _ _ hu
      exact hblue j (Finset.mem_range.2 hjm) le_rfl N (Finset.mem_filter.1 hNF).1
        (Finset.mem_filter.1 hNF).2
    have a5 : ∀ᶠ u in E t (c j), Run (fun _ y => ∀ᶠ z in E y (M j), Q z) (w j) u u := by
      have := E_max.1 (hQ _ (h3 j hjm) ((h1 j hjm).trans
        ((le_max_left _ _).trans (le_max_left _ _))))
      exact (E_max.1 this).mono fun u hu => (Run_snd _ _ _).2 hu
    obtain ⟨u, hu1, hu2, hu3, hu4, hu5⟩ := (a1.and (a2.and (a3.and (a4.and a5)))).exists
    obtain ⟨x, y, hx1, hx2, hx3, hx4, hx5⟩ := Run_ex _ _ _
      (Run_and _ _ _ hu1 (Run_and _ _ _ hu2 (Run_and _ _ _ hu3 (Run_and _ _ _ hu4 hu5))))
    obtain ⟨X, hX, hXB⟩ := ih (j + 1) (by omega) x
      (fun x' => Q x' ∧ ∀ᶠ z in E y (M j), B x' z) hx1 hx2
      fun N hNF hNe => (hx3 N hNF hNe).and (hx4 N (Finset.mem_filter.2 ⟨hNF, hNe⟩))
    obtain ⟨z, hz, hzB⟩ := (hx5.and ((eventually_all_finset (Finset.range (k + 1))).2
      fun i hi => (hX i (by simpa [Nat.lt_succ_iff] using hi)).2)).exists
    refine ⟨fun n => Nat.casesOn n z X, fun i hi => ?_, fun i i' hi hi' => ?_⟩
    · cases i with
      | zero => exact hz
      | succ i => exact (hX i (by omega)).1
    · cases i' with
      | zero => omega
      | succ i' =>
        cases i with
        | zero => exact hs _ _ (hzB i' (Finset.mem_range.2 (by omega)))
        | succ i => exact hXB i i' (by omega) (by omega)

theorem getD_lt {A : List ℕ} (hA : A.Pairwise (· < ·)) {i j : ℕ} (hij : i < j)
    (hj : j < A.length) : A.getD i 0 < A.getD j 0 := by
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (hij.trans hj)]
  exact List.pairwise_iff_getElem.1 hA i j _ _ hij

theorem spread {n : ℕ} {p : List ℕ → Prop} (h : ∀ᶠ A : List ℕ in W n, p A) (M : ℕ) :
    ∃ g : ℕ → ℕ, (∀ i j, i < j → j < M → g i < g j) ∧
      ∀ l : ℕ → ℕ, (∀ i j, i < j → j < n → l i < l j) → (∀ i < n, ∃ k < M, l i = g k) →
        p ((List.range n).map l) := by
  obtain ⟨A, h1, h2, h3⟩ := ((W_sub h M).and ((W_big M 0).and (W_len M))).exists
  refine ⟨fun i => A.getD i 0, fun i j hij hj => getD_lt h2.1 hij (h3 ▸ hj), fun l hl hl' => ?_⟩
  have hL : ((List.range n).map l).Pairwise (· < ·) := List.pairwise_map.2
    (List.pairwise_lt_range.imp_of_mem fun _ hb hab => hl _ _ hab (List.mem_range.1 hb))
  refine h1 _ (List.sublist_of_subperm_of_pairwise (r := (· ≤ ·)) (List.subperm_of_subset
    (hL.imp fun h => h.ne) fun x hx => ?_) (hL.imp fun h => h.le) (h2.1.imp fun h => h.le)) (by simp)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  obtain ⟨k, hk, hk'⟩ := hl' i (List.mem_range.1 hi)
  simp only [hk', List.getD_eq_getElem _ _ (h3 ▸ hk), List.getElem_mem]

theorem same_aux {B : List ℕ → List ℕ → Prop} (hs : ∀ x y, B x y → B y x) (m n i₀ K : ℕ)
    (w : List (Bool × ℕ)) (hK : (true, K) ∈ w) (hw : ∀ p i, (p, i) ∈ w → i ≤ K) (h0 : i₀ < K)
    (hn : K < n)
    (h : ∀ᶠ A : List ℕ in W n, ∀ᶠ u in E [] (A.getD i₀ 0), Run B (ap w fun i => A.getD i 0) u u) :
    ∃ x : ℕ → List ℕ, ∀ i j, i < j → j ≤ m → B (x i) (x j) := by
  obtain ⟨g, hg, hgp⟩ := spread h (m * K + n)
  have hg' : ∀ i j, i ≤ j → j < m * K + n → g i ≤ g j := fun i j hij hj => by
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · exact (hg i j hij hj).le
  have hmul : ∀ j < m, j * K + K ≤ m * K := fun j hj => by
    have := Nat.mul_le_mul_right K (Nat.succ_le_of_lt hj)
    rwa [Nat.succ_mul] at this
  let l : ℕ → ℕ → ℕ → ℕ := fun j N i =>
    if i < K then g (j * K + i) else if i = K then N else g (m * K + i)
  have l1 : ∀ j N i, i < K → l j N i = g (j * K + i) := fun j N i hi => by simp [l, hi]
  have l2 : ∀ j N, l j N K = N := fun j N => by simp [l]
  have l3 : ∀ j N i, K < i → l j N i = g (m * K + i) := fun j N i hi => by
    simp [l, hi.ne', hi.le]
  have key : ∀ j < m, ∀ k ≤ m * K, g (j * K + K) ≤ g k →
      ∀ᶠ u in E [] (g (j * K + i₀)), Run B (ap w (l j (g k))) u u := by
    intro j hj k hk hN
    have hjm := hmul j hj
    have := hgp (l j (g k)) (fun a b hab hb => ?_) (fun i hi => ?_)
    · rw [← l1 j (g k) i₀ h0]
      have e1 : ∀ i < n, ((List.range n).map (l j (g k))).getD i 0 = l j (g k) i := fun i hi => by
        rw [List.getD_eq_getElem _ _ (by simpa using hi)]
        simp
      rw [e1 _ (h0.trans hn)] at this
      convert this using 3
      refine List.map_congr_left fun a ha => ?_
      exact congrArg (Prod.mk a.1) (e1 _ ((hw a.1 a.2 ha).trans_lt hn)).symm
    · rcases lt_trichotomy b K with hbK | rfl | hbK
      · rw [l1 _ _ _ hbK, l1 _ _ _ (hab.trans hbK)]
        exact hg _ _ (by omega) (by omega)
      · rw [l2, l1 _ _ _ hab]
        exact (hg _ _ (by omega) (by omega)).trans_le hN
      · rw [l3 _ _ _ hbK]
        rcases lt_trichotomy a K with haK | rfl | haK
        · rw [l1 _ _ _ haK]
          exact hg _ _ (by omega) (by omega)
        · rw [l2]
          exact hg _ _ (by omega) (by omega)
        · rw [l3 _ _ _ haK]
          exact hg _ _ (by omega) (by omega)
    · rcases lt_trichotomy i K with hbK | rfl | hbK
      · exact ⟨_, by omega, l1 _ _ _ hbK⟩
      · exact ⟨k, by omega, l2 _ _⟩
      · exact ⟨_, by omega, l3 _ _ _ hbK⟩
  obtain ⟨w1, w2, hw12, hKw1⟩ := List.eq_append_cons_of_mem hK
  have m1 : ∀ a, a ∈ w1 → a ∈ w := fun a ha => by rw [hw12]; exact List.mem_append_left _ ha
  have m2 : ∀ a, a ∈ w2 → a ∈ w := fun a ha => by
    rw [hw12]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ha)
  let Ns := g (m * K)
  let F : Finset ℕ := if (false, K) ∈ w then {Ns} else (Finset.range (m * K + 1)).image g
  have hFk : ∀ N ∈ F, ∃ k ≤ m * K, N = g k := by
    intro N hN
    by_cases ht : (false, K) ∈ w
    · simp only [F, ht, ite_true, Finset.mem_singleton] at hN
      exact ⟨m * K, le_rfl, hN⟩
    · simp only [F, ht, ite_false, Finset.mem_image, Finset.mem_range] at hN
      obtain ⟨k, hk, rfl⟩ := hN
      exact ⟨k, by omega, rfl⟩
  have hNs : Ns ∈ F := by
    by_cases ht : (false, K) ∈ w
    · simp [F, ht]
    · simp only [F, ht, ite_false, Finset.mem_image, Finset.mem_range]
      exact ⟨m * K, by omega, rfl⟩
  have hlN : ∀ j < m, ∀ p i, (p, i) ∈ w → l j Ns i ≤ Ns := fun j hj p i hi => by
    have hjm := hmul j hj
    rcases (hw p i hi).lt_or_eq with h | rfl
    · rw [l1 _ _ _ h]
      exact hg' _ _ (by omega) (by omega)
    · rw [l2]
  have hch := chain hs F (fun j => g (j * K)) (fun j => g (j * K + i₀))
    (fun j => top false (ap w2 (l j Ns))) (fun j => ap w1 (l j Ns)) m Ns ?_ ?_ ?_ ?_ hNs le_rfl
    m 0 (by omega) [] (fun _ => True) (Nat.zero_le _) ?_ (fun _ _ _ => Eventually.of_forall fun _ => trivial)
  · obtain ⟨X, -, hX⟩ := hch
    exact ⟨X, hX⟩
  · intro i j hij hj
    have := Nat.mul_le_mul_right K hij
    have := Nat.mul_le_mul_right K hj
    exact hg' _ _ (by omega) (by omega)
  · intro j hj
    have hjm := hmul j hj
    exact hg' _ _ (by omega) (by omega)
  · intro j hj
    have hjm := hmul j hj
    simp only [Nat.succ_mul]
    refine max_le (hg' _ _ (by omega) (by omega)) (top_le fun c hc => ?_)
    obtain ⟨i, hi, rfl⟩ := mem_ap.1 hc
    have hiK : i < K := lt_of_le_of_ne (hw _ _ (m1 _ hi)) fun h => hKw1 (h ▸ hi)
    rw [l1 _ _ _ hiK]
    exact hg' _ _ (by omega) (by omega)
  · intro j hj
    have hjm := hmul j hj
    by_cases ht : (false, K) ∈ w
    · have hF : F = {Ns} := by simp [F, ht]
      rw [hF, Finset.mem_singleton]
      apply le_antisymm
      · refine max_le (max_le (hg' _ _ (by omega) (by omega)) (top_le fun c hc => ?_))
          (top_le fun c hc => ?_)
        · obtain ⟨i, hi, rfl⟩ := mem_ap.1 hc
          exact hlN j hj _ _ (m1 _ hi)
        · obtain ⟨i, hi, rfl⟩ := mem_ap.1 hc
          exact hlN j hj _ _ (m2 _ hi)
      · rw [hw12] at ht
        rcases List.mem_append.1 ht with ht | ht
        · exact (top_mem (mem_ap.2 ⟨K, ht, l2 j Ns⟩)).trans ((le_max_right _ _).trans (le_max_left _ _))
        · have ht : (false, K) ∈ w2 := by simpa using ht
          exact (top_mem (mem_ap.2 ⟨K, ht, l2 j Ns⟩)).trans (le_max_right _ _)
    · have hF : F = (Finset.range (m * K + 1)).image g := by simp [F, ht]
      have hmem : ∀ w', (∀ a, a ∈ w' → a ∈ w) →
          top false (ap w' (l j Ns)) = 0 ∨ top false (ap w' (l j Ns)) ∈ F := by
        intro w' hw'
        refine (top_cases _ _).imp id fun h => ?_
        obtain ⟨i, hi, hi'⟩ := mem_ap.1 h
        have hiK : i < K := lt_of_le_of_ne (hw _ _ (hw' _ hi)) fun h => ht (h ▸ hw' _ hi)
        rw [← hi', l1 _ _ _ hiK, hF]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))
      have hc : g (j * K + i₀) ∈ F := by
        rw [hF]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))
      have h1 := hmem _ m1
      have h2 := hmem _ m2
      rcases max_choice (max (g (j * K + i₀)) (top false (ap w1 (l j Ns))))
        (top false (ap w2 (l j Ns))) with h | h <;> grind
  · intro j hj _ N hN hNe
    have hj := Finset.mem_range.1 hj
    simp only [Nat.succ_mul] at hNe
    obtain ⟨k, hk, rfl⟩ := hFk N hN
    have hsame : ∀ i, (false, i) ∈ w → l j (g k) i = l j Ns i := by
      intro i hi
      rcases (hw _ _ hi).lt_or_eq with h | rfl
      · rw [l1 _ _ _ h, l1 _ _ _ h]
      · simp only [F, hi, ite_true, Finset.mem_singleton] at hN
        rw [hN]
    have e1 : ap w1 (l j (g k)) = ap w1 (l j Ns) := by
      refine List.map_congr_left fun a ha => ?_
      rcases a with ⟨_ | _, i⟩
      · rw [hsame i (m1 _ ha)]
      · have hiK : i < K := lt_of_le_of_ne (hw _ _ (m1 _ ha)) fun h => hKw1 (h ▸ ha)
        rw [l1 _ _ _ hiK, l1 _ _ _ hiK]
    have e2 : top false (ap w2 (l j Ns)) = top false (ap w2 (l j (g k))) :=
      top_congr fun i hi => (hsame i (m2 _ hi)).symm
    refine (key j hj k hk hNe).mono fun u hu => ?_
    have e3 : ap w (l j (g k)) = ap w1 (l j Ns) ++ (true, g k) :: ap w2 (l j (g k)) := by
      rw [← e1]
      conv_lhs => rw [hw12]
      simp [ap, l2]
    rw [e3, Run_append] at hu
    refine Run_mono (fun x y hxy => ?_) _ _ _ hu
    rw [e2]
    filter_upwards [hxy, E_len x (g k)] with x' hx' hlen
    refine (Run_still _ _ _ (top_le fun c hc => ?_)).1 hx'
    obtain ⟨i, hi, rfl⟩ := mem_ap.1 hc
    rw [hlen]
    refine le_trans ?_ (le_max_right _ _)
    rcases (hw _ _ (m2 _ hi)).lt_or_eq with h | rfl
    · rw [l1 _ _ _ h]
      exact (hg' _ _ (by omega) (by have := hmul j hj; omega)).trans hNe
    · rw [l2]

theorem same {B : List ℕ → List ℕ → Prop} (hs : ∀ x y, B x y → B y x) (hi : ∀ x, ¬ B x x)
    {m : ℕ} (hB : ¬ ∃ x : ℕ → List ℕ, ∀ i j, i < j → j ≤ m → B (x i) (x j)) (n i₀ : ℕ)
    (w : List (Bool × ℕ)) (hw : ∀ p i, (p, i) ∈ w → i₀ < i ∧ i < n) :
    ∀ᶠ A : List ℕ in W n, ∀ᶠ u in E [] (A.getD i₀ 0),
      Run (fun x y => ¬ B x y) (ap w fun i => A.getD i 0) u u := by
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  have h : ∀ᶠ A : List ℕ in W n, ∀ᶠ u in E [] (A.getD i₀ 0),
      Run B (ap w fun i => A.getD i 0) u u := hcon.mono fun A hA => by
    rw [← Ultrafilter.eventually_not] at hA
    exact hA.mono fun u hu => not_not.1 fun h => hu ((Run_not _ _ _).2 h)
  rcases Nat.eq_zero_or_pos (max (top true w) (top false w)) with h0 | h0
  · cases w with
    | nil =>
      obtain ⟨A, hA⟩ := h.exists
      obtain ⟨u, hu⟩ := hA.exists
      exact hi u hu
    | cons a w =>
      have h1 := hw a.1 a.2 List.mem_cons_self
      have h2 : a.2 ≤ top a.1 (a :: w) := top_mem List.mem_cons_self
      rcases a with ⟨_ | _, i⟩ <;> simp only at h1 h2 <;> omega
  · have hle : ∀ p i, (p, i) ∈ w → i ≤ max (top true w) (top false w) := fun p i hi => by
      have := top_mem hi
      cases p <;> omega
    rcases le_total (top false w) (top true w) with hc | hc
    · rw [max_eq_left hc] at h0 hle
      have hm : (true, top true w) ∈ w := (top_cases _ _).resolve_left (by omega)
      exact hB (same_aux hs m n i₀ _ w hm hle (hw _ _ hm).1 (hw _ _ hm).2 h)
    · rw [max_eq_right hc] at h0 hle
      have hm : (false, top false w) ∈ w := (top_cases _ _).resolve_left (by omega)
      have hf : ∀ p i, (p, i) ∈ flip2 w ↔ (!p, i) ∈ w := fun p i => by cases p <;> simp [flip2]
      refine hB (same_aux hs m n i₀ _ (flip2 w) ((hf _ _).2 hm) (fun p i hi => hle _ _ ((hf _ _).1 hi))
        (hw _ _ hm).1 (hw _ _ hm).2 (h.mono fun A hA => hA.mono fun u hu => ?_))
      have : ap (flip2 w) (fun i => A.getD i 0) = flip2 (ap w fun i => A.getD i 0) := by
        simp [ap, flip2]
      rw [this, Run_flip]
      exact Run_mono (fun x y => hs x y) _ _ _ hu

def alt : Bool → List ℕ → List ℕ → List (Bool × ℕ)
  | _, [], _ => []
  | p, c :: a, b => (p, c) :: alt (!p) b a
termination_by _ a b => a.length + b.length

theorem alt_nil (p : Bool) (b : List ℕ) : alt p [] b = [] := by rw [alt]

theorem alt_cons (p : Bool) (c : ℕ) (a b : List ℕ) :
    alt p (c :: a) b = (p, c) :: alt (!p) b a := by rw [alt]

theorem alt_flip (p : Bool) (a b : List ℕ) : flip2 (alt p a b) = alt (!p) a b := by
  induction p, a, b using alt.induct with
  | case1 p b => simp [alt_nil, flip2]
  | case2 p c a b ih =>
    rw [alt_cons, alt_cons, ← ih]
    simp [flip2]

theorem alt_map (p : Bool) (a b : List ℕ) (f : ℕ → ℕ) :
    alt p (a.map f) (b.map f) = ap (alt p a b) f := by
  induction p, a, b using alt.induct with
  | case1 p b => simp [alt_nil, ap]
  | case2 p c a b ih =>
    rw [List.map_cons, alt_cons, alt_cons, ih]
    simp [ap]

theorem alt_mem {p q : Bool} {a b : List ℕ} {c : ℕ} (h : (q, c) ∈ alt p a b) : c ∈ a ∨ c ∈ b := by
  induction p, a, b using alt.induct with
  | case1 p b => simp [alt_nil] at h
  | case2 p d a b ih =>
    rw [alt_cons, List.mem_cons] at h
    rcases h with h | h
    · simp only [Prod.mk.injEq] at h
      simp [h.2]
    · rcases ih h with h | h <;> simp [h]

theorem pick {α : Type} (F : ℕ → Ultrafilter α) (S : ℕ → ℕ → α → α → Prop) (m : ℕ)
    (h : ∀ i j, i < j → j ≤ m → ∀ᶠ x in F i, ∀ᶠ y in F j, S i j x y) :
    ∃ x : ℕ → α, ∀ i j, i < j → j ≤ m → S i j (x i) (x j) := by
  have key : ∀ k ≤ m + 1, ∃ x : ℕ → α, ∀ i < k, (∀ j < k, i < j → S i j (x i) (x j)) ∧
      ∀ j, k ≤ j → j ≤ m → ∀ᶠ y in F j, S i j (x i) y := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨a⟩ := (F 0 : Filter α).nonempty_of_neBot
      exact ⟨fun _ => a, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨x, hx⟩ := ih (by omega)
      obtain ⟨y, hy1, hy2⟩ := (((eventually_all_finset (Finset.range k)).2 fun i hi =>
        (hx i (Finset.mem_range.1 hi)).2 k le_rfl (by omega)).and
        ((eventually_all_finset (Finset.range (m + 1))).2 fun j hj =>
          eventually_imp_distrib_left.2 fun hkj : k < j =>
            h k j hkj (by simpa [Nat.lt_succ_iff] using hj))).exists
      refine ⟨Function.update x k y, fun i hi => ⟨fun j hj hij => ?_, fun j hj hjm => ?_⟩⟩
      · rw [Function.update_of_ne (by omega : i ≠ k)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [Function.update_of_ne hj.ne]
          exact (hx i (by omega)).1 j hj hij
        · rw [Function.update_self]
          exact hy1 i (Finset.mem_range.2 hij)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · rw [Function.update_of_ne hi.ne]
          exact (hx i hi).2 j (by omega) hjm
        · rw [Function.update_self]
          exact hy2 j (Finset.mem_range.2 (by omega)) (by omega)
  obtain ⟨x, hx⟩ := key (m + 1) le_rfl
  exact ⟨x, fun i j hij hj => (hx i (by omega)).1 j (by omega) hij⟩

theorem rounds (Φ : ℕ → ℕ → List ℕ → List ℕ → Prop) (m k : ℕ) (b x : ℕ → List ℕ)
    (h : ∀ i j, i < j → j ≤ m → ((b i).length = k ∧ (b j).length = k) ∧
      Run (Φ i j) (alt true (b i) (b j)) (x i) (x j)) :
    ∃ x' : ℕ → List ℕ, ∀ i j, i < j → j ≤ m → Φ i j (x' i) (x' j) := by
  induction k generalizing b x with
  | zero =>
    refine ⟨x, fun i j hij hj => ?_⟩
    obtain ⟨⟨h1, _⟩, h3⟩ := h i j hij hj
    rwa [List.length_eq_zero_iff.1 h1, alt_nil] at h3
  | succ k ih =>
    obtain ⟨x', hx'⟩ := pick (fun i => E (x i) ((b i).headD 0))
      (fun i j x y => ((b i).tail.length = k ∧ (b j).tail.length = k) ∧
        Run (Φ i j) (alt true (b i).tail (b j).tail) x y) m (fun i j hij hj => by
        obtain ⟨⟨h1, h2⟩, h3⟩ := h i j hij hj
        obtain ⟨c, a, ha⟩ := List.exists_cons_of_length_eq_add_one h1
        obtain ⟨c', a', ha'⟩ := List.exists_cons_of_length_eq_add_one h2
        rw [ha, ha', alt_cons, alt_cons] at h3
        rw [ha] at h1
        rw [ha'] at h2
        rw [ha, ha']
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
        exact Eventually.mono h3 fun u hu => Eventually.mono hu fun v hv => ⟨⟨h1, h2⟩, hv⟩)
    exact ih (fun i => (b i).tail) x' hx'

noncomputable def Pl (r : ℕ) : Ultrafilter (List ℕ × List ℕ) :=
  (W r).bind fun L => (E [] (L.headD 0)).map fun x => (L, x)

theorem Pl_iff {r : ℕ} {P : List ℕ × List ℕ → Prop} : (∀ᶠ p in Pl r, P p) ↔
      ∀ᶠ L : List ℕ in W r, ∀ᶠ x in E [] (L.headD 0), P (L, x) :=
  Iff.rfl

def Two (B : List ℕ → List ℕ → Prop) (N M : ℕ) (x y : List ℕ) : Prop :=
  ∀ᶠ y' in E y M, ∀ᶠ x' in E x N, B x' y'

theorem fold_last {B : List ℕ → List ℕ → Prop} (N M : ℕ) (m b : List ℕ) (l : ℕ) (x y₀ : List ℕ)
    (hb : b.length = m.length) (hl : (l :: (m ++ [M])).Pairwise (· < ·))
    (h : ∀ᶠ y in E y₀ (((l :: m).dropLast ++ [M]).headD 0),
      Run B (alt true (b ++ [N]) ((l :: m).dropLast ++ [M]).tail) x y) :
    ∀ᶠ y in E y₀ l, Run (Two B N M) (alt true b m) x y := by
  induction m generalizing b l x y₀ with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.1 hb
    simp only [List.dropLast_singleton, List.nil_append, List.headD_cons, List.tail_cons,
      alt_cons, alt_nil, Run] at h ⊢
    exact (E_merge (by simpa using hl : l < M).le).1 h
  | cons l' m ih =>
    obtain ⟨β, b, rfl⟩ := List.exists_cons_of_length_eq_add_one hb
    simp only [List.dropLast_cons_cons, List.cons_append, List.headD_cons, List.tail_cons] at h
    obtain ⟨e, d, hd⟩ := List.exists_cons_of_ne_nil (show (l' :: m).dropLast ++ [M] ≠ [] by simp)
    rw [hd, alt_cons, alt_cons] at h
    rw [alt_cons, alt_cons]
    refine Eventually.mono h fun y hy => Eventually.mono hy fun x' hx' => ?_
    refine ih b l' x' y (by simpa using hb) (List.pairwise_cons.1 hl).2 ?_
    rw [hd]
    exact hx'

theorem cross {B : List ℕ → List ℕ → Prop} (hs : ∀ x y, B x y → B y x)
    {m : ℕ} (hB : ¬ ∃ x : ℕ → List ℕ, ∀ i j, i < j → j ≤ m → B (x i) (x j)) (r q : ℕ)
    (hq : q = r ∨ q + 1 = r) :
    ∀ᶠ L : List ℕ in W (r + 1), ∀ᶠ x in E [] (L.headD 0), ∀ᶠ d : List ℕ in W (q + 1),
        Run (fun x y => ¬ B x y) (alt true d L.tail) [] x := by
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  have h : ∀ᶠ L : List ℕ in W (r + 1), ∀ᶠ x in E [] (L.headD 0),
      ∀ᶠ d : List ℕ in W (q + 1), ∀ᶠ y in E [] (d.headD 0), Run B (alt true L.tail d.tail) x y := by
    refine hcon.mono fun L hL => ?_
    rw [← Ultrafilter.eventually_not] at hL
    refine hL.mono fun x hx => ?_
    rw [← Ultrafilter.eventually_not] at hx
    filter_upwards [hx, W_len (q + 1)] with d hd hd'
    obtain ⟨e, d, rfl⟩ := List.exists_cons_of_length_eq_add_one hd'
    rw [Run_not, not_not, alt_cons] at hd
    refine Eventually.mono hd fun y hy => ?_
    rw [← alt_flip, Run_flip] at hy
    exact Run_mono (fun x y => hs y x) _ _ _ hy
  rcases hq with rfl | rfl
  · obtain ⟨p, hp⟩ := pick (fun _ => Pl (q + 1)) (fun _ _ p p' =>
      (p.1.tail.length = q ∧ p'.1.tail.length = q) ∧
        Run B (alt true p.1.tail p'.1.tail) p.2 p'.2) m (fun _ _ _ _ => by
      rw [Pl_iff]
      filter_upwards [h, W_len (q + 1)] with L hL hL'
      filter_upwards [hL] with x hx
      rw [Pl_iff]
      filter_upwards [hx, W_len (q + 1)] with d hd hd'
      exact hd.mono fun y hy => ⟨by simp [hL', hd'], hy⟩)
    exact hB (rounds (fun _ _ => B) m q (fun i => (p i).1.tail) (fun i => (p i).2) hp)
  · obtain ⟨p, hp⟩ := pick (fun _ => Pl (q + 1 + 1)) (fun _ _ p p' =>
      (p.1.tail.dropLast.length = q ∧ p'.1.tail.dropLast.length = q) ∧
        Run (Two B (p.1.getLastD 0) (p'.1.getLastD 0))
          (alt true p.1.tail.dropLast p'.1.tail.dropLast) p.2 p'.2) m (fun _ _ _ _ => by
      have cut : ∀ L : List ℕ, L.length = q + 1 + 1 →
          ∃ l b M, L = l :: (b ++ [M]) ∧ b.length = q := by
        intro L hL
        obtain ⟨l, t, rfl⟩ := List.exists_cons_of_length_eq_add_one hL
        have ht : t.length = q + 1 := by simpa using hL
        have hne : t ≠ [] := by rintro rfl; simp at ht
        exact ⟨l, t.dropLast, t.getLast hne, by rw [List.dropLast_append_getLast], by simp [ht]⟩
      rw [Pl_iff]
      filter_upwards [h, W_len (q + 1 + 1)] with L hL hL'
      filter_upwards [hL] with x hx
      rw [Pl_iff]
      filter_upwards [W_sub hx (q + 1 + 1), W_len (q + 1 + 1), W_big (q + 1 + 1) 0] with A hA hA' hA2
      obtain ⟨l, b, N, rfl, hb⟩ := cut L hL'
      obtain ⟨l', b', M, rfl, hb'⟩ := cut A hA'
      have := hA ((l' :: b').dropLast ++ [M])
        (by rw [← List.cons_append]; exact (List.dropLast_sublist _).append (List.Sublist.refl _))
        (by simp [hb'])
      have := fold_last N M b' b l' x [] (hb.trans hb'.symm) hA2.1 this
      have last : ∀ (l : ℕ) (b : List ℕ) (M : ℕ), (l :: (b ++ [M])).getLastD 0 = M := fun l b M => by
        rw [← List.cons_append, List.getLastD_eq_getLast?, List.getLast?_concat]
        rfl
      refine this.mono fun y hy => ⟨by simp [hb, hb'], ?_⟩
      simp only [last, List.tail_cons, List.dropLast_concat]
      exact hy)
    obtain ⟨x, hx⟩ := rounds (fun i j => Two B ((p i).1.getLastD 0) ((p j).1.getLastD 0)) m q
      (fun i => (p i).1.tail.dropLast) (fun i => (p i).2) hp
    refine hB (pick (fun i => E (x (m - i)) ((p (m - i)).1.getLastD 0)) (fun _ _ => B) m
      fun i j hij hj => ?_)
    exact (hx (m - j) (m - i) (by omega) (by omega)).mono fun u hu => hu.mono fun v hv => hs _ _ hv

abbrev Node := List ℕ × List ℕ

def Bal (a b : List ℕ) : Prop := b.length ≤ a.length ∧ a.length ≤ b.length + 1

def Tie (a b : List ℕ) : Prop := a ≠ [] ∧ b ≠ [] ∧ a.headD 0 = b.headD 0 ∧ Bal a b

def PairOk (B : List ℕ → List ℕ → Prop) (p q : Node) : Prop :=
  ∀ a b, a.Sublist p.2 → b.Sublist q.2 → Bal a b → Run (fun x y => ¬ B x y) (alt true a b) p.1 q.1

def SelfOk (B : List ℕ → List ℕ → Prop) (p : Node) : Prop :=
  ∀ a b, a.Sublist p.2 → b.Sublist p.2 → Tie a b → ∀ᶠ x in E p.1 (a.headD 0),
      Run (fun x y => ¬ B x y) (alt true a.tail b.tail) x x

def NewOk (B : List ℕ → List ℕ → Prop) (p : Node) : Prop :=
  ∀ b, b.Sublist p.2 → ∀ q, (q = b.length ∨ q + 1 = b.length) →
    ∀ᶠ d in W (q + 1), Run (fun x y => ¬ B x y) (alt true d b) [] p.1

def LaterOk (B : List ℕ → List ℕ → Prop) (p : Node) : Prop :=
  ∀ b, b.Sublist p.2 → ∀ q, (q = b.tail.length ∨ q + 1 = b.tail.length) → b ≠ [] →
    ∀ᶠ x in E p.1 (b.headD 0), ∀ᶠ d in W (q + 1), Run (fun x y => ¬ B x y) (alt true d b.tail) [] x

theorem ev_sub {α : Type} {F : Filter α} {A : List ℕ} {P : List ℕ → α → Prop}
    (h : ∀ a, a.Sublist A → ∀ᶠ x in F, P a x) : ∀ᶠ x in F, ∀ a, a.Sublist A → P a x := by
  have := (eventually_all_finset (l := F) (p := P) A.sublists.toFinset).2 fun a ha =>
    h a (List.mem_sublists.1 (List.mem_toFinset.1 ha))
  exact this.mono fun x hx a ha => hx a (List.mem_toFinset.2 (List.mem_sublists.2 ha))

theorem ev_pair {α : Type} {F : Filter α} {A A' : List ℕ} {C : List ℕ → List ℕ → Prop}
    (P : List ℕ → List ℕ → α → Prop)
    (h : ∀ a b, a.Sublist A → b.Sublist A' → C a b → ∀ᶠ x in F, P a b x) :
    ∀ᶠ x in F, ∀ a b, a.Sublist A → b.Sublist A' → C a b → P a b x :=
  (ev_sub fun a ha => ev_sub fun b hb => eventually_imp_distrib_left.2 (h a b ha hb)).mono
    fun _ hx a b ha hb => hx a ha b hb

theorem ev_two {α : Type} {F : Filter α} {n : ℕ} {P : ℕ → α → Prop}
    (h : ∀ q, (q = n ∨ q + 1 = n) → ∀ᶠ x in F, P q x) :
    ∀ᶠ x in F, ∀ q, (q = n ∨ q + 1 = n) → P q x := by
  have := (eventually_all_finset (l := F) (p := fun q x => (q = n ∨ q + 1 = n) → P q x)
    (Finset.range (n + 1))).2 fun q _ => eventually_imp_distrib_left.2 (h q)
  exact this.mono fun x hx q hq => hx q (Finset.mem_range.2 (by omega)) hq

theorem step_pair {B : List ℕ → List ℕ → Prop} (hs : ∀ x y, B x y → B y x) {s α : List ℕ} {c : ℕ}
    (hc : (c :: α).Pairwise (· < ·)) {q : Node} (h : PairOk B (s, c :: α) q) :
    ∀ᶠ x in E s c, PairOk B (x, α) q ∧ PairOk B q (x, α) := by
  refine Eventually.and ?_ ?_
  · refine ev_pair (fun a b x => Run (fun x y => ¬ B x y) (alt true a b) x q.1)
      fun a b ha hb hab => ?_
    cases a with
    | nil =>
      have := h [c] [] (by simp) (List.nil_sublist _) ⟨by simp, by simp⟩
      simpa [alt_cons, alt_nil, Run] using this
    | cons c' a =>
      have := h (c' :: a) b (ha.cons _) hb hab
      rw [alt_cons] at this ⊢
      exact (E_merge ((List.pairwise_cons.1 hc).1 c' (ha.subset List.mem_cons_self)).le).1 this
  · refine ev_pair (fun a b x => Run (fun x y => ¬ B x y) (alt true a b) q.1 x)
      fun a b ha hb hab => ?_
    have := h (c :: b) a (hb.cons_cons _) ha ⟨by simpa using hab.2, by simpa using hab.1⟩
    rw [alt_cons] at this
    refine Eventually.mono this fun x hx => ?_
    rw [← alt_flip, Run_flip] at hx
    exact Run_mono (fun x y h h' => h (hs _ _ h')) _ _ _ hx

theorem step_self {B : List ℕ → List ℕ → Prop} {s α : List ℕ} {c : ℕ}
    (hc : (c :: α).Pairwise (· < ·)) (h : SelfOk B (s, c :: α)) (h' : LaterOk B (s, c :: α)) :
    ∀ᶠ x in E s c, PairOk B (x, α) (x, α) ∧ SelfOk B (x, α) ∧
      NewOk B (x, α) ∧ LaterOk B (x, α) := by
  have hle : ∀ a : List ℕ, a.Sublist α → a ≠ [] → c ≤ a.headD 0 := fun a ha hne => by
    obtain ⟨c', a, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact ((List.pairwise_cons.1 hc).1 c' (ha.subset List.mem_cons_self)).le
  refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_))
  · exact ev_pair (fun a b x => Run (fun x y => ¬ B x y) (alt true a b) x x) fun a b ha hb hab =>
      h (c :: a) (c :: b) (ha.cons_cons _) (hb.cons_cons _) ⟨by simp, by simp, rfl,
        Nat.succ_le_succ hab.1, Nat.succ_le_succ hab.2⟩
  · exact ev_pair (fun a b x => ∀ᶠ z in E x (a.headD 0),
      Run (fun x y => ¬ B x y) (alt true a.tail b.tail) z z) fun a b ha hb hab =>
      (E_merge (hle a ha hab.1)).1 (h a b (ha.cons _) (hb.cons _) hab)
  · exact ev_sub fun b hb => ev_two fun q hq => h' (c :: b) (hb.cons_cons _) q hq (by simp)
  · exact ev_sub fun b hb => ev_two fun q hq => eventually_imp_distrib_left.2 fun hne =>
      (E_merge (hle b hb hne)).1 (h' b (hb.cons _) q hq hne)

theorem fresh_pair {B : List ℕ → List ℕ → Prop} (h0 : ∀ x, ¬ B [] x) {q : Node} (h : NewOk B q)
    (n : ℕ) : ∀ᶠ A in W n, PairOk B ([], A) q := by
  have : ∀ᶠ A in W n, ∀ b, b.Sublist q.2 → ∀ k,
      (k = b.length ∨ k + 1 = b.length) → ∀ L, L.Sublist A → L.length = k + 1 →
        Run (fun x y => ¬ B x y) (alt true L b) [] q.1 :=
    ev_sub fun b hb => ev_two fun k hk => W_sub (h b hb k hk) n
  refine this.mono fun A hA a b ha hb hab => ?_
  obtain ⟨h1, h2⟩ := hab
  rcases a with _ | ⟨c, a⟩
  · rw [alt_nil]
    exact h0 _
  · simp only [List.length_cons] at h1 h2
    exact hA b hb a.length (by omega) _ ha rfl

theorem fresh_self {B : List ℕ → List ℕ → Prop} (hs : ∀ x y, B x y → B y x) (hi : ∀ x, ¬ B x x)
    {m : ℕ} (hB : ¬ ∃ x : ℕ → List ℕ, ∀ i j, i < j → j ≤ m → B (x i) (x j)) (n : ℕ) :
    ∀ᶠ A : List ℕ in W n, SelfOk B ([], A) := by
  have : ∀ᶠ A : List ℕ in W n, ∀ I J : List ℕ, I.Sublist (List.range n) →
      J.Sublist (List.range n) → (I ≠ [] ∧ J ≠ [] ∧ I.headD 0 = J.headD 0) →
      ∀ᶠ u in E [] (A.getD (I.headD 0) 0),
        Run (fun x y => ¬ B x y) (ap (alt true I.tail J.tail) fun i => A.getD i 0) u u := by
    refine ev_pair (fun I J (A : List ℕ) => ∀ᶠ u in E [] (A.getD (I.headD 0) 0),
      Run (fun x y => ¬ B x y) (ap (alt true I.tail J.tail) fun i => A.getD i 0) u u) ?_
    rintro I J hI hJ ⟨hI', hJ', hIJ⟩
    obtain ⟨i, I, rfl⟩ := List.exists_cons_of_ne_nil hI'
    obtain ⟨j, J, rfl⟩ := List.exists_cons_of_ne_nil hJ'
    obtain rfl : i = j := hIJ
    refine same hs hi hB n _ _ fun p k hp => ?_
    rcases alt_mem hp with h | h
    · exact ⟨(List.pairwise_cons.1 (List.pairwise_lt_range.sublist hI)).1 k h,
        List.mem_range.1 (hI.subset (List.mem_cons_of_mem _ h))⟩
    · exact ⟨(List.pairwise_cons.1 (List.pairwise_lt_range.sublist hJ)).1 k h,
        List.mem_range.1 (hJ.subset (List.mem_cons_of_mem _ h))⟩
  filter_upwards [this, W_len n, W_big n 0] with A hA hn hA2 a b ha hb hab
  have hget : ∀ L : List ℕ, L.Sublist A → L ≠ [] → ∃ i I, (i :: I).Sublist (List.range n) ∧
      L = A.getD i 0 :: I.map fun i => A.getD i 0 := fun L hL hne => by
    have hA3 : A = (List.range n).map fun i => A.getD i 0 := by
      refine List.ext_getElem (by simp [hn]) fun i h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ h1]
    rw [hA3] at hL
    obtain ⟨_ | ⟨i, I⟩, h1, h2⟩ := List.sublist_map_iff.1 hL
    · exact absurd h2 hne
    · exact ⟨i, I, h1, h2⟩
  obtain ⟨i, I, hI, rfl⟩ := hget _ ha hab.1
  obtain ⟨j, J, hJ, rfl⟩ := hget _ hb hab.2.1
  have hij : A.getD i 0 = A.getD j 0 := hab.2.2.1
  have hin : i < n := List.mem_range.1 (hI.subset List.mem_cons_self)
  have hjn : j < n := List.mem_range.1 (hJ.subset List.mem_cons_self)
  have : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (getD_lt hA2.1 h (hn ▸ hjn)).ne
    · exact h
    · exact absurd hij (getD_lt hA2.1 h (hn ▸ hin)).ne'
  have := hA _ _ hI hJ ⟨by simp, by simp, this⟩
  rwa [List.tail_cons, List.tail_cons, ← alt_map] at this

theorem fresh_later {B : List ℕ → List ℕ → Prop} (hs : ∀ x y, B x y → B y x)
    {m : ℕ} (hB : ¬ ∃ x : ℕ → List ℕ, ∀ i j, i < j → j ≤ m → B (x i) (x j)) (n : ℕ) :
    ∀ᶠ A in W n, LaterOk B ([], A) := by
  have : ∀ᶠ A in W n, ∀ r ∈ Finset.range n, ∀ q, (q = r ∨ q + 1 = r) →
      ∀ L : List ℕ, L.Sublist A → L.length = r + 1 → ∀ᶠ x in E [] (L.headD 0), ∀ᶠ d in W (q + 1),
          Run (fun x y => ¬ B x y) (alt true d L.tail) [] x :=
    (eventually_all_finset _).2 fun r _ => ev_two fun q hq => W_sub (cross hs hB r q hq) n
  filter_upwards [this, W_len n] with A hA hn b hb q hq hne
  have : b.length ≤ A.length := hb.length_le
  have := List.length_pos_of_ne_nil hne
  rw [List.length_tail] at hq
  exact hA (b.length - 1) (Finset.mem_range.2 (by omega)) q hq _ hb (by omega)

def rk : List ℕ → ℕ
  | [] => 0
  | [k] => k + 1
  | _ :: a :: v => rk (a :: v) - 1

abbrev code (v : List ℕ) : ℕ := Encodable.encode v

theorem code_tail (k : ℕ) (v : List ℕ) : code v < code (k :: v) := by
  rw [code, code, Encodable.encode_list_cons]
  exact Nat.lt_succ_of_le (Nat.right_le_pair _ _)

theorem code_mono {k k' : ℕ} (h : k < k') (v : List ℕ) : code (k :: v) < code (k' :: v) := by
  rw [code, code, Encodable.encode_list_cons, Encodable.encode_list_cons]
  exact Nat.succ_lt_succ (Nat.pair_lt_pair_left _ h)

theorem build {X : Type} [Nonempty X] (R : List ℕ → (List ℕ → X) → Prop)
    (hc : ∀ v F G, (∀ w, code w ≤ code v → F w = G w) → R v F → R v G)
    (hs : ∀ v F, (∀ w, code w < code v → R w F) → ∃ x, R v (Function.update F v x)) :
    ∃ F, ∀ v, R v F := by
  have step : ∀ n F, (∀ w, code w < n → R w F) →
      ∃ G : List ℕ → X, (∀ w, code w < n → G w = F w) ∧ ∀ w, code w < n + 1 → R w G := by
    intro n F hF
    have hv : code (Denumerable.ofNat (List ℕ) n) = n := Denumerable.encode_ofNat n
    obtain ⟨x, hx⟩ := hs (Denumerable.ofNat (List ℕ) n) F (by rwa [hv])
    have hne : ∀ w, code w < n → w ≠ Denumerable.ofNat (List ℕ) n := by
      rintro w hw rfl
      omega
    refine ⟨_, fun w hw => Function.update_of_ne (hne w hw) x F, fun w hw => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw | hw
    · exact hc w F _ (fun w' hw' => (Function.update_of_ne (hne w' (hw'.trans_lt hw)) x F).symm)
        (hF w hw)
    · rwa [Encodable.encode_injective (hw.trans hv.symm)]
  choose! next h1 h2 using step
  let s : ℕ → List ℕ → X := fun n => Nat.rec (fun _ => Classical.arbitrary X) next n
  have inv : ∀ n w, code w < n → R w (s n) := by
    intro n
    induction n with
    | zero => exact fun w hw => absurd hw (Nat.not_lt_zero _)
    | succ n ih => exact h2 n (s n) ih
  have coh : ∀ n k w, code w < n → s (n + k) w = s n w := by
    intro n k w hw
    induction k with
    | zero => rfl
    | succ k ih => exact (h1 (n + k) (s (n + k)) (inv _) w (by omega)).trans ih
  refine ⟨fun v => s (code v + 1) v, fun v => hc v (s (code v + 1)) _ (fun w hw => ?_)
    (inv _ v (Nat.lt_succ_self _))⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_succ hw)
  rw [show code v + 1 = code w + 1 + k from hk]
  exact coh _ k w (Nat.lt_succ_self _)

def Nd (B : List ℕ → List ℕ → Prop) (p : Node) : Prop :=
  (p.1.length :: p.2).Pairwise (· < ·) ∧ (∀ z ∈ p.1.length :: p.2, z ≤ p.1.headD 0) ∧
    PairOk B p p ∧ SelfOk B p ∧ NewOk B p ∧ LaterOk B p

theorem grow {B : List ℕ → List ℕ → Prop} (hs : ∀ x y, B x y → B y x) {s α : List ℕ} {c : ℕ}
    (hc : (s.length :: c :: α).Pairwise (· < ·)) (hh : s = [] ∨ ∀ z ∈ c :: α, z ≤ s.headD 0)
    (h1 : SelfOk B (s, c :: α)) (h2 : LaterOk B (s, c :: α)) (T : Finset (List ℕ))
    (F : List ℕ → Node) (hT : ∀ w ∈ T, PairOk B (s, c :: α) (F w)) (Z : ℕ) :
    ∃ x u, Nd B (s ++ x :: u, α) ∧
      (∀ w ∈ T, PairOk B (F w) (s ++ x :: u, α) ∧ PairOk B (s ++ x :: u, α) (F w)) ∧ Z < x := by
  obtain ⟨hc1, hc2⟩ := List.pairwise_cons.1 hc
  have h3 : ∀ᶠ y : List ℕ in E s c, ∃ x u, y = s ++ x :: u ∧ y.length = c ∧
      Z + (c :: α).sum < x := by
    rw [E_iff]
    filter_upwards [W_len (c - s.length), W_big (c - s.length) (Z + (c :: α).sum)] with u hu hu'
    have := hc1 c List.mem_cons_self
    rcases u with _ | ⟨x, u⟩
    · simp at hu
      omega
    · refine ⟨x, u, rfl, ?_, hu'.2 x List.mem_cons_self⟩
      rw [List.length_append, hu]
      omega
  obtain ⟨y, hy1, hy2, x, u, rfl, hy3, hy4⟩ := ((step_self hc2 h1 h2).and
    (((eventually_all_finset T).2 fun w hw => step_pair hs hc2 (hT w hw)).and h3)).exists
  refine ⟨x, u, ⟨?_, ?_, hy1⟩, fun w hw => (hy2 w hw).symm, by omega⟩
  · rwa [hy3]
  · rw [hy3]
    intro z hz
    rcases hh with rfl | hh
    · have := List.le_sum_of_mem (show z ∈ c :: α from hz)
      simp only [List.nil_append, List.headD_cons]
      omega
    · refine (hh z hz).trans (le_of_eq ?_)
      have hne : s ≠ [] := by
        rintro rfl
        have := hh c List.mem_cons_self
        have := hc1 c List.mem_cons_self
        simp at *
        omega
      obtain ⟨a, s, rfl⟩ := List.exists_cons_of_ne_nil hne
      rfl

def Fit (B : List ℕ → List ℕ → Prop) (v : List ℕ) (F : List ℕ → Node) : Prop :=
  (rk v = 0 → F v = ([], [])) ∧ (0 < rk v → Nd B (F v) ∧ (F v).2.length + 1 = rk v ∧
    (∀ w, code w < code v → 0 < rk w → PairOk B (F w) (F v) ∧ PairOk B (F v) (F w)) ∧
    ∃ x u, (F v).1 = (F v.tail).1 ++ x :: u ∧ ∀ w, code w < code v → ∀ z ∈ (F w).1, z < x)

theorem tree {B : List ℕ → List ℕ → Prop} (hs : ∀ x y, B x y → B y x) (hi : ∀ x, ¬ B x x)
    (h0 : ∀ x, ¬ B [] x) {m : ℕ}
    (hB : ¬ ∃ x : ℕ → List ℕ, ∀ i j, i < j → j ≤ m → B (x i) (x j)) :
    ∃ S : List ℕ → List ℕ, S [] = [] ∧ (∀ v w, 0 < rk v → 0 < rk w → ¬ B (S v) (S w)) ∧
      ∀ v, 0 < rk v → (S v).length ≤ (S v).headD 0 ∧ ∃ x u, S v = S v.tail ++ x :: u ∧
        ∀ w, code w < code v → ∀ z ∈ S w, z < x := by
  have hbuild := build (X := Node) (Fit B) ?_ ?_
  · obtain ⟨F, hF⟩ := hbuild
    refine ⟨fun v => (F v).1, ?_, fun v w hv hw => ?_, fun v hv => ⟨?_, ((hF v).2 hv).2.2.2⟩⟩
    · exact congrArg Prod.fst ((hF []).1 rfl)
    · have hred : ∀ p q : Node, PairOk B p q → ¬ B p.1 q.1 := fun p q h => by
        have := h [] [] (List.nil_sublist _) (List.nil_sublist _) ⟨by simp, by simp⟩
        rwa [alt_nil] at this
      rcases lt_trichotomy (code v) (code w) with h | h | h
      · exact hred _ _ (((hF w).2 hw).2.2.1 v h hv).1
      · rw [Encodable.encode_injective h]
        exact hred _ _ ((hF w).2 hw).1.2.2.1
      · exact hred _ _ (((hF v).2 hv).2.2.1 w h hw).2
    · exact ((hF v).2 hv).1.2.1 _ List.mem_cons_self
  · intro v F G h hF
    have ht : F v.tail = G v.tail := h _ (by
      cases v with
      | nil => exact le_rfl
      | cons k v => exact (code_tail k v).le)
    refine ⟨fun hv => by rw [← h v le_rfl]; exact hF.1 hv, fun hv => ?_⟩
    obtain ⟨a1, a2, a3, x, u, a4, a5⟩ := hF.2 hv
    rw [h v le_rfl] at a1 a2 a3 a4
    rw [ht] at a4
    exact ⟨a1, a2, fun w hw hw' => by rw [← h w hw.le]; exact a3 w hw hw', x, u, a4,
      fun w hw => by rw [← h w hw.le]; exact a5 w hw⟩
  · intro v F hF
    rcases Nat.eq_zero_or_pos (rk v) with hv | hv
    · exact ⟨([], []), fun _ => Function.update_self _ _ _, fun h => by omega⟩
    obtain ⟨k, v, rfl⟩ := List.exists_cons_of_ne_nil (show v ≠ [] by rintro rfl; simp [rk] at hv)
    let T : Finset (List ℕ) := (Finset.range (code (k :: v))).image (Denumerable.ofNat (List ℕ))
    have hT : ∀ w, w ∈ T ↔ code w < code (k :: v) := fun w => by
      simp only [T, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rwa [code, Denumerable.encode_ofNat]
      · exact fun h => ⟨_, h, Denumerable.ofNat_encode w⟩
    have hTr : ∀ w ∈ T.filter (0 < rk ·), Nd B (F w) := fun w hw =>
      ((hF w ((hT w).1 (Finset.mem_filter.1 hw).1)).2 (Finset.mem_filter.1 hw).2).1
    have start : ∃ A : List ℕ, A.length = rk (k :: v) ∧ (((F v).1.length :: A).Pairwise (· < ·)) ∧
        ((F v).1 = [] ∨ ∀ z ∈ A, z ≤ (F v).1.headD 0) ∧ SelfOk B ((F v).1, A) ∧
        LaterOk B ((F v).1, A) ∧ ∀ w ∈ T.filter (0 < rk ·), PairOk B ((F v).1, A) (F w) := by
      have hvT := code_tail k v
      rcases v with _ | ⟨a, v⟩
      · have hnil : (F []).1 = [] := by rw [(hF [] hvT).1 rfl]
        obtain ⟨A, a1, a2, a3, a4, a5⟩ := ((W_len (k + 1)).and ((W_big (k + 1) 0).and
          ((fresh_self hs hi hB (k + 1)).and ((fresh_later hs hB (k + 1)).and
          ((eventually_all_finset (T.filter (0 < rk ·))).2 fun w hw =>
            fresh_pair h0 (hTr w hw).2.2.2.2.1 (k + 1)))))).exists
        rw [hnil]
        exact ⟨A, a1, List.pairwise_cons.2 ⟨a2.2, a2.1⟩, Or.inl rfl, a3, a4, a5⟩
      · have hr : rk (k :: a :: v) = rk (a :: v) - 1 := rfl
        have hpos : 0 < rk (a :: v) := by omega
        obtain ⟨a1, a2, a3, -⟩ := (hF _ hvT).2 hpos
        refine ⟨(F (a :: v)).2, by omega, a1.1, Or.inr fun z hz => a1.2.1 z (List.mem_cons_of_mem _ hz),
          a1.2.2.2.1, a1.2.2.2.2.2, fun w hw => ?_⟩
        have hw1 := (hT w).1 (Finset.mem_filter.1 hw).1
        have hw2 := (Finset.mem_filter.1 hw).2
        rcases lt_trichotomy (code w) (code (a :: v)) with h | h | h
        · exact (a3 w h hw2).2
        · rw [Encodable.encode_injective h]
          exact a1.2.2.1
        · exact (((hF w hw1).2 hw2).2.2.1 _ h hpos).1
    obtain ⟨A, b1, b2, b3, b4, b5, b6⟩ := start
    obtain ⟨c, α, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < A.length)
    obtain ⟨x, u, c1, c2, c3⟩ := grow hs b2 b3 b4 b5 (T.filter (0 < rk ·)) F b6
      (T.sup fun w => (F w).1.sum)
    refine ⟨((F v).1 ++ x :: u, α), fun h => by omega, fun _ => ?_⟩
    have hne : ∀ w, code w < code (k :: v) →
        Function.update F (k :: v) ((F v).1 ++ x :: u, α) w = F w := fun w hw =>
      Function.update_of_ne (by rintro rfl; exact lt_irrefl _ hw) _ _
    rw [Function.update_self]
    refine ⟨c1, by simpa using b1, fun w hw hw' => ?_, x, u, ?_, fun w hw z hz => ?_⟩
    · rw [hne w hw]
      exact c2 w (Finset.mem_filter.2 ⟨(hT w).2 hw, hw'⟩)
    · rw [List.tail_cons, hne v (code_tail k v)]
    · rw [hne w hw] at hz
      exact ((List.le_sum_of_mem hz).trans
        (Finset.le_sup (f := fun w => (F w).1.sum) ((hT w).2 hw))).trans_lt c3

open Ordinal

noncomputable def low : List ℕ → ℕ → Ordinal.{0}
  | [], _ => 0
  | x :: l, e => ω ^ (e - 1) * x + low l (e - 1)

noncomputable def lo (s : List ℕ) : Ordinal.{0} := low s (s.headD 0)

noncomputable def hi (s : List ℕ) : Ordinal.{0} := lo s + ω ^ (s.headD 0 - s.length)

theorem low_append (l m : List ℕ) (e : ℕ) : low (l ++ m) e = low l e + low m (e - l.length) := by
  induction l generalizing e with
  | nil => simp [low]
  | cons x l ih =>
    rw [List.cons_append, low, low, ih, add_assoc, List.length_cons,
      show e - 1 - l.length = e - (l.length + 1) by omega]

theorem pow_mul_lt (n k : ℕ) : (ω : Ordinal.{0}) ^ n * k < ω ^ n * ω :=
  mul_lt_mul_of_pos_left (natCast_lt_omega0 k) (pow_pos omega0_pos n)

theorem low_cons_le (x : ℕ) (l : List ℕ) (e : ℕ) (h : (x :: l).length ≤ e) :
    low (x :: l) e + ω ^ (e - (x :: l).length) ≤ ω ^ (e - 1) * ((x + 1 : ℕ) : Ordinal) := by
  rw [low, add_assoc, Nat.cast_succ, mul_add_one]
  refine add_le_add_right ?_ _
  induction l generalizing x e with
  | nil => simp [low]
  | cons y l ih =>
    simp only [List.length_cons] at h ih ⊢
    rw [low, add_assoc, show e - (l.length + 1 + 1) = e - 1 - (l.length + 1) by omega]
    refine (add_le_add_right (ih y (e - 1) (by omega)) _).trans ?_
    rw [← mul_add_one, show ω ^ (e - 1) = (ω : Ordinal.{0}) ^ (e - 1 - 1) * ω by
      rw [← pow_succ]; congr 1; omega]
    exact_mod_cast (pow_mul_lt _ (y + 1)).le

theorem rk_cons {k : ℕ} {v : List ℕ} (h : v ≠ []) : rk (k :: v) = rk v - 1 := by
  obtain ⟨a, v, rfl⟩ := List.exists_cons_of_ne_nil h
  rfl

theorem rk_all {v : List ℕ} {n : ℕ} (h : 0 < rk (n :: v)) (k : ℕ) : 0 < rk (k :: v) := by
  cases v with
  | nil => exact Nat.succ_pos k
  | cons a v => exact h

structure Frame (lo tp : List ℕ → Ordinal.{0}) : Prop where
  top_nil : tp [] = ω ^ (ω : Ordinal.{0})
  lt : ∀ v, 0 < rk v → lo v < tp v
  child : ∀ v n, 0 < rk (n :: v) → lo v ≤ lo (n :: v) ∧ tp (n :: v) < tp v
  apart : ∀ v n n', n < n' → 0 < rk (n :: v) → tp (n :: v) ≤ lo (n' :: v)
  cofinal : ∀ v, (∀ n, 0 < rk (n :: v)) → ∀ q < tp v, ∃ n, q < lo (n :: v)

theorem frame {S : List ℕ → List ℕ} (h0 : S [] = [])
    (hS : ∀ v, 0 < rk v → (S v).length ≤ (S v).headD 0 ∧ ∃ x u, S v = S v.tail ++ x :: u ∧
      ∀ w, code w < code v → ∀ z ∈ S w, z < x) :
    Frame (fun v => lo (S v)) fun v => if v = [] then ω ^ (ω : Ordinal.{0}) else hi (S v) := by
  have kid : ∀ v, (∀ n, 0 < rk (n :: v)) → ∃ x ρ : ℕ → ℕ, StrictMono x ∧ Monotone ρ ∧
      (∀ n, lo (S v) + ω ^ (ρ n - 1) * (x n : Ordinal) ≤ lo (S (n :: v)) ∧
        hi (S (n :: v)) ≤ lo (S v) + ω ^ (ρ n - 1) * ((x n + 1 : ℕ) : Ordinal)) ∧
      (v = [] → ρ = x) ∧ (v ≠ [] → ∀ n, hi (S v) = lo (S v) + ω ^ (ρ n - 1) * ω) := by
    intro v hr
    choose h1 x u h2 h3 using fun n => hS (n :: v) (hr n)
    simp only [List.tail_cons] at h2
    have hd : ∀ n, (v = [] → (S (n :: v)).headD 0 = x n) ∧
        (v ≠ [] → (S (n :: v)).headD 0 = (S v).headD 0) := by
      refine fun n => ⟨fun hv => by rw [h2, hv, h0]; rfl, fun hv => ?_⟩
      obtain ⟨-, y, t, hy, -⟩ := hS v (by have := hr 0; rw [rk_cons hv] at this; omega)
      obtain ⟨a, s, ha⟩ := List.exists_cons_of_ne_nil (show S v ≠ [] by rw [hy]; simp)
      rw [h2, ha]
      rfl
    have hx : StrictMono x := strictMono_nat_of_lt_succ fun n =>
      h3 (n + 1) (n :: v) (code_mono (Nat.lt_succ_self n) v) _ (by rw [h2]; simp)
    have hlen : ∀ n, (S (n :: v)).length = (S v).length + (x n :: u n).length := fun n => by
      rw [h2, List.length_append]
    have hlo : ∀ n, low (S v) ((S (n :: v)).headD 0) = lo (S v) := fun n => by
      by_cases hv : v = []
      · rw [hv, h0]
        rfl
      · rw [(hd n).2 hv, lo]
    have hle : ∀ n, lo (S (n :: v)) =
        lo (S v) + low (x n :: u n) ((S (n :: v)).headD 0 - (S v).length) := fun n => by
      rw [← hlo n, ← low_append, ← h2, lo]
    refine ⟨x, fun n => (S (n :: v)).headD 0 - (S v).length, hx, fun i j hij => ?_, fun n => ⟨?_, ?_⟩,
      fun hv => funext fun n => ?_, fun hv n => ?_⟩
    · by_cases hv : v = []
      · simpa only [(hd _).1 hv] using Nat.sub_le_sub_right (hx.monotone hij) _
      · simp only [(hd _).2 hv, le_refl]
    · rw [hle, low]
      exact add_le_add_right le_self_add _
    · rw [hi, hle, add_assoc, hlen, Nat.sub_add_eq]
      exact add_le_add_right (low_cons_le _ _ _ (by have := h1 n; have := hlen n; omega)) _
    · rw [(hd n).1 hv, hv, h0]
      rfl
    · have a1 := h1 n
      have a2 := hlen n
      change hi (S v) = lo (S v) + ω ^ ((S (n :: v)).headD 0 - (S v).length - 1) * ω
      rw [List.length_cons] at a2
      rw [hi, ← pow_succ, ← (hd n).2 hv]
      congr 2
      omega
  refine ⟨by simp, fun v hv => ?_, fun v n hn => ?_, fun v n n' hnn hn => ?_, fun v hr q hq => ?_⟩
  · have hne : v ≠ [] := by rintro rfl; simp [rk] at hv
    simp only [hne, ite_false]
    exact lt_add_of_pos_right _ (pow_pos omega0_pos _)
  · obtain ⟨x, ρ, -, -, hb, h1, h2⟩ := kid v (rk_all hn)
    refine ⟨le_self_add.trans (hb n).1, ?_⟩
    simp only [reduceCtorEq, ite_false]
    refine ((hb n).2.trans_lt (add_lt_add_of_le_of_lt le_rfl (pow_mul_lt _ _))).trans_le ?_
    by_cases hv : v = []
    · rw [hv, h0, lo, low, zero_add, ← pow_succ, ← opow_natCast]
      exact opow_le_opow_right omega0_pos (natCast_lt_omega0 _).le
    · simp only [hv, ite_false, h2 hv n, le_refl]
  · obtain ⟨x, ρ, hx, hρ, hb, -, -⟩ := kid v (rk_all hn)
    simp only [reduceCtorEq, ite_false]
    refine (hb n).2.trans (le_trans (add_le_add_right (mul_le_mul' ?_ ?_) _) (hb n').1)
    · exact pow_le_pow_right₀ one_lt_omega0.le (Nat.sub_le_sub_right (hρ hnn.le) 1)
    · exact_mod_cast hx hnn
  · obtain ⟨x, ρ, hx, -, hb, h1, h2⟩ := kid v hr
    by_cases hv : v = []
    · simp only [hv, ite_true] at hq
      obtain ⟨c, hc, hqc⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).1 hq
      obtain ⟨N, rfl⟩ := lt_omega0.1 hc
      refine ⟨N + 1, (hqc.trans_le ?_).trans_le (hb (N + 1)).1⟩
      have := hx.le_apply (x := N + 1)
      rw [h1 hv, opow_natCast]
      refine le_trans ?_ le_add_self
      calc (ω : Ordinal.{0}) ^ N = ω ^ N * ((1 : ℕ) : Ordinal) := by simp
        _ ≤ ω ^ (x (N + 1) - 1) * (x (N + 1) : Ordinal) := mul_le_mul'
          (pow_le_pow_right₀ one_lt_omega0.le (by omega)) (by exact_mod_cast (by omega))
    · simp only [hv, ite_false, h2 hv 0] at hq
      obtain ⟨d, hd, hqd⟩ := (lt_add_iff (mul_ne_zero (pow_ne_zero _ omega0_ne_zero)
        omega0_ne_zero)).1 hq
      obtain ⟨c, hc, hdc⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hd
      obtain ⟨N, rfl⟩ := lt_omega0.1 hc
      refine ⟨N, (hqd.trans_lt (add_lt_add_of_le_of_lt le_rfl (hdc.trans_le ?_))).trans_le (hb N).1⟩
      have h3 := (add_left_cancel ((h2 hv 0).symm.trans (h2 hv N)))
      have h4 : ρ 0 - 1 = ρ N - 1 := by
        rw [← pow_succ, ← pow_succ] at h3
        exact Nat.succ_injective ((pow_right_strictMono₀ one_lt_omega0).injective h3)
      rw [h4]
      exact mul_le_mul_right (by exact_mod_cast hx.le_apply) _

theorem rk_suffix {l v : List ℕ} (hv : v ≠ []) (h : 0 < rk (l ++ v)) : 0 < rk v := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    rw [List.cons_append, rk_cons (by simp [hv])] at h
    exact ih (by omega)

theorem Frame.desc {lo tp : List ℕ → Ordinal.{0}} (h : Frame lo tp) (l v : List ℕ)
    (hl : 0 < rk (l ++ v)) : lo v ≤ lo (l ++ v) ∧ tp (l ++ v) ≤ tp v := by
  induction l with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := h.child (l ++ v) a hl
    by_cases hlv : l ++ v = []
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hlv
      exact ⟨h1, h2.le⟩
    · have := rk_suffix (l := [a]) hlv hl
      exact ⟨(ih this).1.trans h1, h2.le.trans (ih this).2⟩

def Shut (tp : List ℕ → Ordinal.{0}) (v : List ℕ) : Prop :=
  ∀ x, 0 < x → x ≤ tp v → (∀ q < x, ∃ l, 0 < rk (l ++ v) ∧ q < tp (l ++ v) ∧ tp (l ++ v) ≤ x) →
    x = tp v ∨ ∃ w, 0 < rk w ∧ tp w = x

theorem Frame.shut_step {lo tp : List ℕ → Ordinal.{0}} (h : Frame lo tp) (v : List ℕ)
    (ih : ∀ n, 0 < rk (n :: v) → Shut tp (n :: v)) : Shut tp v := by
  intro x hx0 hxv hx
  rcases hxv.eq_or_lt with rfl | hlt
  · exact Or.inl rfl
  refine Or.inr ?_
  have key : ∀ l, 0 < rk (l ++ v) → tp (l ++ v) ≤ x →
      ∃ l' n, l ++ v = l' ++ (n :: v) ∧ 0 < rk (n :: v) := by
    intro l hl hlx
    rcases List.eq_nil_or_concat l with rfl | ⟨l', n, rfl⟩
    · exact absurd (hlx.trans_lt hlt) (lt_irrefl _)
    · have e : l'.concat n ++ v = l' ++ (n :: v) := by simp
      exact ⟨l', n, e, rk_suffix (l := l') (by simp) (e ▸ hl)⟩
  obtain ⟨l₀, hl₀, -, hl₀x⟩ := hx 0 hx0
  obtain ⟨-, n₀, -, hn₀⟩ := key l₀ hl₀ hl₀x
  have hr := rk_all hn₀
  have hex : ∃ n, x ≤ tp (n :: v) := by
    obtain ⟨n, hn⟩ := h.cofinal v hr x hlt
    exact ⟨n, (hn.trans (h.lt _ (hr n))).le⟩
  classical
  obtain ⟨n, hn, hmin⟩ : ∃ n, x ≤ tp (n :: v) ∧ ∀ k < n, tp (k :: v) < x :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_le.1 (Nat.find_min hex hk)⟩
  obtain ⟨Q, hQ, hQn⟩ : ∃ Q < x, ∀ k < n, tp (k :: v) ≤ Q := by
    cases n with
    | zero => exact ⟨0, hx0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ k =>
      refine ⟨tp (k :: v), hmin k (Nat.lt_succ_self k), fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact (h.apart v i k hi (hr i)).trans (h.lt _ (hr k)).le
      · exact le_rfl
  have hih := ih n (hr n) x hx0 hn (fun q hq => ?_)
  · exact hih.elim (fun h1 => ⟨n :: v, hr n, h1.symm⟩) id
  · obtain ⟨l, hl1, hl2, hl3⟩ := hx (max q Q) (max_lt hq hQ)
    obtain ⟨l', k, e, hk⟩ := key l hl1 hl3
    rw [e] at hl1 hl2 hl3
    obtain ⟨d1, d2⟩ := h.desc l' (k :: v) hl1
    rcases lt_trichotomy k n with hkn | rfl | hkn
    · exact absurd (((le_max_right q Q).trans_lt hl2).trans_le (d2.trans (hQn k hkn))) (lt_irrefl _)
    · exact ⟨l', hl1, (le_max_left q Q).trans_lt hl2, hl3⟩
    · exact absurd (((hn.trans (h.apart v n k hkn (hr n))).trans d1).trans_lt (h.lt _ hl1))
        (not_lt.2 hl3)

theorem Frame.shut {lo tp : List ℕ → Ordinal.{0}} (h : Frame lo tp) : Shut tp [] := by
  have key : ∀ r v, rk v ≤ r → 0 < rk v → Shut tp v := by
    intro r
    induction r with
    | zero => intro v h1 h2; omega
    | succ r ih =>
      intro v h1 h2
      have hv : v ≠ [] := by rintro rfl; simp [rk] at h2
      exact h.shut_step v fun n hn => ih _ (by rw [rk_cons hv]; omega) hn
  exact h.shut_step [] fun n hn => key _ _ le_rfl hn

noncomputable def pts (tp : List ℕ → Ordinal.{0}) : Set Ordinal.{0} :=
  {a | ∃ w, 0 < rk w ∧ tp w = a} ∪ Set.Ici (ω ^ (ω : Ordinal.{0}))

theorem pts_unbdd (tp : List ℕ → Ordinal.{0}) : ¬ BddAbove (pts tp) := fun h =>
  not_bddAbove_Ici _ (h.mono Set.subset_union_right)

theorem Frame.closed {lo tp : List ℕ → Ordinal.{0}} (h : Frame lo tp) : IsClosed (pts tp) := by
  rw [isClosed_iff_iSup]
  intro ι hι f hf
  rcases le_or_gt (ω ^ (ω : Ordinal.{0})) (⨆ i, f i) with hx | hx
  · exact Or.inr hx
  have hf' : ∀ i, ∃ w, 0 < rk w ∧ tp w = f i := fun i =>
    (hf i).resolve_right fun h => absurd ((Ordinal.le_iSup f i).trans_lt hx) (not_lt.2 h)
  obtain ⟨i⟩ := hι
  obtain ⟨w, hw, hwi⟩ := hf' i
  have hpos : 0 < ⨆ i, f i :=
    (zero_le.trans_lt (h.lt w hw)).trans_le (hwi.le.trans (Ordinal.le_iSup f i))
  have hsh := h.shut _ hpos (by rw [h.top_nil]; exact hx.le) (fun q hq => ?_)
  · rw [h.top_nil] at hsh
    exact Or.inl (hsh.resolve_left hx.ne)
  · obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.1 hq
    obtain ⟨w, hw, hwj⟩ := hf' j
    refine ⟨w, by simpa using hw, ?_, ?_⟩
    · rwa [List.append_nil, hwj]
    · rw [List.append_nil, hwj]
      exact Ordinal.le_iSup f j

theorem Frame.enum_le {lo tp : List ℕ → Ordinal.{0}} (h : Frame lo tp) (r : ℕ) :
    ∀ v, rk v = r + 1 → ∀ x, (∀ y < x, enumOrd (pts tp) y ≤ lo v) →
      ∀ y < (ω : Ordinal.{0}) ^ r, enumOrd (pts tp) (x + y) ≤ tp v := by
  induction r with
  | zero =>
    intro v hv x hx y hy
    have hv0 : 0 < rk v := by omega
    obtain rfl : y = 0 := by simpa using hy
    rw [add_zero]
    exact enumOrd_le_of_forall_lt (Or.inl ⟨v, hv0, rfl⟩) fun b hb => (hx b hb).trans_lt (h.lt v hv0)
  | succ r ih =>
    intro v hv x hx y hy
    have hvne : v ≠ [] := by rintro rfl; simp [rk] at hv
    have hr : ∀ n, rk (n :: v) = r + 1 := fun n => by rw [rk_cons hvne]; omega
    have key : ∀ n : ℕ, ∀ y < x + ω ^ r * (n : Ordinal.{0}), enumOrd (pts tp) y ≤ lo (n :: v) := by
      intro n
      induction n with
      | zero =>
        intro y hy
        exact (hx y (by simpa using hy)).trans (h.child v 0 (by rw [hr]; omega)).1
      | succ n ihn =>
        intro y hy
        have hap := h.apart v n (n + 1) (Nat.lt_succ_self n) (by rw [hr]; omega)
        rcases lt_or_ge y (x + ω ^ r * (n : Ordinal.{0})) with hy' | hy'
        · exact (ihn y hy').trans ((h.lt _ (by rw [hr]; omega)).le.trans hap)
        · obtain ⟨z, rfl⟩ := exists_add_of_le hy'
          rw [Nat.cast_succ, mul_add_one, ← add_assoc] at hy
          exact (ih (n :: v) (hr n) _ ihn z (lt_of_add_lt_add_left hy)).trans hap
    rw [pow_succ] at hy
    obtain ⟨c, hc, hyc⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hy
    obtain ⟨n, rfl⟩ := lt_omega0.1 hc
    have hn : 0 < rk (n :: v) := by rw [hr]; omega
    exact (key n (x + y) (add_lt_add_of_le_of_lt le_rfl hyc)).trans
      ((h.lt _ hn).trans (h.child v n hn).2).le

theorem Frame.enum_mem {lo tp : List ℕ → Ordinal.{0}} (h : Frame lo tp) (y : Ordinal.{0})
    (hy : y < ω ^ (ω : Ordinal.{0})) :
    enumOrd (pts tp) y < ω ^ (ω : Ordinal.{0}) ∧ ∃ w, 0 < rk w ∧ tp w = enumOrd (pts tp) y := by
  obtain ⟨c, hc, hyc⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).1 hy
  obtain ⟨r, rfl⟩ := lt_omega0.1 hc
  rw [opow_natCast] at hyc
  have h1 := h.enum_le r [r] rfl 0 (fun y hy => absurd hy not_lt_zero) y hyc
  rw [zero_add] at h1
  have h2 := h1.trans_lt ((h.child [] r (Nat.succ_pos r)).2.trans_eq h.top_nil)
  exact ⟨h2, (enumOrd_mem (pts_unbdd tp) y).resolve_right (not_le.2 h2)⟩

theorem embedding_of_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β] [TopologicalSpace α]
    [TopologicalSpace β] [OrderTopology α] [OrderTopology β] {f : α → β} (hf : StrictMono f)
    (hc : Continuous f) : Topology.IsEmbedding f := by
  refine ⟨⟨le_antisymm hc.le_induced ?_⟩, hf.injective⟩
  rw [OrderTopology.topology_eq_generate_intervals (α := α)]
  refine le_generateFrom ?_
  rintro s ⟨a, rfl | rfl⟩
  · exact ⟨Set.Ioi (f a), isOpen_Ioi, by ext x; exact hf.lt_iff_lt⟩
  · exact ⟨Set.Iio (f a), isOpen_Iio, by ext x; exact hf.lt_iff_lt⟩

theorem closed_copy (m : ℕ) (G : SimpleGraph (Set.Iio (ω ^ ω : Ordinal.{0})))
    (hG : G.CliqueFree m) :
    ∃ f : Set.Iio (ω ^ ω : Ordinal.{0}) → Set.Iio (ω ^ ω : Ordinal.{0}),
      StrictMono f ∧ Topology.IsClosedEmbedding f ∧ ∀ x y, ¬ G.Adj (f x) (f y) := by
  classical
  have hpos : (0 : Ordinal.{0}) < ω ^ (ω : Ordinal.{0}) := opow_pos _ omega0_pos
  let φ : List ℕ → Set.Iio (ω ^ ω : Ordinal.{0}) := fun s =>
    if hs : hi s < ω ^ (ω : Ordinal.{0}) then ⟨hi s, hs⟩ else ⟨0, hpos⟩
  let B : List ℕ → List ℕ → Prop := fun s t => s ≠ [] ∧ t ≠ [] ∧ G.Adj (φ s) (φ t)
  have hB : ¬ ∃ x : ℕ → List ℕ, ∀ i j, i < j → j ≤ m → B (x i) (x j) := by
    rintro ⟨x, hx⟩
    have hadj : ∀ i j : Fin m, i ≠ j → G.Adj (φ (x i)) (φ (x j)) := fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact (hx i j h j.2.le).2.2
      · exact (hx j i h i.2.le).2.2.symm
    refine SimpleGraph.IsContained.not_cliqueFree ⟨⟨⟨fun i : Fin m => φ (x i), fun {i j} hij =>
      hadj i j hij⟩, fun i j hij => ?_⟩⟩ hG
    by_contra hne
    exact (hadj i j hne).ne hij
  obtain ⟨S, hS0, hSB, hS⟩ := tree (B := B) (fun s t h => ⟨h.2.1, h.1, h.2.2.symm⟩)
    (fun s h => G.loopless.irrefl _ h.2.2) (fun s h => h.1 rfl) hB
  have hfr := frame hS0 hS
  set tp : List ℕ → Ordinal.{0} := fun v =>
    if v = [] then ω ^ (ω : Ordinal.{0}) else hi (S v) with htp
  have hnormal := (enumOrd_isNormal_iff_isClosed (pts_unbdd tp)).2 hfr.closed
  have hmono := enumOrd_strictMono (pts_unbdd tp)
  let f : Set.Iio (ω ^ ω : Ordinal.{0}) → Set.Iio (ω ^ ω : Ordinal.{0}) := fun y =>
    ⟨enumOrd (pts tp) y, (hfr.enum_mem y y.2).1⟩
  have hf : StrictMono f := fun a b hab => hmono hab
  have hcont : Continuous f := (hnormal.continuous.comp continuous_subtype_val).subtype_mk _
  have hrange : Set.range f = Subtype.val ⁻¹' pts tp := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact enumOrd_mem (pts_unbdd tp) _
    · intro hz
      obtain ⟨y, hy⟩ := enumOrd_surjective (pts_unbdd tp) hz
      exact ⟨⟨y, (le_enumOrd_self (pts_unbdd tp)).trans_lt (hy.trans_lt z.2)⟩, Subtype.ext hy⟩
  have hval : ∀ y, ∃ w, 0 < rk w ∧ φ (S w) = f y := by
    intro y
    obtain ⟨h1, w, hw, h2⟩ := hfr.enum_mem y y.2
    have hne : w ≠ [] := by rintro rfl; simp [rk] at hw
    have h3 : hi (S w) = enumOrd (pts tp) y := by
      rw [← h2]
      simp only [htp, hne, ite_false]
    refine ⟨w, hw, ?_⟩
    simp only [φ, h3, h1, dite_true, f]
  refine ⟨f, hf, ⟨embedding_of_strictMono hf hcont, ?_⟩, fun x y hxy => ?_⟩
  · rw [hrange]
    exact hfr.closed.preimage continuous_subtype_val
  · obtain ⟨v, hv, hv'⟩ := hval x
    obtain ⟨w, hw, hw'⟩ := hval y
    have hne : ∀ v, 0 < rk v → S v ≠ [] := fun v hv => by
      obtain ⟨-, a, u, h, -⟩ := hS v hv
      rw [h]
      simp
    exact hSB v w hv hw ⟨hne v hv, hne w hw, by rwa [hv', hw']⟩

end Erdos590.ClosedCopy
