import Mathlib

universe u

namespace Erdos1066.NormedPlanes

noncomputable section

def height {V : Type u} (x y : V → ℝ) (i j : V) (t : ℝ) : ℝ :=
  y i + (t - x i) * ((y j - y i) / (x j - x i))

namespace AdaptedFromDeGroot

section Average

def r : ℝ := (3 - Real.sqrt 5) / 2
def a : ℝ := 1 - r
def p : ℝ := (5 - Real.sqrt 5) / 10

lemma root_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma root_bounds : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  constructor <;> nlinarith [root_sq, Real.sqrt_nonneg 5]

lemma r_pos : 0 < r := by unfold r; linarith [root_bounds.2]
lemma a_pos : 0 < a := by unfold a r; linarith [root_bounds.1]
lemma a_add_r : a + r = 1 := by unfold a; ring
lemma a_sq : a * a = r := by unfold a r; nlinarith [root_sq]
lemma a_ge_r : r ≤ a := by unfold a r; linarith [root_bounds.1]
lemma p_pos : 0 < p := by unfold p; linarith [root_bounds.2]
lemma p_stationary : r * (1 - p) = p := by
  unfold p r
  nlinarith [root_sq]

def mix (x y : ℝ) : ℝ := a * x + r * y

lemma mix_mono {x x' y y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') :
    mix x y ≤ mix x' y' :=
  add_le_add (mul_le_mul_of_nonneg_left hx a_pos.le) (mul_le_mul_of_nonneg_left hy r_pos.le)

@[simp] lemma mix_same (x : ℝ) : mix x x = x := by rw [mix, ← add_mul, a_add_r, one_mul]

lemma mix_add (x y k : ℝ) : mix (k + x) (k + y) = k + mix x y := by
  unfold mix a
  ring

lemma both_nonneg {x y u v : ℝ} (h : 0 ≤ x + u) (k : 0 ≤ y + v) :
    0 ≤ mix x y + mix u v := by
  unfold mix
  linarith [mul_nonneg a_pos.le h, mul_nonneg r_pos.le k]

lemma disjoint_nonneg {x y u v : ℝ} (h : 0 ≤ x + u) (k : 0 ≤ y + u)
    (l : 0 ≤ x + v) : 0 ≤ mix x y + mix u v := by
  unfold mix
  linarith [mul_nonneg (sub_nonneg.mpr a_ge_r) h,
    mul_nonneg r_pos.le k, mul_nonneg r_pos.le l]

lemma golden_mix (x y z : ℝ) : mix (mix x y) z = mix (mix z y) x := by
  unfold mix
  linear_combination (x - z) * a_sq

variable {V : Type u} [DecidableEq V]

def put (x : V) (b : Bool) (s : Finset V) : Finset V := if b then insert x s else s

@[simp] lemma put0 (x : V) (s : Finset V) : put x false s = s := rfl
@[simp] lemma put1 (x : V) (s : Finset V) : put x true s = insert x s := rfl

lemma mem_put {x y : V} {s : Finset V} {b : Bool} :
    y ∈ put x b s ↔ (y = x ∧ b = true) ∨ y ∈ s := by cases b <;> simp

def Link (R : V → V → Prop) (x : V) (xs : List V) : Prop :=
  ∃ y ys, xs = y :: ys ∧ R x y

omit [DecidableEq V] in
@[simp] lemma link_cons {R : V → V → Prop} {x y : V} {ys : List V} :
    Link R x (y :: ys) ↔ R x y := by simp [Link]

omit [DecidableEq V] in
@[simp] lemma link_nil {R : V → V → Prop} {x : V} : ¬ Link R x [] := by simp [Link]

inductive Draw (R : V → V → Prop) : List V → Bool → Finset V → Prop
  | nil (q) : Draw R [] q ∅
  | cons {x xs q b t s} (start : q = true → b = false)
      (step : Link R x xs → t = b) (tail : Draw R xs t s) :
      Draw R (x :: xs) q (put x b s)

variable {R : V → V → Prop} {xs : List V} {x : V} {q : Bool} {s : Finset V}

lemma Draw.mem (hs : Draw R xs q s) {v : V} (hv : v ∈ s) : v ∈ xs := by
  induction hs with
  | nil => simp at hv
  | cons _ _ _ ih =>
    rw [mem_put] at hv
    exact List.mem_cons.mpr (hv.imp And.left ih)

lemma Draw.forced (hs : Draw R (x :: xs) true s) (hx : x ∉ xs) : x ∉ s := by
  cases hs with
  | cons start _ tl =>
    simp only [start rfl, put0]
    exact fun h => hx (tl.mem h)

lemma Draw.force_of_absent (hs : Draw R (x :: xs) q s) (hx : x ∉ s) :
    Draw R (x :: xs) true s := by
  cases hs with
  | @cons _ _ _ b _ _ _ step tl =>
    exact .cons (fun _ => by cases b <;> simp_all) step tl

open Classical in
def branch (forced : Prop) (b : Bool) (f : Bool → ℝ) : ℝ :=
  if forced then f b else min (f false) (f true)

lemma branch_eq (P : Prop) (b : Bool) (f : Bool → ℝ) :
    ∃ t, (P → t = b) ∧ branch P b f = f t := by
  unfold branch
  split
  · exact ⟨b, fun _ => rfl, rfl⟩
  · rcases le_total (f false) (f true) with h | h
    · exact ⟨false, by tauto, min_eq_left h⟩
    · exact ⟨true, by tauto, min_eq_right h⟩

lemma branch_le {P : Prop} {b t : Bool} (f : Bool → ℝ) (h : P → t = b) :
    branch P b f ≤ f t := by
  unfold branch
  split
  · rename_i hp
    rw [h hp]
  · cases t
    · exact min_le_left _ _
    · exact min_le_right _ _

def trial (q : Bool) (f : Bool → ℝ) : ℝ := if q then f false else mix (f false) (f true)

@[simp] lemma trial_zero (f : Bool → ℝ) : trial true f = f false := rfl
@[simp] lemma trial_free (f : Bool → ℝ) : trial false f = mix (f false) (f true) := rfl

lemma trial_mono {q : Bool} {f g : Bool → ℝ}
    (h : ∀ b, (q = true → b = false) → f b ≤ g b) : trial q f ≤ trial q g := by
  cases q
  · exact mix_mono (h false (by simp)) (h true (by simp))
  · exact h false (by simp)

lemma trial_add (k : ℝ) (q : Bool) (f : Bool → ℝ) :
    trial q (fun b => k + f b) = k + trial q f := by
  cases q
  · exact mix_add _ _ _
  · rfl

lemma trial_neg (q : Bool) (f : Bool → ℝ) :
    trial q (fun b => -f b) = -trial q f := by
  cases q <;> simp [mix]
  ring

def value (R : V → V → Prop) : List V → Bool → (Finset V → ℝ) → ℝ
  | [], _, f => f ∅
  | x :: xs, q, f =>
    trial q fun b =>
      branch (Link R x xs) b fun t => value R xs t (fun s => f (put x b s))

@[simp] lemma value_nil (q : Bool) (f : Finset V → ℝ) : value R [] q f = f ∅ := rfl

lemma value_step (R : V → V → Prop) (x : V) (xs : List V) (q : Bool) (f : Finset V → ℝ) :
    ∃ t : Bool → Bool, (∀ b, Link R x xs → t b = b) ∧
      value R (x :: xs) q f =
        trial q (fun b => value R xs (t b) (fun s => f (put x b s))) := by
  choose t ht he using fun b => branch_eq (Link R x xs) b
    (fun z => value R xs z (fun s => f (put x b s)))
  exact ⟨t, ht, by simp only [value, he]⟩

lemma value_link (h : Link R x xs) (q : Bool) (f : Finset V → ℝ) :
    value R (x :: xs) q f =
      trial q (fun b => value R xs b (fun s => f (put x b s))) := by
  simp only [value, branch, h, ↓reduceIte]

lemma value_mono {f g : Finset V → ℝ} (h : ∀ s, Draw R xs q s → f s ≤ g s) :
    value R xs q f ≤ value R xs q g := by
  induction xs generalizing f g q with
  | nil => exact h ∅ (.nil q)
  | cons x xs ih =>
    obtain ⟨t, ht, hg⟩ := value_step R x xs q g
    rw [hg, value]
    apply trial_mono
    intro b hb
    refine (branch_le _ (ht b)).trans (ih ?_)
    exact fun s hs => h _ (.cons hb (ht b) hs)

lemma value_const (R : V → V → Prop) (xs : List V) (q : Bool) (k : ℝ) :
    value R xs q (fun _ => k) = k := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨t, _, e⟩ := value_step R x xs q (fun _ => k)
    rw [e]
    cases q <;> simp [ih]

lemma value_add (R : V → V → Prop) (xs : List V) (q : Bool) (f : Finset V → ℝ) (k : ℝ) :
    value R xs q (fun s => k + f s) = k + value R xs q f := by
  induction xs generalizing q f with
  | nil => rfl
  | cons x xs ih =>
    rw [value, value, ← trial_add]
    congr 1
    funext b
    simp only [ih, branch]
    split <;> simp [min_add_add_left]

def worst (R : V → V → Prop) (xs : List V) (f : Finset V → ℝ) : ℝ :=
  min (value R xs false f) (value R xs true f)

lemma worst_le (R : V → V → Prop) (xs : List V) (f : Finset V → ℝ) (q : Bool) :
    worst R xs f ≤ value R xs q f := by
  cases q
  · exact min_le_left _ _
  · exact min_le_right _ _

lemma worst_eq (R : V → V → Prop) (xs : List V) (f : Finset V → ℝ) :
    ∃ q, worst R xs f = value R xs q f := by
  rcases le_total (value R xs false f) (value R xs true f) with h | h
  · exact ⟨false, min_eq_left h⟩
  · exact ⟨true, min_eq_right h⟩

end Average

section Interleave

variable {V : Type u} [DecidableEq V]
variable {C R S : V → V → Prop} {x y z : V} {xs ys : List V}

def Avoid (C : V → V → Prop) (s t : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ t, ¬ C x y

def Test (C R S : V → V → Prop) (xs ys : List V) (q w : Bool) (f g : Finset V → ℝ) :=
  ∀ s t, Draw R xs q s → Draw S ys w t → Avoid C s t → 0 ≤ f s + g t

def Paired (C R S : V → V → Prop) (xs ys : List V) : Prop :=
  ∀ q w f g, Test C R S xs ys q w f g → 0 ≤ value R xs q f + value S ys w g

lemma Test.swap (sym : ∀ i j, C i j → C j i)
    {q w : Bool} {f g : Finset V → ℝ} (h : Test C R S xs ys q w f g) :
    Test C S R ys xs w q g f := by
  intro t s ht hs hav
  rw [add_comm]
  exact h s t hs ht fun i hi j hj hij => hav j hj i hi (sym _ _ hij)

lemma Paired.swap (sym : ∀ i j, C i j → C j i) (h : Paired C R S xs ys) :
    Paired C S R ys xs := by
  intro w q g f test
  rw [add_comm]
  exact h q w f g (test.swap sym)

lemma paired_nil (C R S : V → V → Prop) (ys : List V) : Paired C R S [] ys := by
  intro q w f g h
  have hh : value S ys w (fun _ => -f ∅) ≤ value S ys w g := by
    refine value_mono fun t ht => ?_
    linarith [h ∅ t (.nil _) ht (by simp [Avoid])]
  rw [value_const] at hh
  rw [value_nil]
  linarith

lemma paired_drop {q w : Bool} {f g : Finset V → ℝ}
    (tail : Paired C R S xs ys)
    (skip : q = true ∨ ∀ j ∈ ys, ¬ C x j)
    (h : Test C R S (x :: xs) ys q w f g) :
    0 ≤ value R (x :: xs) q f + value S ys w g := by
  obtain ⟨t, ht, e⟩ := value_step R x xs q f
  rw [e]
  have sub (b : Bool) (hb : q = true → b = false) :
      0 ≤ value R xs (t b) (fun s => f (put x b s)) + value S ys w g := by
    refine tail _ _ _ _ fun u v hu hv huv => h _ v (.cons hb (ht b) hu) hv ?_
    intro i hi j hj
    rcases mem_put.mp hi with ⟨rfl, e'⟩ | hi
    · rcases skip with hq | none
      · simp [hb hq] at e'
      · exact none j (hv.mem hj)
    · exact huv i hi j hj
  cases q
  · rw [trial_free, ← mix_same (value S ys w g)]
    exact both_nonneg (sub false (by simp)) (sub true (by simp))
  · exact sub false (by simp)

lemma paired_single {f g : Finset V → ℝ}
    (tail : Paired C R S xs ys)
    (hx : ∀ j ∈ ys, ¬ C x j) (hy : ∀ i ∈ xs, ¬ C i y)
    (h : Test C R S (x :: xs) (y :: ys) false false f g) :
    0 ≤ value R (x :: xs) false f + value S (y :: ys) false g := by
  obtain ⟨t, ht, e⟩ := value_step R x xs false f
  obtain ⟨u, hu, d⟩ := value_step S y ys false g
  have sub (b c : Bool) (safe : b = true → c ≠ true) :
      0 ≤ value R xs (t b) (fun s => f (put x b s)) +
          value S ys (u c) (fun s => g (put y c s)) := by
    refine tail _ _ _ _ fun l m hl hm hlm =>
      h _ _ (.cons (by simp) (ht b) hl) (.cons (by simp) (hu c) hm) ?_
    intro i hi j hj
    rcases mem_put.mp hi with ⟨rfl, e₁⟩ | hi <;>
      rcases mem_put.mp hj with ⟨rfl, e₂⟩ | hj
    · exact (safe e₁ e₂).elim
    · exact hx _ (hm.mem hj)
    · exact hy _ (hl.mem hi)
    · exact hlm _ hi _ hj
  rw [e, d, trial_free, trial_free]
  exact disjoint_nonneg (sub false false (by simp)) (sub true false (by simp))
    (sub false true (by simp))

def recode (x z : V) (s : Finset V) : Finset V := if z ∈ s then s else insert x s

lemma value_recode (hz : z ∉ xs) (hr : R x z) (f : Finset V → ℝ) :
    value R (x :: z :: xs) false f =
      mix (value R (z :: xs) false (fun s => f (recode x z s)))
          (value R (z :: xs) true f) := by
  rw [value_link (link_cons.mpr hr), trial_free]
  simp only [put0, put1, value, trial_zero, trial_free]
  have e (q : Bool) :
      value R xs q (fun s => f (recode x z s)) =
      value R xs q (fun s => f (insert x s)) := by
    have hh (s) (hs : Draw R xs q s) : f (recode x z s) = f (insert x s) :=
      by simp [recode, show z ∉ s from fun h => hz (hs.mem h)]
    exact le_antisymm (value_mono fun s hs => (hh s hs).le)
      (value_mono fun s hs => (hh s hs).ge)
  simp only [e, show ∀ s, recode x z (insert z s) = insert z s from by simp [recode]]
  exact golden_mix _ _ _

lemma Draw.relax {q : Bool} {s : Finset V} (hs : Draw R xs q s) : Draw R xs false s := by
  cases hs with
  | nil => exact .nil _
  | cons _ step tail => exact .cons (by simp) step tail

lemma paired_triple {f g : Finset V → ℝ}
    (tail : Paired C R S (z :: xs) ys) (hz : z ∉ xs) (hr : R x z)
    (hx : ∀ j ∈ ys, ¬ C x j) (hy : ∀ i ∈ xs, ¬ C i y)
    (h : Test C R S (x :: z :: xs) (y :: ys) false false f g) :
    0 ≤ value R (x :: z :: xs) false f + value S (y :: ys) false g := by
  obtain ⟨u, hu, d⟩ := value_step S y ys false g
  rw [value_recode hz hr, d, trial_free]
  apply both_nonneg
  · apply tail
    intro l m hl hm hlm
    have dl : Draw R (x :: z :: xs) false (recode x z l) := by
      unfold recode
      split
      · exact .cons (b := false) (by simp) (by simp) hl
      · rename_i hnot
        exact .cons (b := true) (by simp) (by simp) (hl.force_of_absent hnot)
    refine h _ _ dl (.cons (by simp) (hu false) hm) ?_
    simp only [put0]
    intro i hi j hj
    unfold recode at hi
    split at hi
    · exact hlm i hi j hj
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hx _ (hm.mem hj)
      · exact hlm _ hi _ hj
  · apply tail
    intro l m hl hm hlm
    refine h _ _ (.cons (b := false) (by simp) (by simp) hl.relax)
      (.cons (by simp) (hu true) hm) ?_
    simp only [put1]
    intro i hi j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hy i ((List.mem_cons.mp (hl.mem hi)).resolve_left
        (fun e => hl.forced hz (e ▸ hi)))
    · exact hlm _ hi _ hj

end Interleave

section Interface

variable {V : Type u} {C R S : V → V → Prop} {x y : V} {xs ys : List V}

def Fans (C R : V → V → Prop) (xs ys : List V) : Prop :=
  ∀ x l, (x :: l) <:+ xs → ∀ y ∈ ys, C x y →
    ∀ z ∈ l, C z y → ∃ t, l = z :: t ∧ R x z ∧ ∀ i ∈ t, ¬ C i y

structure Interface (C R S : V → V → Prop) (xs ys : List V) : Prop where
  sym : ∀ i j, C i j → C j i
  nodupL : xs.Nodup
  nodupR : ys.Nodup
  left : Fans C R xs ys
  right : Fans C S ys xs
  order : ∀ x l, (x :: l) <:+ xs → ∀ y m, (y :: m) <:+ ys →
    ∀ z ∈ l, ∀ w ∈ m, C x w → C z y → False

lemma Interface.swap (h : Interface C R S xs ys) : Interface C S R ys xs := by
  refine ⟨h.sym, h.nodupR, h.nodupL, h.right, h.left, ?_⟩
  intro y m hy x l hx w hw z hz hyz hwx
  exact h.order x l hx y m hy z hz w hw (h.sym _ _ hwx) (h.sym _ _ hyz)

lemma Interface.drop (h : Interface C R S (x :: xs) ys) : Interface C R S xs ys := by
  have s := List.suffix_cons x xs
  refine ⟨h.sym, h.nodupL.of_cons, h.nodupR, ?_, ?_, ?_⟩
  · exact fun i l hi => h.left i l (hi.trans s)
  · exact fun i l hi j hj => h.right i l hi j (s.subset hj)
  · exact fun i l hi => h.order i l (hi.trans s)

lemma Interface.tail (h : Interface C R S xs (y :: ys)) : Interface C R S xs ys :=
  h.swap.drop.swap

variable [DecidableEq V]

lemma Interface.lead (h : Interface C R S (x :: xs) (y :: ys))
    (p₁ : Paired C R S (x :: xs) ys) (p₂ : Paired C R S xs (y :: ys))
    (p₃ : Paired C R S xs ys) (hx : ∀ j ∈ ys, ¬ C x j)
    (q w : Bool) (f g : Finset V → ℝ) (t : Test C R S (x :: xs) (y :: ys) q w f g) :
    0 ≤ value R (x :: xs) q f + value S (y :: ys) w g := by
  by_cases hq : q = true
  · exact paired_drop p₂ (.inl hq) t
  by_cases hw : w = true
  · rw [add_comm]
    exact paired_drop (p₁.swap h.sym) (.inl hw) (t.swap h.sym)
  by_cases e : C x y
  · have eq : q = false := by cases q <;> simp_all
    have ew : w = false := by cases w <;> simp_all
    subst q w
    by_cases hy : ∀ i ∈ xs, ¬ C i y
    · exact paired_single p₃ hx hy t
    push Not at hy
    obtain ⟨z, hz, he⟩ := hy
    obtain ⟨l, rfl, hr, hl⟩ := h.left x xs (List.suffix_refl _) y (by simp) e z hz he
    exact paired_triple p₃ h.nodupL.of_cons.notMem hr hx hl t
  · exact paired_drop p₂ (.inr (by simpa using And.intro e hx)) t

theorem Interface.paired (h : Interface C R S xs ys) : Paired C R S xs ys := by
  suffices ∀ n : ℕ, ∀ l m : List V, l.length + m.length ≤ n →
      Interface C R S l m → Paired C R S l m from
    this _ _ _ le_rfl h
  intro n
  induction n with
  | zero =>
    intro l m hn _
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hl]
    exact paired_nil _ _ _ _
  | succ n ih =>
    rintro (_|⟨x,l⟩) (_|⟨y,m⟩) hn H
    · exact paired_nil _ _ _ _
    · exact paired_nil _ _ _ _
    · exact (paired_nil C S R _).swap H.sym
    simp only [List.length_cons] at hn
    have p₁ := ih (x :: l) m (by simp only [List.length_cons]; omega) H.tail
    have p₂ := ih l (y :: m) (by simp only [List.length_cons]; omega) H.drop
    have p₃ := ih l m (by omega) H.drop.tail
    intro q w f g t
    by_cases hx : ∀ j ∈ m, ¬ C x j
    · exact H.lead p₁ p₂ p₃ hx _ _ _ _ t
    push Not at hx
    obtain ⟨j, hj, e⟩ := hx
    have hy : ∀ i ∈ l, ¬ C y i := fun i hi e' =>
      H.order x l (List.suffix_refl _) y m (List.suffix_refl _) i hi j hj e (H.sym _ _ e')
    rw [add_comm]
    exact H.swap.lead (p₂.swap H.sym) (p₁.swap H.sym) (p₃.swap H.sym) hy _ _ _ _ (t.swap H.sym)

end Interface

section Boundary

variable {V : Type u} {R : V → V → Prop} {x : V} {xs ys : List V}

def Apart (R : V → V → Prop) (xs ys : List V) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, ¬ R x y

lemma Apart.cons (h : Apart R (x :: xs) ys) : Apart R xs ys :=
  fun i hi => h i (List.mem_cons_of_mem _ hi)

lemma Apart.append {zs : List V} (h : Apart R xs ys) (k : Apart R xs zs) :
    Apart R xs (ys ++ zs) := by
  intro i hi j hj
  rcases List.mem_append.mp hj with hj | hj
  · exact h i hi j hj
  · exact k i hi j hj

def Short (R : V → V → Prop) (xs : List V) : Prop :=
  ∀ i l, (i :: l) <:+ xs → ∀ j ∈ l, R i j → ∃ t, l = j :: t

lemma Short.cons (h : Short R (x :: xs)) : Short R xs :=
  fun i l hi => h i l (hi.trans (List.suffix_cons _ _))

def solid (_ _ : V) : Prop := True

variable [DecidableEq V]

@[simp] lemma worst_nil (R : V → V → Prop) (f : Finset V → ℝ) :
    worst R [] f = f ∅ := by simp [worst]

lemma worst_mono {f g : Finset V → ℝ}
    (h : ∀ s, (∀ i ∈ s, i ∈ xs) → f s ≤ g s) :
    worst R xs f ≤ worst R xs g := by
  obtain ⟨q, hq⟩ := worst_eq R xs g
  rw [hq]
  exact (worst_le _ _ _ q).trans (value_mono fun s hs => h s fun _ => hs.mem)

lemma worst_add (R : V → V → Prop) (xs : List V) (f : Finset V → ℝ) (k : ℝ) :
    worst R xs (fun s => k + f s) = k + worst R xs f := by
  simp only [worst, value_add, min_add_add_left]

lemma put_union (x : V) (b : Bool) (s t : Finset V) :
    put x b s ∪ t = put x b (s ∪ t) := by cases b <;> simp

lemma value_cat (h : Apart R (x :: xs) ys) (q : Bool) (f : Finset V → ℝ) :
    value R ((x :: xs) ++ ys) q f =
      value R (x :: xs) q (fun s => worst R ys (fun t => f (s ∪ t))) := by
  induction xs generalizing x q f with
  | nil =>
    have no : ¬ Link R x ys := by
      rintro ⟨y, t, rfl, he⟩
      exact h x (by simp) y (by simp) he
    simp only [List.cons_append, List.nil_append, value, branch, no, link_nil, ↓reduceIte,
      worst, min_self, put_union, Finset.empty_union]
  | cons z zs ih =>
    rw [List.cons_append, value, value]
    congr 1
    funext b
    have hl : Link R x ((z :: zs) ++ ys) ↔ Link R x (z :: zs) := by simp
    simp only [hl]
    congr 1
    funext t
    rw [ih h.cons]
    simp only [put_union]

theorem worst_cat (h : Apart R xs ys) (f : Finset V → ℝ) :
    worst R (xs ++ ys) f = worst R xs (fun s => worst R ys (fun t => f (s ∪ t))) := by
  cases xs with
  | nil => simp
  | cons x xs =>
    unfold worst
    rw [value_cat h, value_cat h (q := true)]
    rfl

lemma row_step (x : V) (xs : List V) (q : Bool) (f : Finset V → ℝ) :
    value solid (x :: xs) q f =
      trial q (fun b => value solid xs b (fun s => f (put x b s))) := by
  cases xs
  · simp [value, branch]
  · exact value_link (link_cons.mpr trivial) q f

lemma row_neg (xs : List V) (q : Bool) (f : Finset V → ℝ) :
    value solid xs q (fun s => -f s) = -value solid xs q f := by
  induction xs generalizing q f with
  | nil => rfl
  | cons x xs ih =>
    rw [row_step, row_step, ← trial_neg]
    congr 1
    funext b
    exact ih _ _

lemma row_sum (xs : List V) (q : Bool) (f g : Finset V → ℝ) :
    value solid xs q (fun s => f s + g s) =
      value solid xs q f + value solid xs q g := by
  induction xs generalizing q f g with
  | nil => rfl
  | cons x xs ih =>
    rw [row_step, row_step x xs q f, row_step x xs q g]
    cases q <;> simp only [trial_zero, trial_free, ih, mix]
    ring

lemma row_card (hn : xs.Nodup) :
    p * xs.length ≤ value solid xs false (fun s => s.card) ∧
    p * xs.length - p ≤ value solid xs true (fun s => s.card) := by
  induction xs with
  | nil => simp [p_pos.le]
  | cons x xs ih =>
    obtain ⟨hf, ht⟩ := ih hn.of_cons
    have h1 : value solid xs true (fun s => (s.card : ℝ) + 1) ≤
        value solid xs true (fun s => (↑(insert x s : Finset V).card : ℝ)) := by
      apply value_mono
      intro s hs
      have hx : x ∉ s := fun ha => hn.notMem (hs.mem ha)
      simp [Finset.card_insert_of_notMem hx]
    simp_rw [add_comm _ (1 : ℝ)] at h1
    rw [value_add] at h1
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, row_step, trial_free, trial_zero,
      put0, put1]
    constructor
    · refine le_trans ?_ (mix_mono hf ((add_le_add_right ht 1).trans h1))
      unfold mix
      nlinarith [congrArg (fun z => z * (p * xs.length)) a_add_r, p_stationary]
    · linarith

lemma put_filter (P : V → Prop) [DecidablePred P] (x : V) (b : Bool) (s : Finset V) :
    (put x b s).filter P = if P x then put x b (s.filter P) else s.filter P := by
  by_cases hx : P x <;> cases b <;> simp [hx, Finset.filter_insert]

theorem row_filter (P : V → Prop) [DecidablePred P] (h : Short R xs)
    (q : Bool) (f : Finset V → ℝ) :
    worst R (xs.filter (fun x => decide (P x))) f ≤
      value solid xs q (fun s => f (s.filter P)) := by
  let keep := fun x => decide (P x)
  suffices ∀ K : Prop, (K → ∃ x l, xs = x :: l ∧ P x) →
      branch K q (fun t => value R (xs.filter keep) t f) ≤
        value solid xs q (fun s => f (s.filter P)) by
    simpa only [branch, ↓reduceIte, worst, keep] using this False (by simp)
  induction xs generalizing q f with
  | nil => intro K _; simp [branch]
  | cons x xs ih =>
    intro K hk
    rw [row_step]
    by_cases hx : P x
    · have he : (x :: xs).filter keep = x :: xs.filter keep := by simp [keep, hx]
      refine (branch_le _ (t := q) (by simp)).trans ?_
      rw [he, value]
      apply trial_mono
      intro c _
      simp only [put_filter, hx, ↓reduceIte]
      apply ih h.cons c (fun s => f (put x c s))
      rintro ⟨z, l, ez, hxz⟩
      have hz : z ∈ xs.filter keep := by rw [ez]; simp
      obtain ⟨hz', hp⟩ := List.mem_filter.mp hz
      obtain ⟨t, ht⟩ := h x xs (List.suffix_refl _) z hz' hxz
      exact ⟨z, t, ht, of_decide_eq_true hp⟩
    · have he : (x :: xs).filter keep = xs.filter keep := by simp [keep, hx]
      have hK : ¬K := by
        intro hK
        obtain ⟨y, l, ey, hy⟩ := hk hK
        exact hx ((List.cons.inj ey).1.symm ▸ hy)
      rw [he]
      have hsub (c : Bool) :
          worst R (xs.filter keep) f ≤
            value solid xs c (fun s => f ((put x c s).filter P)) := by
        simp only [put_filter, hx, ↓reduceIte]
        simpa only [branch, ↓reduceIte, worst] using ih h.cons c f False (by simp)
      simp only [branch, hK, ↓reduceIte]
      cases q
      · rw [trial_free]
        exact (mix_same _).ge.trans (mix_mono (hsub false) (hsub true))
      · exact hsub false

end Boundary

section Transition

open Classical

variable {V : Type u} [DecidableEq V]
variable {C R : V → V → Prop} {D L M H : List V} {U W : Finset V}

lemma Draw.independent {q : Bool} {s : Finset V}
    (sym : ∀ i j, C i j → C j i) (irr : ∀ i, ¬ C i i)
    (hn : D.Nodup) (hs : Short C D) (h : Draw solid D q s) : Avoid C s s := by
  induction h with
  | nil => simp [Avoid]
  | @cons x xs q b t s start step tail ih =>
    have ht := ih hn.of_cons hs.cons
    have ne (hb : b = true) (j : V) (hj : j ∈ s) : ¬ C x j := by
      intro hxj
      obtain ⟨l, rfl⟩ := hs x xs (List.suffix_refl _) j (tail.mem hj) hxj
      have et : t = true := (step (link_cons.mpr trivial)).trans hb
      subst t
      exact tail.forced hn.of_cons.notMem hj
    intro i hi j hj
    rcases mem_put.mp hi with ⟨rfl, e⟩ | his <;>
      rcases mem_put.mp hj with ⟨rfl, e'⟩ | hjs
    · exact irr _
    · exact ne e _ hjs
    · exact fun h => ne e' _ his (sym _ _ h)
    · exact ht _ his _ hjs

def seen (C : V → V → Prop) (W : Finset V) (i : V) := ∃ j ∈ W, C i j

def outgoing (C : V → V → Prop) (W : Finset V) (D : List V) : List V :=
  D.filter fun i => decide (seen C W i)

omit [DecidableEq V] in
@[simp] lemma mem_outgoing {i : V} : i ∈ outgoing C W D ↔ i ∈ D ∧ seen C W i := by
  simp [outgoing]

def choices (C : V → V → Prop) (U b : Finset V) : Finset (Finset V) :=
  U.powerset.filter fun s => Avoid C s s ∧ Avoid C b s

def best (C : V → V → Prop) (U b : Finset V) : ℝ :=
  ((choices C U b).sup Finset.card : ℕ)

omit [DecidableEq V] in
lemma best_le_witness (C : V → V → Prop) (U b : Finset V) :
    ∃ s ⊆ U, Avoid C s s ∧ Avoid C b s ∧ best C U b = s.card := by
  have ne : (choices C U b).Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [Avoid]⟩⟩
  obtain ⟨s, hs, he⟩ := Finset.exists_mem_eq_sup _ ne Finset.card
  obtain ⟨hu, ha, hb⟩ := Finset.mem_filter.mp hs
  exact ⟨s, Finset.mem_powerset.mp hu, ha, hb, congrArg Nat.cast he⟩

omit [DecidableEq V] in
lemma le_best {b s : Finset V} (hu : s ⊆ U) (ha : Avoid C s s) (hb : Avoid C b s) :
    (s.card : ℝ) ≤ best C U b := by
  have hs : s ∈ choices C U b := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu, ha, hb⟩
  unfold best
  exact_mod_cast (Finset.le_sup (f := Finset.card) hs)

structure Update (C R : V → V → Prop) (D L M H : List V) (W : Finset V) : Prop where
  irr : ∀ i, ¬ C i i
  fresh : ∀ i ∈ D, i ∉ W
  inside : Short C D
  links : Short R D
  incoming : Interface C R solid M D
  leftClear : Apart C L D
  rightClear : Apart C H D
  finished : ∀ i ∈ M, ∀ j ∈ W, ¬ C i j
  lm : Apart R L M
  mh : Apart R M H
  lh : Apart R L H
  ld : Apart R L (outgoing C W D)
  dh : Apart R (outgoing C W D) H

namespace Update

lemma combine (u : Update C R D L M H W) {l m h d : Finset V}
    (hl : ∀ i ∈ l, i ∈ L) (hm : ∀ i ∈ m, i ∈ M) (hh : ∀ i ∈ h, i ∈ H)
    (hd : Draw solid D false d) (safe : Avoid C m d) :
    (d.card : ℝ) + best C W (l ∪ (d.filter (seen C W) ∪ h)) ≤
      best C (D.toFinset ∪ W) (l ∪ (m ∪ h)) := by
  have hd' := hd.independent u.incoming.sym u.irr u.incoming.nodupR u.inside
  obtain ⟨s, hs, hs', hb, e⟩ := best_le_witness C W (l ∪ (d.filter (seen C W) ∪ h))
  have ds : Disjoint d s := Finset.disjoint_left.mpr fun _ hi hj =>
    u.fresh _ (hd.mem hi) (hs hj)
  have sep : Avoid C d s := by
    intro i hi j hj hij
    have keep : seen C W i := ⟨j, hs hj, hij⟩
    exact hb i (by simp [hi, keep]) j hj hij
  rw [e, ← Nat.cast_add, ← Finset.card_union_of_disjoint ds]
  apply le_best
  · exact Finset.union_subset_union (fun _ hi => List.mem_toFinset.mpr (hd.mem hi)) hs
  · intro i hi j hj
    rcases Finset.mem_union.mp hi with hi | hi <;> rcases Finset.mem_union.mp hj with hj | hj
    · exact hd' i hi j hj
    · exact sep i hi j hj
    · exact fun he => sep _ hj _ hi (u.incoming.sym _ _ he)
    · exact hs' i hi j hj
  · intro i hi j hj
    simp only [Finset.mem_union] at hi hj
    rcases hi with hi | hi | hi <;> rcases hj with hj | hj
    · exact u.leftClear i (hl _ hi) j (hd.mem hj)
    · exact hb i (by simp [hi]) j hj
    · exact safe i hi j hj
    · exact u.finished i (hm _ hi) j (hs hj)
    · exact u.rightClear i (hh _ hi) j (hd.mem hj)
    · exact hb i (by simp [hi]) j hj

lemma middle (u : Update C R D L M H W) {l : Finset V} (hl : ∀ i ∈ l, i ∈ L) :
    p * D.length + worst R (outgoing C W D)
      (fun d => worst R H (fun h => best C W (l ∪ (d ∪ h)))) ≤
    worst R M (fun m => worst R H (fun h => best C (D.toFinset ∪ W) (l ∪ (m ∪ h)))) := by
  let f (m : Finset V) := worst R H (fun h => best C (D.toFinset ∪ W) (l ∪ (m ∪ h)))
  let g (d : Finset V) := worst R H (fun h => best C W (l ∪ (d ∪ h)))
  obtain ⟨q, hq⟩ := worst_eq R M f
  have test : Test C R solid M D q false f
      (fun d => -((d.card : ℝ) + g (d.filter (seen C W)))) := by
    intro m d hm hd safe
    rw [← sub_eq_add_neg, sub_nonneg]
    unfold f g
    rw [← worst_add]
    apply worst_mono
    exact fun _ hh => u.combine hl (fun _ => hm.mem) hh hd safe
  have he := u.incoming.paired _ _ _ _ test
  rw [row_neg, row_sum, ← sub_eq_add_neg, sub_nonneg, ← hq] at he
  exact (add_le_add (row_card u.incoming.nodupR).1
    (row_filter (seen C W) u.links false g)).trans he

theorem pay (u : Update C R D L M H W) :
    p * D.length + worst R (L ++ (outgoing C W D ++ H)) (best C W) ≤
    worst R (L ++ (M ++ H)) (best C (D.toFinset ∪ W)) := by
  rw [worst_cat (u.ld.append u.lh), worst_cat (u.lm.append u.lh), ← worst_add]
  apply worst_mono
  intro l hl
  rw [worst_cat u.dh, worst_cat u.mh]
  exact u.middle hl

end Update

end Transition

section Setting

structure Frame (V : Type u) where
  x : V → ℝ
  y : V → ℝ
  k : ℝ
  pos : 0 < k
  half : k < 1 / 2
  Touch : V → V → Prop
  Step : V → V → Prop
  touch_symm : ∀ i j, Touch i j → Touch j i
  no_loop : ∀ i, ¬ Touch i i
  gap : ∀ {i j}, Step i j → x i + 1 ≤ x j
  flat : ∀ {i j}, Step i j → |y j - y i| ≤ x j - x i
  right : ∀ {i j l}, Step i j → Step i l → j = l
  left : ∀ {i j l}, Step j i → Step l i → j = l
  short : ∀ {i j}, Touch i j → x j < x i + 2
  narrow : ∀ {i j}, Touch i j → 1 < y j - y i → |x j - x i| ≤ 2 * k
  lean : ∀ {i j}, Touch i j → 1 < y j - y i → x i ≠ x j
  cases : ∀ {i j}, Touch i j → Step i j ∨ Step j i ∨
    (Touch i j ∧ 1 < y j - y i) ∨ (Touch j i ∧ 1 < y i - y j)
  upper : ∀ {i j l}, Touch i j → 1 < y j - y i → Touch i l → 1 < y l - y i →
    x j < x l → Step j l
  lower : ∀ {i j l}, Touch j i → 1 < y i - y j → Touch l i → 1 < y i - y l →
    x j < x l → Step j l
  upper_x : ∀ {i j l}, Touch i j → 1 < y j - y i → Touch i l → 1 < y l - y i →
    j ≠ l → x j ≠ x l
  lower_x : ∀ {i j l}, Touch j i → 1 < y i - y j → Touch l i → 1 < y i - y l →
    j ≠ l → x j ≠ x l
  site_site : ∀ {i j t}, i ≠ j → |t - x i| ≤ k → |t - x j| ≤ k → y i ≠ y j
  step_site : ∀ {i j l t}, Step i j → l ≠ i → l ≠ j → x i ≤ t → t ≤ x j → |t - x l| ≤ k →
    height x y i j t ≠ y l
  step_step : ∀ {i j l m t}, Step i j → Step l m → i ≠ l → i ≠ m → j ≠ l → j ≠ m →
    x i ≤ t → t ≤ x j → x l ≤ t → t ≤ x m → height x y i j t ≠ height x y l m t
  touch_site : ∀ {i j l t}, Touch i j → x i ≠ x j → l ≠ i → l ≠ j →
    t ∈ Set.uIcc (x i) (x j) → |t - x l| ≤ k → height x y i j t ≠ y l
  touch_step : ∀ {i j l m t}, Touch i j → x i ≠ x j → Step l m →
    i ≠ l → i ≠ m → j ≠ l → j ≠ m → t ∈ Set.uIcc (x i) (x j) → x l ≤ t → t ≤ x m →
    height x y i j t ≠ height x y l m t
  wedge : ∀ {i j l} {d e s : ℝ}, Touch i j → l ≠ i → d ^ 2 = 1 → e ^ 2 = 1 →
    0 < d * (x j - x i) → d * (x j - x i) ≤ 2 * k → 1 < e * (y j - y i) →
    0 ≤ s → 2 * s ≤ d * (x j - x i) → d * (x l - x i) = s + k → -s ≤ e * (y l - y i) →
    e * (y l - y i) * (d * (x j - x i)) ≤ e * (y j - y i) * s → False

variable {V : Type u}

namespace Frame

variable (F : Frame V)

def Rise (i j : V) : Prop := F.Touch i j ∧ 1 < F.y j - F.y i
def Share (i j : V) : Prop := ∃ l, F.Rise i l ∧ F.Rise j l

variable {F} {i j k : V}

lemma Step.gap (h : F.Step i j) : F.x i + 1 ≤ F.x j := Frame.gap F h
lemma Step.lt (h : F.Step i j) : F.x i < F.x j := by linarith [h.gap]
lemma Step.flat (h : F.Step i j) : |F.y j - F.y i| ≤ F.x j - F.x i := Frame.flat F h
lemma Step.right (a : F.Step i j) (b : F.Step i k) : j = k := Frame.right F a b
lemma Step.left (a : F.Step j i) (b : F.Step k i) : j = k := Frame.left F a b
lemma Touch.symm (e : F.Touch i j) : F.Touch j i := F.touch_symm _ _ e
lemma Touch.cases (h : F.Touch i j) :
    F.Step i j ∨ F.Step j i ∨ F.Rise i j ∨ F.Rise j i := Frame.cases F h
lemma Touch.ne (e : F.Touch i j) : i ≠ j := by
  rintro rfl
  exact F.no_loop i e

lemma Rise.upper (u : F.Rise i j) (v : F.Rise i k) (h : F.x j < F.x k) : F.Step j k :=
  F.upper u.1 u.2 v.1 v.2 h

lemma Rise.lower (u : F.Rise j i) (v : F.Rise k i) (h : F.x j < F.x k) : F.Step j k :=
  F.lower u.1 u.2 v.1 v.2 h

lemma Rise.upper_x (u : F.Rise i j) (v : F.Rise i k) (h : j ≠ k) : F.x j ≠ F.x k :=
  F.upper_x u.1 u.2 v.1 v.2 h

lemma Rise.lower_x (u : F.Rise j i) (v : F.Rise k i) (h : j ≠ k) : F.x j ≠ F.x k :=
  F.lower_x u.1 u.2 v.1 v.2 h

lemma Rise.narrow (h : F.Rise i j) : |F.x j - F.x i| ≤ 2 * F.k := F.narrow h.1 h.2

end Frame

end Setting

section Tracks

variable {V : Type u} {F : Frame V} {D : List V} {i j : V}

def Spaced (F : Frame V) (D : List V) := D.Pairwise fun i j => F.x i + 1 ≤ F.x j

lemma spaced_chain (h : D.IsChain F.Step) : Spaced F D := by
  induction D with
  | nil => exact List.Pairwise.nil
  | cons i D ih =>
    cases D with
    | nil => exact List.pairwise_singleton _ _
    | cons j D =>
      obtain ⟨e, he⟩ := List.isChain_cons_cons.mp h
      have t := ih he
      refine List.pairwise_cons.mpr ⟨?_, t⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact e.gap
      · have := List.rel_of_pairwise_cons t hk
        linarith [e.gap]

lemma Spaced.nodup (h : Spaced F D) : D.Nodup := by
  apply List.Pairwise.imp _ h
  intro i j e a
  subst j
  linarith

lemma Spaced.gap (h : Spaced F D) (hi : i ∈ D) (hj : j ∈ D) (ne : i ≠ j) :
    F.x i + 1 ≤ F.x j ∨ F.x j + 1 ≤ F.x i := by
  induction D with
  | nil => simp at hi
  | cons k D ih =>
    obtain ⟨hk, hD⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hi with rfl | hx <;> rcases List.mem_cons.mp hj with rfl | hy
    · exact (ne rfl).elim
    · exact .inl (hk _ hy)
    · exact .inr (hk _ hx)
    · exact ih hD hx hy

lemma Spaced.short (h : Spaced F D) {R : V → V → Prop}
    (e : ∀ i j, R i j → F.x j < F.x i + 2) : Short R D := by
  intro i l hi j hj hij
  have t := List.Pairwise.sublist hi.sublist h
  cases l with
  | nil => simp at hj
  | cons k l =>
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨_, rfl⟩
    · have h₁ := List.rel_of_pairwise_cons t (List.mem_cons_self ..)
      have h₂ := List.rel_of_pairwise_cons (List.pairwise_cons.mp t).2 hj
      linarith [e _ _ hij]

lemma Spaced.touch (h : Spaced F D) : Short F.Touch D := by
  apply h.short
  exact fun i j e => F.short e

lemma Spaced.share (h : Spaced F D) : Short F.Share D := by
  apply h.short
  rintro i j ⟨k, a, b⟩
  obtain ⟨_, au⟩ := abs_le.mp a.narrow
  obtain ⟨bl, _⟩ := abs_le.mp b.narrow
  linarith [F.half]

lemma walk (F : Frame V) (U : Finset V) (a : V) (ha : a ∈ U) :
    ∃ t : List V, (a :: t).IsChain F.Step ∧ (∀ i ∈ a :: t, i ∈ U) ∧
      ∀ i ∈ a :: t, ∀ j ∈ U, F.Step i j → j ∈ a :: t := by
  classical
  induction U using Finset.strongInductionOn generalizing a with
  | _ U ih =>
    by_cases next : ∃ b ∈ U, F.Step a b
    · obtain ⟨b, hb, e⟩ := next
      have ne : b ≠ a := fun h => e.lt.ne (congrArg F.x h.symm)
      obtain ⟨t, ht, sub, closed⟩ :=
        ih _ (Finset.erase_ssubset ha) b (Finset.mem_erase.mpr ⟨ne, hb⟩)
      refine ⟨b :: t, List.isChain_cons_cons.mpr ⟨e, ht⟩, ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ha
        · exact (Finset.mem_erase.mp (sub _ hi)).2
      · intro i hi j hj p
        rcases List.mem_cons.mp hi with rfl | hi
        · exact List.mem_cons_of_mem _ (by simp [e.right p])
        · by_cases eq : j = a
          · simp [eq]
          · exact List.mem_cons_of_mem _ (closed _ hi _ (Finset.mem_erase.mpr ⟨eq,hj⟩) p)
    · refine ⟨[], List.isChain_singleton _, by simpa, ?_⟩
      intro i hi j hj p
      obtain rfl := List.mem_singleton.mp hi
      exact (next ⟨j,hj,p⟩).elim

lemma preceding {a : V} {t : List V} (h : (a :: t).IsChain F.Step)
    (hi : i ∈ t) : ∃ j ∈ a :: t, F.Step j i := by
  induction t generalizing a with
  | nil => simp at hi
  | cons b t ih =>
    obtain ⟨e, h⟩ := List.isChain_cons_cons.mp h
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨_, List.mem_cons_self .., e⟩
    obtain ⟨j,hj,p⟩ := ih h hi
    exact ⟨j,List.mem_cons_of_mem _ hj,p⟩

lemma component (F : Frame V) (U : Finset V) (hu : U.Nonempty) :
    ∃ D : List V, D ≠ [] ∧ D.IsChain F.Step ∧ (∀ i ∈ D, i ∈ U) ∧
      ∀ i ∈ D, ∀ j ∈ U, F.Step i j ∨ F.Step j i → j ∈ D := by
  obtain ⟨a, ha, min⟩ := Finset.exists_min_image U F.x hu
  obtain ⟨t, ht, sub, closed⟩ := walk F U a ha
  refine ⟨a :: t, by simp, ht, sub, ?_⟩
  intro i hi j hj e
  rcases e with e | e
  · exact closed _ hi _ hj e
  rcases List.mem_cons.mp hi with rfl | hi
  · exact ((min j hj).not_gt e.lt).elim
  obtain ⟨k,hk,p⟩ := preceding ht hi
  rwa [e.left p]

structure Tracks (F : Frame V) where
  row : V → List V
  mem : ∀ i, i ∈ row i
  chain : ∀ i, (row i).IsChain F.Step
  same : ∀ {i j}, j ∈ row i → row j = row i
  joined : ∀ {i j}, F.Step i j → row i = row j

lemma cover (F : Frame V) (U : Finset V) :
    ∃ r : V → List V, ∀ i ∈ U, i ∈ r i ∧ (r i).IsChain F.Step ∧
      (∀ j ∈ r i, j ∈ U ∧ r j = r i) ∧
      ∀ j ∈ U, F.Step i j ∨ F.Step j i → j ∈ r i := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hu
    · exact ⟨fun _ => [], by simp⟩
    obtain ⟨D, ne, ch, sub, closed⟩ := component F U hu
    have nd : D.toFinset.Nonempty := by
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil D ne
      exact ⟨_,List.mem_toFinset.mpr hi⟩
    have sd : D.toFinset ⊆ U := fun _ h => sub _ (List.mem_toFinset.mp h)
    obtain ⟨r, hr⟩ := ih _ (Finset.sdiff_ssubset sd nd)
    refine ⟨fun i => if i ∈ D then D else r i, ?_⟩
    intro i hi
    by_cases e : i ∈ D
    · simp only [e, ↓reduceIte]
      exact ⟨trivial, ch, fun j hj => ⟨sub j hj, by simp [hj]⟩, closed _ e⟩
    · simp only [e, ↓reduceIte]
      obtain ⟨mem, chain, same, step⟩ :=
        hr i (Finset.mem_sdiff.mpr ⟨hi, by simpa using e⟩)
      refine ⟨mem, chain, ?_, ?_⟩
      · intro j hj
        obtain ⟨hs, he⟩ := same j hj
        obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp hs
        have neg : j ∉ D := fun h => hn (List.mem_toFinset.mpr h)
        exact ⟨hu, by simp [neg, he]⟩
      · intro j hj p
        have hn : j ∉ D := fun h => e (closed _ h _ hi p.symm)
        exact step _ (Finset.mem_sdiff.mpr ⟨hj, by simpa using hn⟩) p

theorem tracks_exist [Fintype V] (F : Frame V) : Nonempty (Tracks F) := by
  obtain ⟨r,h⟩ := cover F Finset.univ
  have e i := h i (Finset.mem_univ _)
  exact ⟨⟨r, fun i => (e i).1, fun i => (e i).2.1, fun {i j} hj => ((e i).2.2.1 j hj).2,
    fun {i j} p => ((e i).2.2.1 j ((e i).2.2.2 j (Finset.mem_univ _) (.inl p))).2.symm⟩⟩

namespace Tracks
variable (T : Tracks F) {k : V}

lemma spaced (i : V) : Spaced F (T.row i) := spaced_chain (T.chain i)

lemma mem_iff : j ∈ T.row i ↔ T.row j = T.row i :=
  ⟨T.same, fun h => by rw [← h]; exact T.mem _⟩

lemma rise (e : F.Rise i j) : T.row i ≠ T.row j := by
  intro h
  have gap := (T.spaced j).gap (T.mem_iff.mpr h) (T.mem j) e.1.ne
  obtain ⟨a,b⟩ := abs_le.mp e.narrow
  rcases gap with h | h <;> linarith [F.half]

lemma upper (a : F.Rise i j) (b : F.Rise i k) : T.row j = T.row k := by
  by_cases h : j = k
  · exact congrArg _ h
  rcases lt_or_gt_of_ne (a.upper_x b h) with e | e
  · exact T.joined (a.upper b e)
  · exact (T.joined (b.upper a e)).symm

lemma lower (a : F.Rise j i) (b : F.Rise k i) : T.row j = T.row k := by
  by_cases h : j = k
  · exact congrArg _ h
  rcases lt_or_gt_of_ne (a.lower_x b h) with e | e
  · exact T.joined (a.lower b e)
  · exact (T.joined (b.lower a e)).symm

lemma share (e : F.Share i j) : T.row i = T.row j := by
  obtain ⟨_,a,b⟩ := e
  exact T.lower a b

end Tracks

end Tracks

section Plot

def Gentle (f : ℝ → ℝ) : Prop := ∀ s t, |f t - f s| ≤ |t - s|

lemma Gentle.cont {f : ℝ → ℝ} (h : Gentle f) : Continuous f := by
  refine Metric.continuous_iff.mpr fun b ε he => ⟨ε, he, ?_⟩
  intro a ha
  rw [Real.dist_eq] at ha ⊢
  exact (h b a).trans_lt ha

lemma Gentle.paste {f g : ℝ → ℝ} (hf : Gentle f) (hg : Gentle g) (u : ℝ)
    (hu : f u = g u) : Gentle (fun t => if t ≤ u then f t else g t) := by
  have bridge (s t : ℝ) (hs : s ≤ u) (ht : u ≤ t) : |g t - f s| ≤ |t - s| := by
    refine (abs_sub_le (g t) (g u) (f s)).trans ?_
    have a := hg u t
    have b := hf s u
    rw [hu] at b
    rw [abs_of_nonneg (sub_nonneg.mpr ht)] at a
    rw [abs_of_nonneg (sub_nonneg.mpr hs)] at b
    rw [abs_of_nonneg (sub_nonneg.mpr (hs.trans ht))]
    linarith
  intro s t
  dsimp only
  split_ifs with ht hs hs
  · exact hf s t
  · rw [abs_sub_comm, abs_sub_comm t]
    exact bridge t s ht (le_of_not_ge hs)
  · exact bridge s t hs (le_of_not_ge ht)
  · exact hg s t

structure Curve where
  lo : ℝ
  hi : ℝ
  y : ℝ → ℝ

def Curve.Here (c : Curve) (t : ℝ) : Prop := c.lo ≤ t ∧ t ≤ c.hi

variable {V : Type u} {F : Frame V} {i j : V} {D : List V} {c : Curve}

namespace Frame

def line (F : Frame V) (i j : V) (t : ℝ) : ℝ :=
  F.y i + (t - F.x i) * ((F.y j - F.y i) / (F.x j - F.x i))

@[simp] lemma line_start (F : Frame V) (i j : V) : F.line i j (F.x i) = F.y i := by
  simp [line]

lemma Step.finish (h : F.Step i j) : F.line i j (F.x j) = F.y j := by
  have e := (sub_pos.mpr h.lt).ne'
  unfold line
  field_simp
  ring

lemma line_diff (F : Frame V) (i j : V) (s t : ℝ) :
    |F.line i j t - F.line i j s| = |t - s| * |(F.y j - F.y i) / (F.x j - F.x i)| := by
  rw [← abs_mul]
  congr 1
  unfold line
  ring

lemma Step.gentle (h : F.Step i j) : Gentle (F.line i j) := by
  have e := sub_pos.mpr h.lt
  intro s t
  rw [line_diff, abs_div, abs_of_pos e]
  apply mul_le_of_le_one_right (abs_nonneg _)
  exact (div_le_one e).mpr (by linarith [h.flat, h.gap])

end Frame

def OnTrace (F : Frame V) (D : List V) (t z : ℝ) :=
  (∃ i ∈ D, |t - F.x i| ≤ F.k ∧ z = F.y i) ∨
  (∃ i ∈ D, ∃ j ∈ D, F.Step i j ∧ F.x i ≤ t ∧ t ≤ F.x j ∧ z = F.line i j t)

lemma OnTrace.mono {t z : ℝ} {D' : List V} (h : OnTrace F D t z) (s : D ⊆ D') :
    OnTrace F D' t z := by
  rcases h with ⟨i,hi,e⟩ | ⟨i,hi,j,hj,e⟩
  · exact .inl ⟨i,s hi,e⟩
  · exact .inr ⟨i,s hi,j,s hj,e⟩

structure Plots (F : Frame V) (D : List V) (c : Curve) : Prop where
  lip : Gentle c.y
  span : ∀ i ∈ D, c.lo ≤ F.x i - F.k ∧ F.x i + F.k ≤ c.hi
  site : ∀ i ∈ D, c.y (F.x i) = F.y i
  trace : ∀ t, c.Here t → OnTrace F D t (c.y t)

lemma draw_from (F : Frame V) (i : V) (D : List V) (h : (i :: D).IsChain F.Step) :
    ∃ c : Curve, c.lo = F.x i - F.k ∧ Plots F (i :: D) c := by
  induction D generalizing i with
  | nil =>
    refine ⟨⟨F.x i - F.k,F.x i + F.k,fun _ => F.y i⟩, rfl,
      ⟨fun s t => by simp, by simp, by simp, ?_⟩⟩
    rintro t ⟨hl,hr⟩
    dsimp at hl hr
    exact .inl ⟨i, by simp, abs_le.mpr (by constructor <;> linarith), rfl⟩
  | cons j D ih =>
    obtain ⟨e, h⟩ := List.isChain_cons_cons.mp h
    obtain ⟨c, lo, p⟩ := ih j h
    let f := fun t => F.line i j (max t (F.x i))
    have hf : Gentle f := fun s t =>
      (e.gentle _ _).trans (abs_max_sub_max_le_abs _ _ _)
    have meet : f (F.x j) = c.y (F.x j) := by
      simp [f, max_eq_left e.lt.le, e.finish, p.site j (List.mem_cons_self ..)]
    let g := fun t => if t ≤ F.x j then f t else c.y t
    have le (k : V) (hk : k ∈ j :: D) : F.x j ≤ F.x k := by
      have := (p.span k hk).1
      linarith
    have sj := (p.span j (List.mem_cons_self ..)).2
    have hk := F.pos
    refine ⟨⟨F.x i - F.k,c.hi,g⟩, rfl,
      ⟨hf.paste p.lip _ meet, ?_, ?_, ?_⟩⟩
    · intro k hk
      dsimp
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨le_rfl, by linarith [e.lt]⟩
      · exact ⟨by linarith [le _ hk, e.lt], (p.span _ hk).2⟩
    · intro k hk
      change g _ = _
      rcases List.mem_cons.mp hk with rfl | hk
      · simp [g, f, e.lt.le]
      · have hk' := p.site _ hk
        rcases (le _ hk).eq_or_lt with he | he
        · rw [← he] at hk' ⊢
          simpa [g,meet] using hk'
        · simp [g, he.not_ge, hk']
    · rintro t ⟨hl,hr⟩
      change F.x i - F.k ≤ t at hl
      change OnTrace _ _ _ (if t ≤ F.x j then f t else c.y t)
      split_ifs with ht
      · rcases le_total t (F.x i) with hti | hti
        · exact .inl ⟨i, by simp, abs_le.mpr (by constructor <;> linarith),
            by simp [f,max_eq_right hti]⟩
        · exact .inr ⟨i, by simp, j, by simp, e, hti, ht, by simp [f,max_eq_left hti]⟩
      · exact (p.trace t ⟨by linarith, hr⟩).mono (List.subset_cons_of_subset _ (List.Subset.refl _))

lemma draw (F : Frame V) (D : List V) :
    ∃ c : Curve, D ≠ [] → D.IsChain F.Step → Plots F D c := by
  by_cases good : D ≠ [] ∧ D.IsChain F.Step
  · cases D with
    | nil => exact (good.1 rfl).elim
    | cons i D =>
      obtain ⟨c, _, p⟩ := draw_from _ _ _ good.2
      exact ⟨c,fun _ _ => p⟩
  · exact ⟨⟨0,0,fun _ => 0⟩,fun hn hc => (good ⟨hn,hc⟩).elim⟩

def graph (F : Frame V) (D : List V) : Curve := Classical.choose (draw F D)

namespace Tracks
variable (T : Tracks F)

def plot (i : V) : Curve := graph F (T.row i)

lemma spec (i : V) : Plots F (T.row i) (T.plot i) := by
  apply Classical.choose_spec (draw F (T.row i)) _ (T.chain i)
  intro h
  have := T.mem i
  simp [h] at this

lemma plot_eq (e : T.row i = T.row j) : T.plot i = T.plot j :=
  congrArg (graph F) e

lemma near (i : V) {t : ℝ} (h : |t - F.x i| ≤ F.k) :
    (T.plot i).Here t ∧ |(T.plot i).y t - F.y i| ≤ |t - F.x i| := by
  have p := T.spec i
  have a := p.lip (F.x i) t
  rw [p.site i (T.mem i)] at a
  obtain ⟨l,r⟩ := p.span i (T.mem i)
  obtain ⟨b,d⟩ := abs_le.mp h
  exact ⟨⟨by linarith,by linarith⟩,a⟩

lemma width (i : V) : (T.plot i).lo + 2 * F.k ≤ (T.plot i).hi := by
  obtain ⟨l,r⟩ := (T.spec i).span i (T.mem i)
  linarith

end Tracks

end Plot

section Meeting

variable {V : Type u} {F : Frame V} {D E : List V} {t z : ℝ}

lemma OnTrace.apart (h : OnTrace F D t z) (h' : OnTrace F E t z)
    (ne : ∀ i ∈ D, ∀ j ∈ E, i ≠ j) : False := by
  rcases h with ⟨i,hi,e,q⟩ | ⟨i,hi,j,hj,a,p,q,eq⟩
  · rcases h' with ⟨l,hl,e',q'⟩ | ⟨l,hl,m,hm,b,p',q',eq'⟩
    · exact F.site_site (ne i hi l hl) e e' (q.symm.trans q')
    · exact F.step_site b (ne i hi l hl) (ne i hi m hm) p' q' e (eq'.symm.trans q)
  · rcases h' with ⟨l,hl,e',q'⟩ | ⟨l,hl,m,hm,b,p',q',eq'⟩
    · exact F.step_site a (ne i hi l hl).symm (ne j hj l hl).symm p q e' (eq.symm.trans q')
    · exact F.step_step a b (ne i hi l hl) (ne i hi m hm) (ne j hj l hl) (ne j hj m hm)
        p q p' q' (eq.symm.trans eq')

end Meeting

section Order

variable {V : Type u} {F : Frame V} {i j k : V} {s t : ℝ} {c : Curve}

lemma Curve.Here.between (hs : c.Here s) (ht : c.Here t) {u : ℝ} (h : u ∈ Set.Icc s t) :
    c.Here u := ⟨hs.1.trans h.1, h.2.trans ht.2⟩

namespace Tracks

variable (T : Tracks F)

lemma apart (e : T.row i ≠ T.row j) (hi : (T.plot i).Here t) (hj : (T.plot j).Here t) :
    (T.plot i).y t ≠ (T.plot j).y t := by
  intro eq
  have a := (T.spec i).trace _ hi
  rw [eq] at a
  exact a.apart ((T.spec j).trace _ hj) fun _ hx _ hy h =>
    e ((T.same hx).symm.trans ((congrArg T.row h).trans (T.same hy)))

def Below (i j : V) : Prop :=
  ∃ t, (T.plot i).Here t ∧ (T.plot j).Here t ∧ (T.plot i).y t < (T.plot j).y t

lemma below_congr {a b : V} (ha : T.row i = T.row a) (hb : T.row j = T.row b) :
    T.Below i j ↔ T.Below a b := by
  unfold Below
  rw [T.plot_eq ha, T.plot_eq hb]

variable {T}

lemma Below.ne (e : T.Below i j) : T.row i ≠ T.row j := by
  obtain ⟨t, _, _, h⟩ := e
  intro eq
  rw [T.plot_eq eq] at h
  exact lt_irrefl _ h

lemma Below.lt (e : T.Below i j) (hi : (T.plot i).Here t) (hj : (T.plot j).Here t) :
    (T.plot i).y t < (T.plot j).y t := by
  have ne := e.ne
  obtain ⟨s, ai, aj, hs⟩ := e
  by_contra! h
  let f := fun u => (T.plot i).y u - (T.plot j).y u
  have cf : Continuous f := (T.spec i).lip.cont.sub (T.spec j).lip.cont
  have z : (0 : ℝ) ∈ Set.Icc (f s) (f t) :=
    ⟨sub_nonpos.mpr hs.le, sub_nonneg.mpr h⟩
  rcases le_total s t with le | le
  · obtain ⟨u, hu, eq⟩ := intermediate_value_Icc le cf.continuousOn z
    exact T.apart ne (ai.between hi hu) (aj.between hj hu) (sub_eq_zero.mp eq)
  · obtain ⟨u, hu, eq⟩ := intermediate_value_Icc' le cf.continuousOn z
    exact T.apart ne (hi.between ai hu) (hj.between aj hu) (sub_eq_zero.mp eq)

lemma Below.asymm (e : T.Below i j) : ¬ T.Below j i := by
  rintro ⟨_, hj, hi, h⟩
  exact h.not_ge (e.lt hi hj).le

lemma Below.left (e : T.Below i j) : (T.plot i).lo ≤ (T.plot j).hi := by
  obtain ⟨_, hi, hj, _⟩ := e
  exact hi.1.trans hj.2

lemma Below.right (e : T.Below i j) : (T.plot j).lo ≤ (T.plot i).hi := by
  obtain ⟨_, hi, hj, _⟩ := e
  exact hj.1.trans hi.2

lemma Below.chain (e : T.Below i j) (d : T.Below j k)
    (a : (T.plot j).hi ≤ (T.plot i).hi) (b : (T.plot j).hi ≤ (T.plot k).hi) :
    T.Below i k := by
  have ai : (T.plot i).Here (T.plot j).hi := ⟨e.left, a⟩
  have ak : (T.plot k).Here (T.plot j).hi := ⟨d.right, b⟩
  have aj : (T.plot j).Here (T.plot j).hi := ⟨by linarith [T.width j, F.pos], le_rfl⟩
  exact ⟨_, ai, ak, (e.lt ai aj).trans (d.lt aj ak)⟩

variable (T)

def Bottom (U : Finset V) (b : V) : Prop := ∀ i ∈ U, ¬ T.Below i b

theorem bottom (U : Finset V) (h : U.Nonempty) : ∃ b ∈ U, T.Bottom U b := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    obtain ⟨a, ha, min⟩ := Finset.exists_min_image U (fun i => (T.plot i).hi) h
    by_cases bot : T.Bottom U a
    · exact ⟨a,ha,bot⟩
    unfold Bottom at bot
    push Not at bot
    obtain ⟨i,hi,e⟩ := bot
    have ne : i ≠ a := fun h => e.ne (congrArg _ h)
    obtain ⟨b,hb,hb'⟩ := ih _ (Finset.erase_ssubset ha)
      ⟨i, Finset.mem_erase.mpr ⟨ne,hi⟩⟩
    have bu := (Finset.mem_erase.mp hb).2
    refine ⟨b,bu,?_⟩
    intro k hk p
    by_cases eq : k = a
    · subst k
      exact hb' _ (Finset.mem_erase.mpr ⟨ne,hi⟩) (e.chain p (min _ hi) (min _ bu))
    · exact hb' k (Finset.mem_erase.mpr ⟨eq,hk⟩) p

end Tracks

end Order

section Middle

variable {V : Type u} {F : Frame V} {i j k l : V}

namespace Frame

def mid (F : Frame V) (i j : V) := (F.x i + F.x j) / 2

lemma Rise.start (e : F.Rise i j) : |F.mid i j - F.x i| ≤ F.k := by
  obtain ⟨hl,hr⟩ := abs_le.mp e.narrow
  unfold mid
  exact abs_le.mpr (by constructor <;> linarith)

lemma Rise.stop (e : F.Rise i j) : |F.mid i j - F.x j| ≤ F.k := by
  obtain ⟨hl,hr⟩ := abs_le.mp e.narrow
  unfold mid
  exact abs_le.mpr (by constructor <;> linarith)

lemma Rise.source_lt (a : F.Rise i k) (b : F.Rise j l) (h : F.x i + 1 ≤ F.x j) :
    F.mid i k < F.mid j l := by
  linarith [(abs_le.mp a.start).2, (abs_le.mp b.start).1, F.half]

lemma Rise.target_lt (a : F.Rise i k) (b : F.Rise j l) (h : F.x k + 1 ≤ F.x l) :
    F.mid i k < F.mid j l := by
  linarith [(abs_le.mp a.stop).2, (abs_le.mp b.stop).1, F.half]

def Before (F : Frame V) (i j : V) : Prop :=
  i ≠ j ∧ ∀ k l, F.Rise i k → F.Rise j l → F.mid i k ≤ F.mid j l

lemma before_of_gap (h : F.x i + 1 ≤ F.x j) : F.Before i j := by
  refine ⟨?_, fun _ _ a b => (a.source_lt b h).le⟩
  rintro rfl
  linarith

lemma Before.increasing (h : F.Before i j) (a : F.Rise i k) (b : F.Rise j k) : F.x i < F.x j := by
  have e := h.2 k k a b
  unfold mid at e
  exact lt_of_le_of_ne (by linarith) (a.lower_x b h.1)

end Frame

namespace Tracks
variable (T : Tracks F)

lemma midpoint_left (e : F.Rise i j) : (T.plot i).Here (F.mid i j) :=
  (T.near i e.start).1

lemma midpoint_right (e : F.Rise i j) : (T.plot j).Here (F.mid i j) :=
  (T.near j e.stop).1

lemma above (e : F.Rise i j) : T.Below i j := by
  obtain ⟨hl,a⟩ := T.near i e.start
  obtain ⟨hr,b⟩ := T.near j e.stop
  exact ⟨_,hl,hr,by linarith [(abs_le.mp a).2,(abs_le.mp b).1,e.2,e.start,e.stop,F.half]⟩

end Tracks

end Middle

end AdaptedFromDeGroot

namespace Crossing

open AdaptedFromDeGroot

variable {V : Type u} {F : Frame V} {i j k l : V} (T : Tracks F)

lemma edge (l : V) {d : ℝ} (hd : d = 1 ∨ d = -1) :
    ∃ E, ∃ s ∈ T.row l, d * (E - F.x s) = -F.k ∧ (T.plot l).Here E ∧ (T.plot l).y E = F.y s ∧
      (∀ t, (T.plot l).Here t → d * E ≤ d * t) ∧
      ∀ t m, (T.plot l).Here m → d * E ≤ d * t → d * t ≤ d * m → (T.plot l).Here t := by
  have w := T.width l
  have hk := F.pos
  have p := T.spec l
  rcases hd with rfl | rfl
  · have h : (T.plot l).Here (T.plot l).lo := ⟨le_rfl, by linarith⟩
    rcases p.trace _ h with ⟨s, hs, a, b⟩ | ⟨s, hs, m, hm, e, a, b, c⟩
    · have q := (p.span s hs).1
      have r := abs_le.mp a
      refine ⟨_, s, hs, by linarith [r.1], h, b, fun t ht => by linarith [ht.1], ?_⟩
      intro t m hm h1 h2
      exact ⟨by linarith, by linarith [hm.2]⟩
    · linarith [(p.span s hs).1]
  · have h : (T.plot l).Here (T.plot l).hi := ⟨by linarith, le_rfl⟩
    rcases p.trace _ h with ⟨s, hs, a, b⟩ | ⟨s, hs, m, hm, e, a, b, c⟩
    · have q := (p.span s hs).2
      have r := abs_le.mp a
      refine ⟨_, s, hs, by linarith [r.2], h, b, fun t ht => by linarith [ht.2], ?_⟩
      intro t m hm h1 h2
      exact ⟨by linarith [hm.1], by linarith⟩
    · linarith [(p.span m hm).2]

lemma avoid (c : F.Touch i j) (hx : F.x i ≠ F.x j) (ni : T.row l ≠ T.row i)
    (nj : T.row l ≠ T.row j) {t : ℝ} (ht : (T.plot l).Here t)
    (hs : t ∈ Set.uIcc (F.x i) (F.x j)) : (T.plot l).y t ≠ height F.x F.y i j t := by
  intro eq
  have off (s : V) (hs : s ∈ T.row l) : s ≠ i ∧ s ≠ j :=
    ⟨fun h => ni ((T.same hs).symm.trans (congrArg _ h)),
      fun h => nj ((T.same hs).symm.trans (congrArg _ h))⟩
  rcases (T.spec l).trace _ ht with ⟨s, h, a, b⟩ | ⟨s, h, m, hm, e, a, b, q⟩
  · exact F.touch_site c hx (off s h).1 (off s h).2 hs a (eq.symm.trans b)
  · exact F.touch_step c hx e (off s h).1.symm (off m hm).1.symm (off s h).2.symm
      (off m hm).2.symm hs a b (eq.symm.trans q)

lemma hit (c : F.Touch i j) (hx : F.x i ≠ F.x j) (ni : T.row l ≠ T.row i)
    (nj : T.row l ≠ T.row j) {u w e : ℝ} (he : e ≠ 0)
    (hu : u ∈ Set.uIcc (F.x i) (F.x j)) (hw : w ∈ Set.uIcc (F.x i) (F.x j))
    (all : ∀ t ∈ Set.uIcc u w, (T.plot l).Here t)
    (a : 0 ≤ e * ((T.plot l).y u - height F.x F.y i j u))
    (b : e * ((T.plot l).y w - height F.x F.y i j w) ≤ 0) : False := by
  have cont : Continuous fun t => e * ((T.plot l).y t - height F.x F.y i j t) := by
    have h := (T.spec l).lip.cont
    unfold height
    fun_prop
  obtain ⟨t, ht, eq⟩ := intermediate_value_uIcc cont.continuousOn (Set.mem_uIcc_of_ge b a)
  have hz := (mul_eq_zero.mp eq).resolve_left he
  exact avoid T c hx ni nj (all t ht) (Set.uIcc_subset_uIcc hu hw ht) (sub_eq_zero.mp hz)

lemma squeeze {d e : ℝ} (hd : d = 1 ∨ d = -1) (he : e = 1 ∨ e = -1) (c : F.Touch i j)
    (hx : 0 < d * (F.x j - F.x i)) (hk : d * (F.x j - F.x i) ≤ 2 * F.k)
    (hy : 1 < e * (F.y j - F.y i)) (ni : T.row l ≠ T.row i) (nj : T.row l ≠ T.row j)
    (here : (T.plot l).Here (F.mid i j))
    (low : e * ((T.plot l).y (F.mid i j) - (F.y i + F.y j) / 2) ≤ 0)
    (up : ∀ t, (T.plot l).Here t → |t - F.x i| ≤ F.k →
      -|t - F.x i| < e * ((T.plot l).y t - F.y i)) : False := by
  have hd2 : d ^ 2 = 1 := by rcases hd with rfl | rfl <;> norm_num
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have ne : F.x i ≠ F.x j := by
    intro h
    rw [h, sub_self, mul_zero] at hx
    exact lt_irrefl _ hx
  have ne' : F.x j - F.x i ≠ 0 := sub_ne_zero.mpr ne.symm
  have inside (t : ℝ) (a : d * F.x i ≤ d * t) (b : d * t ≤ d * F.x j) :
      t ∈ Set.uIcc (F.x i) (F.x j) := by
    rcases hd with rfl | rfl
    · exact Set.mem_uIcc_of_le (by linarith) (by linarith)
    · exact Set.mem_uIcc_of_ge (by linarith) (by linarith)
  have between (u w t : ℝ) (h : d * u ≤ d * w) (ht : t ∈ Set.uIcc u w) :
      d * u ≤ d * t ∧ d * t ≤ d * w := by
    rcases hd with rfl | rfl
    · rw [Set.uIcc_of_le (by linarith)] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [Set.uIcc_of_ge (by linarith)] at ht
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have mid : d * F.mid i j = d * F.x i + d * (F.x j - F.x i) / 2 := by
    unfold Frame.mid
    ring
  have hm := inside (F.mid i j) (by linarith) (by linarith)
  have tm : height F.x F.y i j (F.mid i j) = (F.y i + F.y j) / 2 := by
    unfold height Frame.mid
    field_simp
    ring
  have low' : e * ((T.plot l).y (F.mid i j) - height F.x F.y i j (F.mid i j)) ≤ 0 := by
    rwa [tm]
  obtain ⟨E, s, hs, a, hE, yE, first, all⟩ := edge T l hd
  rcases le_total (d * E) (d * F.x i) with h | h
  · have hi := all (F.x i) _ here h (by linarith)
    refine hit T c ne ni nj he0 Set.left_mem_uIcc hm (fun t ht => ?_) ?_ low'
    · obtain ⟨p, q⟩ := between _ _ t (by linarith) ht
      exact all t _ here (h.trans p) q
    · have := up _ hi (by simp [F.pos.le])
      simp only [sub_self, abs_zero, neg_zero] at this
      simpa [height] using this.le
  · by_cases em : d * E ≤ d * F.mid i j
    · rcases le_total 0 (e * ((T.plot l).y E - height F.x F.y i j E)) with q | q
      · refine hit T c ne ni nj he0 (inside E h (by linarith)) hm (fun t ht => ?_) q low'
        obtain ⟨p, q⟩ := between _ _ t em ht
        exact all t _ here p q
      · have hs' : |E - F.x i| = d * (E - F.x i) := by
          rcases hd with rfl | rfl
          · rw [abs_of_nonneg (by linarith)]
            ring
          · rw [abs_of_nonpos (by linarith)]
            ring
        have u := up E hE (by rw [hs']; linarith)
        rw [hs', yE] at u
        have off : s ≠ i := fun h => ni ((T.same hs).symm.trans (congrArg _ h))
        refine F.wedge (s := d * (E - F.x i)) c off hd2 he2 hx hk hy (by linarith) (by linarith)
          (by linarith) u.le ?_
        rw [yE] at q
        have key : e * (F.y s - F.y i) ≤ e * ((E - F.x i) * ((F.y j - F.y i) / (F.x j - F.x i))) := by
          unfold height at q
          linarith
        have := mul_le_mul_of_nonneg_right key hx.le
        refine this.trans (le_of_eq ?_)
        field_simp
    · exact em (first _ here)

variable {T}

lemma no_middle (e : F.Rise i j) (h : (T.plot k).Here (F.mid i j))
    (a : T.Below i k) (b : T.Below k j) : False := by
  have ne := F.lean e.1 e.2
  have nw := abs_le.mp e.narrow
  have sign : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ 0 < d * (F.x j - F.x i) ∧
      d * (F.x j - F.x i) ≤ 2 * F.k := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨1, .inl rfl, by linarith, by linarith⟩
    · exact ⟨-1, .inr rfl, by linarith, by linarith⟩
  obtain ⟨d, hd, p, q⟩ := sign
  rcases le_total ((T.plot k).y (F.mid i j)) ((F.y i + F.y j) / 2) with z | z
  · refine squeeze T hd (.inl rfl) e.1 p q (by linarith [e.2]) a.ne.symm b.ne h (by linarith) ?_
    intro t ht hi
    obtain ⟨u, v⟩ := T.near i hi
    linarith [a.lt u ht, (abs_le.mp v).1]
  · have hd' : -d = 1 ∨ -d = -1 := by rcases hd with rfl | rfl <;> norm_num
    have sw : F.mid j i = F.mid i j := by unfold Frame.mid; ring
    refine squeeze T hd' (.inr rfl) (F.touch_symm _ _ e.1) (by linarith) (by linarith)
      (by linarith [e.2]) b.ne a.ne.symm (by rwa [sw]) (by rw [sw]; linarith) ?_
    intro t ht hj
    obtain ⟨u, v⟩ := T.near j hj
    linarith [b.lt ht u, (abs_le.mp v).2]

end Crossing

namespace AdaptedFromDeGroot

section Middle

variable {V : Type u} {F : Frame V} {i j k : V} {T : Tracks F}

lemma Tracks.no_middle (e : F.Rise i j) (h : (T.plot k).Here (F.mid i j))
    (a : T.Below i k) (b : T.Below k j) : False :=
  Crossing.no_middle e h a b

end Middle

section Incoming

variable {V : Type u} {F : Frame V} {D M : List V} {i j k l : V}

lemma fans_of_triples {C R S : V → V → Prop} (order : M.Pairwise S)
    (link : ∀ i ∈ M, ∀ j ∈ M, ∀ k ∈ D, C i k → C j k → R i j)
    (gap : ∀ i ∈ M, ∀ j ∈ M, ∀ l ∈ M, S i j → S j l →
      ∀ k ∈ D, C i k → C l k → False) : Fans C R M D := by
  intro i t hi k hk a j hj b
  have p := order.sublist hi.sublist
  have mi := hi.subset (List.mem_cons_self ..)
  have s (l : V) (hl : l ∈ t) : l ∈ M := hi.subset (List.mem_cons_of_mem _ hl)
  have r := link i mi j (s _ hj) k hk a b
  cases t with
  | nil => simp at hj
  | cons l t =>
    have step := List.rel_of_pairwise_cons p (List.mem_cons_self ..)
    have ml := s _ (List.mem_cons_self ..)
    have imposs (w : V) (hw : w ∈ t) : ¬ C w k :=
      gap _ mi _ ml _ (s _ (List.mem_cons_of_mem _ hw)) step
        (List.rel_of_pairwise_cons (List.pairwise_cons.mp p).2 hw) _ hk a
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨_,rfl,r,imposs⟩
    · exact (imposs _ hj b).elim

lemma incoming_interface (sp : Spaced F D) (order : M.Pairwise F.Before)
    (into : ∀ i ∈ M, ∃ j ∈ D, F.Rise i j)
    (up : ∀ i ∈ M, ∀ j ∈ D, F.Touch i j → F.Rise i j) :
    Interface F.Touch F.Share solid M D := by
  refine ⟨F.touch_symm, order.imp fun h => h.1, sp.nodup, ?_, ?_, ?_⟩
  · apply fans_of_triples order
    · intro i hi j hj k hk a b
      exact ⟨k,up _ hi _ hk a,up _ hj _ hk b⟩
    intro i hi j hj l hl ij jl k hk a b
    have e := up _ hi _ hk a
    have f := up _ hl _ hk b
    obtain ⟨w, hw, d⟩ := into j hj
    have eq : k = w := by
      by_contra ne
      rcases sp.gap hk hw ne with h | h
      · exact (f.target_lt d h).not_ge (jl.2 _ _ d f)
      · exact (d.target_lt e h).not_ge (ij.2 _ _ e d)
    subst w
    have x := ij.increasing e d
    have y := jl.increasing d f
    exact jl.1 ((e.lower d x).right (e.lower f (x.trans y)))
  · apply fans_of_triples (S := fun i j => F.x i + 1 ≤ F.x j) sp
    · exact fun _ _ _ _ _ _ _ _ => trivial
    intro i hi j _ l hl ij jl k hk a b
    have e := up _ hk _ hi a.symm
    have f := up _ hk _ hl b.symm
    linarith [(abs_le.mp e.narrow).1,(abs_le.mp f.narrow).2,F.half]
  · intro i t hi j u hj l hl w hw a b
    have il := List.rel_of_pairwise_cons (order.sublist hi.sublist) hl
    have jw := List.rel_of_pairwise_cons (List.Pairwise.sublist hj.sublist sp) hw
    have e := up _ (hi.subset (List.mem_cons_self ..)) _
      (hj.subset (List.mem_cons_of_mem _ hw)) a
    have f := up _ (hi.subset (List.mem_cons_of_mem _ hl)) _
      (hj.subset (List.mem_cons_self ..)) b
    exact (f.target_lt e jw).not_ge (il.2 _ _ e f)

end Incoming

section Sweep

variable {V : Type u} {F : Frame V} {U W : Finset V} {A : List V} {i j k b : V}

def Pending (F : Frame V) (U : Finset V) (i : V) := i ∉ U ∧ seen F.Touch U i

def Active (F : Frame V) (U : Finset V) (A : List V) :=
  A.Pairwise F.Before ∧ ∀ i ∈ A, Pending F U i

namespace Tracks

variable (T : Tracks F)

structure Remaining (U : Finset V) : Prop where
  whole : ∀ {i}, i ∈ U → ∀ {j}, j ∈ T.row i → j ∈ U
  early : ∀ {i}, i ∈ U → ∀ {j}, j ∉ U → ¬ T.Below i j

def Enters (b i : V) := ∃ j ∈ T.row b, F.Rise i j
def Left (b i : V) := ∀ j, F.Rise i j → F.mid i j < (T.plot b).lo
def Right (b i : V) := ∀ j, F.Rise i j → (T.plot b).hi < F.mid i j

variable {T}

lemma Remaining.distinct (r : T.Remaining U) (hi : i ∉ U) (hj : j ∈ U) :
    T.row i ≠ T.row j := fun h => hi (r.whole hj (T.mem_iff.mpr h))

lemma Remaining.rise (r : T.Remaining U) (hi : i ∉ U) (hj : j ∈ U)
    (e : F.Touch i j) : F.Rise i j := by
  rcases e.cases with h | h | h | h
  · exact (r.distinct hi hj (T.joined h)).elim
  · exact (r.distinct hi hj (T.joined h).symm).elim
  · exact h
  · exact (r.early hj hi (T.above h)).elim

lemma Remaining.pending (r : T.Remaining U) (hi : Pending F U i) :
    ∃ j ∈ U, F.Rise i j := by
  obtain ⟨j,hj,e⟩ := hi.2
  exact ⟨_,hj,r.rise hi.1 hj e⟩

lemma Remaining.target (r : T.Remaining U) (hi : Pending F U i) (e : F.Rise i j) :
    j ∈ U := by
  obtain ⟨k,hk,p⟩ := r.pending hi
  exact r.whole hk (T.mem_iff.mpr (T.upper e p))

lemma Remaining.location (r : T.Remaining U) (hb : b ∈ U) (bot : T.Bottom U b)
    (hi : Pending F U i) (e : F.Rise i j) :
    (T.plot b).Here (F.mid i j) ↔ j ∈ T.row b := by
  constructor
  · intro h
    by_contra hn
    have hj := r.target hi e
    have a := T.midpoint_left e
    have c := T.midpoint_right e
    have below : T.Below i b := by
      rcases lt_or_gt_of_ne (T.apart (r.distinct hi.1 hb) a h) with l | l
      · exact ⟨_,a,h,l⟩
      · exact (r.early hb hi.1 ⟨_,h,a,l⟩).elim
    have above : T.Below b j := by
      have ne : T.row j ≠ T.row b := fun he => hn (T.mem_iff.mpr he)
      rcases lt_or_gt_of_ne (T.apart ne c h) with l | l
      · exact (bot j hj ⟨_,c,h,l⟩).elim
      · exact ⟨_,h,c,l⟩
    exact T.no_middle e h below above
  · intro h
    rw [← T.plot_eq (T.same h)]
    exact T.midpoint_right e

lemma Enters.target (a : T.Enters b i) (e : F.Rise i j) : j ∈ T.row b := by
  obtain ⟨k,hk,p⟩ := a
  exact T.mem_iff.mpr ((T.upper e p).trans (T.same hk))

lemma Enters.here (a : T.Enters b i) (e : F.Rise i j) :
    (T.plot b).Here (F.mid i j) := by
  rw [← T.plot_eq (T.same (a.target e))]
  exact T.midpoint_right e

lemma Left.out (a : T.Left b i) : ¬ T.Enters b i := by
  intro h
  obtain ⟨j,hj,e⟩ := h
  have p : T.Enters b i := ⟨j,hj,e⟩
  exact (a _ e).not_ge (p.here e).1

lemma Right.out (a : T.Right b i) : ¬ T.Enters b i := by
  intro h
  obtain ⟨j,hj,e⟩ := h
  have p : T.Enters b i := ⟨j,hj,e⟩
  exact (a _ e).not_ge (p.here e).2

lemma Remaining.position (r : T.Remaining U) (hb : b ∈ U) (bot : T.Bottom U b)
    (hi : Pending F U i) (hn : ¬ T.Enters b i) : T.Left b i ∨ T.Right b i := by
  have off (j : V) (e : F.Rise i j) :
      F.mid i j < (T.plot b).lo ∨ (T.plot b).hi < F.mid i j := by
    by_contra! h
    exact hn ⟨j,(r.location hb bot hi e).mp h,e⟩
  obtain ⟨k,_,p⟩ := r.pending hi
  rcases off k p with a | a
  · left
    intro j e
    exact (off j e).resolve_right (by
      linarith [(abs_le.mp p.start).1,(abs_le.mp e.start).2,T.width b])
  · right
    intro j e
    exact (off j e).resolve_left (by
      linarith [(abs_le.mp p.start).2,(abs_le.mp e.start).1,T.width b])

variable [DecidableEq V]

lemma Remaining.remove (r : T.Remaining U) (bot : T.Bottom U b) :
    T.Remaining (U \ (T.row b).toFinset) := by
  constructor
  · intro i hi j hj
    obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hi
    refine Finset.mem_sdiff.mpr ⟨r.whole hu hj, ?_⟩
    intro h
    exact hn (List.mem_toFinset.mpr (T.mem_iff.mpr
      ((T.same hj).symm.trans (T.same (List.mem_toFinset.mp h)))))
  · intro i hi j hj h
    have hu := (Finset.mem_sdiff.mp hi).1
    by_cases ju : j ∈ U
    · have hrow : j ∈ T.row b := by
        by_contra ne
        exact hj (Finset.mem_sdiff.mpr ⟨ju, fun e => ne (List.mem_toFinset.mp e)⟩)
      exact bot i hu ((T.below_congr rfl (T.same hrow)).mp h)
    · exact r.early hu ju h

lemma Remaining.keep (r : T.Remaining U) (hi : Pending F U i) (hn : ¬ T.Enters b i) :
    Pending F (U \ (T.row b).toFinset) i := by
  obtain ⟨j,hj,p⟩ := r.pending hi
  exact ⟨fun h => hi.1 (Finset.mem_sdiff.mp h).1, j,
    Finset.mem_sdiff.mpr ⟨hj,fun e => hn ⟨_,List.mem_toFinset.mp e,p⟩⟩,p.1⟩

end Tracks

end Sweep

section Cut

variable {V : Type u} {F : Frame V} {U : Finset V} {A L M H : List V} {i j b : V}

lemma initial (P : V → Prop) {S : V → V → Prop} (order : A.Pairwise S)
    (down : ∀ i ∈ A, ∀ j ∈ A, S i j → P j → P i) :
    ∃ L H, A = L ++ H ∧ (∀ i ∈ L, P i) ∧ ∀ i ∈ H, ¬ P i := by
  induction A with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons a A ih =>
    obtain ⟨rel,p⟩ := List.pairwise_cons.mp order
    by_cases h : P a
    · obtain ⟨L,H,rfl,l,r⟩ := ih p (fun i hi j hj =>
        down i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))
      exact ⟨a :: L,H,rfl,by simpa using And.intro h l,r⟩
    · refine ⟨[],a :: A,rfl,by simp,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h
      · exact fun pi => h (down _ (List.mem_cons_self ..) _
          (List.mem_cons_of_mem _ hi) (rel _ hi) pi)

namespace Tracks
variable {T : Tracks F}

structure Division (T : Tracks F) (U : Finset V) (b : V) (L M H : List V) : Prop where
  old : Active F U (L ++ (M ++ H))
  left : ∀ i ∈ L, T.Left b i
  middle : ∀ i ∈ M, T.Enters b i
  right : ∀ i ∈ H, T.Right b i

lemma Remaining.split (r : T.Remaining U) (hb : b ∈ U) (bot : T.Bottom U b)
    (a : Active F U A) :
    ∃ L M H, A = L ++ (M ++ H) ∧ T.Division U b L M H := by
  have down (i : V) (_ : i ∈ A) (j : V) (hj : j ∈ A)
      (e : F.Before i j) (p : T.Left b j) : T.Left b i := by
    obtain ⟨l,_,u⟩ := r.pending (a.2 _ hj)
    exact fun k v => (e.2 k l v u).trans_lt (p l u)
  obtain ⟨L,R,rfl,left,rest⟩ := initial _ a.1 down
  have sub := List.subset_append_right L R
  have up (i : V) (hi : i ∈ R) (j : V) (_ : j ∈ R)
      (e : F.Before i j) (p : ¬ T.Right b j) : ¬ T.Right b i := by
    obtain ⟨k,_,v⟩ := r.pending (a.2 _ (sub hi))
    exact fun h => p fun l u => (h k v).trans_le (e.2 k l v u)
  obtain ⟨M,H,rfl,mid,high⟩ := initial _ (List.pairwise_append.mp a.1).2.1 up
  refine ⟨L,M,H,rfl,a,left,?_,fun i hi => not_not.mp (high _ hi)⟩
  intro i hi
  have m := List.mem_append_left H hi
  by_contra hn
  exact ((r.position hb bot (a.2 _ (sub m)) hn).resolve_left (rest _ m) |> mid _ hi)

namespace Division

variable (d : T.Division U b L M H)
include d

lemma pl (hi : i ∈ L) : Pending F U i :=
  d.old.2 _ (List.mem_append_left _ hi)

lemma pm (hi : i ∈ M) : Pending F U i :=
  d.old.2 _ (List.mem_append_right _ (List.mem_append_left _ hi))

lemma ph (hi : i ∈ H) : Pending F U i :=
  d.old.2 _ (List.mem_append_right _ (List.mem_append_right _ hi))

omit d in
lemma separate (l : T.Left b i) (h : T.Right b j) : ¬ F.Share i j := by
  rintro ⟨k,a,c⟩
  linarith [l _ a,h _ c,(abs_le.mp a.stop).1,(abs_le.mp c.stop).2,T.width b]

lemma new_order (r : T.Remaining U) (hb : b ∈ U) (W : Finset V) :
    (L ++ (outgoing F.Touch W (T.row b) ++ H)).Pairwise F.Before := by
  obtain ⟨ol, rest, cross⟩ := List.pairwise_append.mp d.old.1
  have oh := (List.pairwise_append.mp rest).2.1
  have od : (T.row b).Pairwise F.Before :=
    List.Pairwise.imp (fun e => Frame.before_of_gap e) (T.spaced b)
  have here {k l} (hk : k ∈ outgoing F.Touch W (T.row b)) (e : F.Rise k l) :
      (T.plot b).Here (F.mid k l) := by
    rw [← T.plot_eq (T.same (mem_outgoing.mp hk).1)]
    exact T.midpoint_left e
  refine List.pairwise_append.mpr ⟨ol,List.pairwise_append.mpr ⟨od.filter _,oh,?_⟩,?_⟩
  · intro i hi j hj
    have hu := r.whole hb (mem_outgoing.mp hi).1
    refine ⟨fun h => (d.ph hj).1 (h ▸ hu),?_⟩
    exact fun _ _ e f => ((here hi e).2.trans_lt (d.right _ hj _ f)).le
  · intro i hi j hj
    rcases List.mem_append.mp hj with hj | hj
    · have hu := r.whole hb (mem_outgoing.mp hj).1
      refine ⟨fun h => (d.pl hi).1 (h.symm ▸ hu),?_⟩
      exact fun _ _ e f => ((d.left _ hi _ e).trans_le (here hj f).1).le
    · exact cross _ hi _ (List.mem_append_right _ hj)

variable [DecidableEq V]

lemma next (r : T.Remaining U) (hb : b ∈ U) :
    let W := U \ (T.row b).toFinset
    Active F W (L ++ (outgoing F.Touch W (T.row b) ++ H)) := by
  refine ⟨d.new_order r hb _,?_⟩
  intro i hi
  simp only [List.mem_append] at hi
  rcases hi with hi | hi | hi
  · exact r.keep (d.pl hi) (d.left _ hi).out
  · obtain ⟨m,e⟩ := mem_outgoing.mp hi
    exact ⟨fun h => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr m),e⟩
  · exact r.keep (d.ph hi) (d.right _ hi).out

end Division
end Tracks

end Cut

section Passage

variable {V : Type u} {F : Frame V} {U : Finset V} {A L M H : List V} {i j b : V}

namespace Tracks

variable {T : Tracks F} [DecidableEq V]

lemma Division.transfer (d : T.Division U b L M H) (r : T.Remaining U) (hb : b ∈ U) :
    Update F.Touch F.Share (T.row b) L M H (U \ (T.row b).toFinset) := by
  have sp := T.spaced b
  have avoid (i : V) (p : Pending F U i) (h : ¬ T.Enters b i)
      (j : V) (hj : j ∈ T.row b) (e : F.Touch i j) : False :=
    h ⟨j,hj,r.rise p.1 (r.whole hb hj) e⟩
  have same (i j : V) (a : T.Enters b i) (e : F.Share i j) : T.Enters b j := by
    obtain ⟨k,u,v⟩ := e
    exact ⟨k,a.target u,v⟩
  have ord := (List.pairwise_append.mp (List.pairwise_append.mp d.old.1).2.1).1
  refine ⟨F.no_loop, fun _ hj h => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr hj),
    sp.touch,sp.share, incoming_interface sp ord d.middle ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    exact r.rise (d.pm hi).1 (r.whole hb hj)
  · exact fun i hi => avoid i (d.pl hi) (d.left _ hi).out
  · exact fun i hi => avoid i (d.ph hi) (d.right _ hi).out
  · intro i hi j hj e
    obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hj
    exact hn (List.mem_toFinset.mpr ((d.middle i hi).target (r.rise (d.pm hi).1 hu e)))
  · rintro i hi j hj ⟨k,u,v⟩
    exact (d.left i hi).out (same j i (d.middle j hj) ⟨k,v,u⟩)
  · exact fun i hi j hj e => (d.right j hj).out (same i j (d.middle i hi) e)
  · exact fun i hi j hj => Division.separate (d.left i hi) (d.right j hj)
  · exact fun i hi j hj e =>
      r.distinct (d.pl hi).1 (r.whole hb (mem_outgoing.mp hj).1) (T.share e)
  · exact fun i hi j hj e =>
      r.distinct (d.ph hj).1 (r.whole hb (mem_outgoing.mp hi).1) (T.share e).symm

theorem estimate (r : T.Remaining U) (a : Active F U A) :
    p * U.card ≤ worst F.Share A (best F.Touch U) := by
  induction U using Finset.strongInductionOn generalizing A with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hu
    · have nil : A = [] := by
        by_contra hn
        obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hn
        obtain ⟨j,hj,_⟩ := (a.2 _ hi).2
        exact Finset.notMem_empty j hj
      rw [nil, worst_nil, Finset.card_empty, Nat.cast_zero, mul_zero]
      unfold best
      exact Nat.cast_nonneg _
    obtain ⟨b,hb,bot⟩ := T.bottom U hu
    obtain ⟨L,M,H,rfl,d⟩ := r.split hb bot a
    have sub : (T.row b).toFinset ⊆ U := fun _ h => r.whole hb (List.mem_toFinset.mp h)
    have ne : (T.row b).toFinset.Nonempty := ⟨_,List.mem_toFinset.mpr (T.mem b)⟩
    have tail := ih _ (Finset.sdiff_ssubset sub ne) (r.remove bot) (d.next r hb)
    have step := (d.transfer r hb).pay
    rw [Finset.union_sdiff_of_subset sub] at step
    have card := Finset.card_sdiff_add_card_eq_card sub
    rw [List.toFinset_card_of_nodup (T.spaced b).nodup] at card
    have size := congrArg (fun n : ℕ => p * (n : ℝ)) card
    simp only [Nat.cast_add,mul_add] at size
    linarith

end Tracks

theorem Frame.independent [Fintype V] (F : Frame V) :
    ∃ s : Finset V, p * Fintype.card V ≤ (s.card : ℝ) ∧ Avoid F.Touch s s := by
  classical
  obtain ⟨T⟩ := tracks_exist F
  have r : T.Remaining Finset.univ := ⟨fun {_} _ {_} _ => Finset.mem_univ _, by simp⟩
  have a : Active F Finset.univ [] := ⟨List.Pairwise.nil,by simp⟩
  have h := Tracks.estimate r a
  rw [worst_nil,Finset.card_univ] at h
  obtain ⟨s,_,safe,_,e⟩ := best_le_witness F.Touch Finset.univ ∅
  exact ⟨s,h.trans_eq e,safe⟩

end Passage

end AdaptedFromDeGroot

section Hexagon

structure Tri (R : ℝ → ℝ → ℝ) : Prop where
  add : ∀ s t u v, R (s + u) (t + v) ≤ R s t + R u v
  smul : ∀ c s t, R (c * s) (c * t) = |c| * R s t
  one : R 1 0 = 1
  two : R 0 1 = 1
  dif : R (-1) 1 = 1

namespace Tri

variable {R : ℝ → ℝ → ℝ} (h : Tri R)
include h

lemma neg (s t : ℝ) : R (-s) (-t) = R s t := by
  have := h.smul (-1) s t
  simpa using this

lemma fst_ax (s : ℝ) : R s 0 = |s| := by
  have := h.smul s 1 0
  simpa [h.one] using this

lemma snd_ax (t : ℝ) : R 0 t = |t| := by
  have := h.smul t 0 1
  simpa [h.two] using this

lemma dif_ax (s : ℝ) : R (-s) s = |s| := by
  have := h.smul s (-1) 1
  simpa [h.dif] using this

lemma dif_ax' (s : ℝ) : R s (-s) = |s| := by
  rw [← h.neg, neg_neg, h.dif_ax]

lemma swap : Tri fun s t => R t s := by
  refine ⟨fun s t u v => h.add t s v u, fun c s t => h.smul c t s, h.two, h.one, ?_⟩
  have := h.dif_ax' 1
  simpa using this

lemma le_add (s t : ℝ) : R s t ≤ |s| + |t| := by
  have := h.add s 0 0 t
  rwa [add_zero, zero_add, h.fst_ax, h.snd_ax] at this

lemma fst_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : s ≤ R s t := by
  have := h.add s t t (-t)
  rw [add_neg_cancel, h.fst_ax, h.dif_ax', abs_of_nonneg ht, abs_of_nonneg (add_nonneg hs ht)] at this
  linarith

lemma snd_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : t ≤ R s t := h.swap.fst_le ht hs

lemma opp {s t m : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hm : s ≤ m) (hm' : t ≤ m) : R s (-t) ≤ m := by
  rcases le_total t s with e | e
  · have := h.add (s - t) 0 t (-t)
    rw [h.fst_ax, h.dif_ax', abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr e)] at this
    rw [sub_add_cancel, zero_add] at this
    linarith
  · have := h.add 0 (-(t - s)) s (-s)
    rw [h.snd_ax, h.dif_ax', abs_of_nonneg hs, abs_neg, abs_of_nonneg (sub_nonneg.mpr e)] at this
    rw [zero_add, show -(t - s) + -s = -t by ring] at this
    linarith

lemma near {s t u v : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (ht : 0 ≤ t) (ht' : t < 1)
    (hu : 0 ≤ u) (hu' : u < 1) (hv : 0 ≤ v) (hv' : v < 1) (h1 : 1 ≤ s + t) (h2 : 1 ≤ u + v) :
    R (s - u) (t - v) < 1 := by
  have key : ∀ s t u v : ℝ, 0 ≤ s → s < 1 → 0 ≤ t → t < 1 → 0 ≤ u → u < 1 → 0 ≤ v → v < 1 →
      1 ≤ s + t → 1 ≤ u + v → u ≤ s → R (s - u) (t - v) < 1 := by
    intro s t u v hs hs' ht ht' hu hu' hv hv' h1 h2 e
    rcases le_total v t with q | q
    · have := h.le_add (s - u) (t - v)
      rw [abs_of_nonneg (sub_nonneg.mpr e), abs_of_nonneg (sub_nonneg.mpr q)] at this
      linarith
    · have := h.opp (sub_nonneg.mpr e) (sub_nonneg.mpr q) (le_max_left (s - u) (v - t))
        (le_max_right (s - u) (v - t))
      rw [neg_sub] at this
      exact this.trans_lt (max_lt (by linarith) (by linarith))
  rcases le_total u s with e | e
  · exact key s t u v hs hs' ht ht' hu hu' hv hv' h1 h2 e
  · have := key u v s t hu hu' hv hv' hs hs' ht ht' h2 h1 e
    rwa [← h.neg, neg_sub, neg_sub] at this

variable {P Q g₁ g₂ s t : ℝ}

lemma left_nonneg (f : ∀ s t, P * s + Q * t ≤ R s t) (h1 : 0 ≤ g₁) (h2 : 0 ≤ g₂)
    (n : 0 < R g₁ g₂) (e : P * g₁ + Q * g₂ = R g₁ g₂) : 0 ≤ P := by
  by_contra! hP
  have a := h.snd_le h1 h2
  have b := f (-1) 1
  rw [h.dif] at b
  have c : P * g₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hP.le h1
  rcases le_total Q 0 with q | q
  · have : Q * g₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg q h2
    linarith
  · have : Q * g₂ ≤ Q * R g₁ g₂ := mul_le_mul_of_nonneg_left a q
    nlinarith

lemma right_nonneg (f : ∀ s t, P * s + Q * t ≤ R s t) (h1 : 0 ≤ g₁) (h2 : 0 ≤ g₂)
    (n : 0 < R g₁ g₂) (e : P * g₁ + Q * g₂ = R g₁ g₂) : 0 ≤ Q :=
  h.swap.left_nonneg (P := Q) (Q := P) (g₁ := g₂) (g₂ := g₁)
    (fun s t => by linarith [f t s]) h2 h1 n (by linarith)

lemma push_aux (f : ∀ s t, P * s + Q * t ≤ R s t) (h1 : 0 ≤ g₁) (h2 : 0 ≤ g₂)
    (n : 0 < R g₁ g₂) (e : P * g₁ + Q * g₂ = R g₁ g₂) (hs : 0 < s) (ht : t < 0)
    (a : R (s + 1) t ≤ 1) : P * s + Q * t ≤ 0 ∧ (P < 1 → P * s + Q * t < 0) := by
  have hP := h.left_nonneg f h1 h2 n e
  have P1 := f 1 0
  rw [h.one] at P1
  have le1 := h.fst_le h1 h2
  have F := (f (s + 1) t).trans a
  rcases h2.eq_or_lt with z | z
  · subst z
    have : 1 ≤ P := by
      by_contra! hlt
      nlinarith
    exact ⟨by linarith, fun q => by linarith⟩
  · have k := h.add (g₂ * (s + 1)) (g₂ * t) (-t * g₁) (-t * g₂)
    rw [show g₂ * t + -t * g₂ = 0 by ring, h.smul, h.smul, h.fst_ax, abs_of_pos z,
      abs_of_pos (neg_pos.mpr ht)] at k
    have k1 := le_abs_self (g₂ * (s + 1) + -t * g₁)
    have k2 : g₂ * R (s + 1) t ≤ g₂ * 1 := mul_le_mul_of_nonneg_left a z.le
    have k3 : g₂ * s ≤ -t * (R g₁ g₂ - g₁) := by nlinarith
    have k4 := mul_le_mul_of_nonneg_right k3 hP
    have k5 : g₂ * (P * s + Q * t) ≤ -t * R g₁ g₂ * (P - 1) := by
      have : g₂ * (P * s + Q * t) = g₂ * s * P + t * (P * g₁ + Q * g₂) - t * g₁ * P := by ring
      rw [this, e]
      nlinarith
    have k6 : 0 < -t * R g₁ g₂ := mul_pos (neg_pos.mpr ht) n
    constructor
    · by_contra! q
      have := mul_pos z q
      nlinarith
    · intro hlt
      by_contra! q
      have := mul_nonneg z.le q
      nlinarith

lemma push (f : ∀ s t, P * s + Q * t ≤ R s t) (h1 : 0 ≤ g₁) (h2 : 0 ≤ g₂)
    (n : 0 < R g₁ g₂) (e : P * g₁ + Q * g₂ = R g₁ g₂)
    (a : R (s + 1) t ≤ 1) (b : R s (t + 1) ≤ 1) : P * s + Q * t ≤ 0 := by
  have hP := h.left_nonneg f h1 h2 n e
  have hQ := h.right_nonneg f h1 h2 n e
  rcases le_or_gt s 0 with hs | hs <;> rcases le_or_gt t 0 with ht | ht
  · linarith [mul_nonpos_of_nonneg_of_nonpos hP hs, mul_nonpos_of_nonneg_of_nonpos hQ ht]
  · rcases hs.eq_or_lt with z | z
    · subst z
      linarith [h.snd_le le_rfl (by linarith : 0 ≤ t + 1)]
    · have := (h.swap.push_aux (P := Q) (Q := P) (g₁ := g₂) (g₂ := g₁) (s := t) (t := s)
        (fun s t => by linarith [f t s]) h2 h1 n (by linarith) ht z b).1
      linarith
  · rcases ht.eq_or_lt with z | z
    · subst z
      linarith [h.fst_le (by linarith : 0 ≤ s + 1) le_rfl]
    · exact (h.push_aux f h1 h2 n e hs z a).1
  · linarith [h.fst_le (by linarith : 0 ≤ s + 1) ht.le]

lemma push_lt (f : ∀ s t, P * s + Q * t ≤ R s t) (h1 : 0 ≤ g₁) (h2 : 0 ≤ g₂)
    (n : 0 < R g₁ g₂) (e : P * g₁ + Q * g₂ = R g₁ g₂)
    (a : R (s + 1) t < 1) (b : R s (t + 1) < 1) : P * s + Q * t < 0 := by
  have hP := h.left_nonneg f h1 h2 n e
  have hQ := h.right_nonneg f h1 h2 n e
  by_contra! hge
  have P1 : P < 1 := by linarith [f (s + 1) t]
  have Q1 : Q < 1 := by linarith [f s (t + 1)]
  have l1 := h.fst_le h1 h2
  have l2 := h.snd_le h1 h2
  have P0 : 0 < P := by
    rcases hP.eq_or_lt with z | z
    · subst z
      nlinarith
    · exact z
  have Q0 : 0 < Q := by
    rcases hQ.eq_or_lt with z | z
    · subst z
      nlinarith
    · exact z
  rcases le_or_gt s 0 with hs | hs <;> rcases le_or_gt t 0 with ht | ht
  · have s0 : s = 0 := by
      by_contra z
      nlinarith [mul_neg_of_pos_of_neg P0 (lt_of_le_of_ne hs z), mul_nonpos_of_nonneg_of_nonpos hQ ht]
    subst s0
    have t0 : t = 0 := by
      by_contra z
      nlinarith [mul_neg_of_pos_of_neg Q0 (lt_of_le_of_ne ht z)]
    subst t0
    rw [zero_add, h.one] at a
    exact lt_irrefl _ a
  · rcases hs.eq_or_lt with z | z
    · subst z
      linarith [h.snd_le le_rfl (by linarith : 0 ≤ t + 1)]
    · have := (h.swap.push_aux (P := Q) (Q := P) (g₁ := g₂) (g₂ := g₁) (s := t) (t := s)
        (fun s t => by linarith [f t s]) h2 h1 n (by linarith) ht z b.le).2 Q1
      linarith
  · rcases ht.eq_or_lt with z | z
    · subst z
      linarith [h.fst_le (by linarith : 0 ≤ s + 1) le_rfl]
    · linarith [(h.push_aux f h1 h2 n e hs z a.le).2 P1]
  · linarith [h.fst_le (by linarith : 0 ≤ s + 1) ht.le]

end Tri

structure Hex (M : ℝ → ℝ → ℝ) : Prop where
  add : ∀ x y u v, M (x + u) (y + v) ≤ M x y + M u v
  smul : ∀ c x y, M (c * x) (c * y) = |c| * M x y
  a : M 1 (-1) = 1
  b : M 1 1 = 1
  c : M 0 2 = 1
  dual : ∀ x y, ∃ p q, p * x + q * y = M x y ∧ ∀ u v, p * u + q * v ≤ M u v
  cross : ∀ x y u v, M x y = 1 → M u v = 1 → M (x + u) (y + v) = 2 → M (x - u) (y - v) = 2 → False

namespace Hex

variable {M : ℝ → ℝ → ℝ} (h : Hex M)
include h

lemma neg (x y : ℝ) : M (-x) (-y) = M x y := by
  have := h.smul (-1) x y
  simpa using this

lemma rev (x y u v : ℝ) : M (x - y) (u - v) = M (y - x) (v - u) := by
  rw [← h.neg, neg_sub, neg_sub]

lemma zero : M 0 0 = 0 := by
  have := h.smul 0 0 0
  simpa using this

lemma mirror : Hex fun x y => M (-x) y := by
  refine ⟨fun x y u v => ?_, fun c x y => ?_, ?_, ?_, ?_, fun x y => ?_, fun x y u v e f g k => ?_⟩
  · have := h.add (-x) y (-u) v
    rwa [← neg_add] at this
  · have := h.smul c (-x) y
    rwa [mul_neg] at this
  · simpa [h.neg] using h.b
  · have := h.neg (-1) 1
    rw [neg_neg, h.a] at this
    exact this.symm
  · simpa using h.c
  · obtain ⟨p, q, e, f⟩ := h.dual (-x) y
    exact ⟨-p, q, by linarith, fun u v => by linarith [f (-u) v]⟩
  · refine h.cross (-x) y (-u) v e f ?_ ?_
    · rwa [← neg_add]
    · rwa [show -x - -u = -(x - u) by ring]

lemma tri₁ : Tri fun s t => M (s + t) (t - s) := by
  refine ⟨fun s t u v => ?_, fun c s t => ?_, ?_, ?_, ?_⟩
  · have := h.add (s + t) (t - s) (u + v) (v - u)
    rwa [show s + t + (u + v) = s + u + (t + v) by ring,
      show t - s + (v - u) = t + v - (s + u) by ring] at this
  · rw [← h.smul]
    ring_nf
  · simpa using h.a
  · simpa using h.b
  · have := h.c
    norm_num at this ⊢
    exact this

lemma tri₂ : Tri fun s t => M s (s + 2 * t) := by
  refine ⟨fun s t u v => ?_, fun c s t => ?_, ?_, ?_, ?_⟩
  · have := h.add s (s + 2 * t) u (u + 2 * v)
    rwa [show s + 2 * t + (u + 2 * v) = s + u + 2 * (t + v) by ring] at this
  · rw [← h.smul]
    ring_nf
  · simpa using h.b
  · simpa using h.c
  · have := h.neg 1 (-1)
    rw [h.a, neg_neg] at this
    norm_num
    exact this

lemma tri₃ : Tri fun s t => M (-t) (2 * s + t) := by
  refine ⟨fun s t u v => ?_, fun c s t => ?_, ?_, ?_, ?_⟩
  · have := h.add (-t) (2 * s + t) (-v) (2 * u + v)
    rwa [show 2 * s + t + (2 * u + v) = 2 * (s + u) + (t + v) by ring, ← neg_add] at this
  · rw [← h.smul]
    ring_nf
  · simpa using h.c
  · have := h.neg 1 (-1)
    rw [h.a, neg_neg] at this
    simpa using this
  · have := h.neg 1 1
    rw [h.b] at this
    norm_num
    exact this

lemma le {x y m : ℝ} (a : |x| ≤ m) (b : |x| + |y| ≤ 2 * m) : M x y ≤ m := by
  have k₁ := h.tri₁.le_add ((x - y) / 2) ((x + y) / 2)
  have k₂ := h.tri₂.le_add x ((y - x) / 2)
  have k₃ := h.tri₃.le_add ((y + x) / 2) (-x)
  rw [show (x - y) / 2 + (x + y) / 2 = x by ring, show (x + y) / 2 - (x - y) / 2 = y by ring] at k₁
  rw [show x + 2 * ((y - x) / 2) = y by ring] at k₂
  rw [show 2 * ((y + x) / 2) + -x = y by ring, neg_neg] at k₃
  rcases le_total |y| |x| with e | e
  · refine k₁.trans ?_
    rcases abs_cases ((x - y) / 2) with p | p <;> rcases abs_cases ((x + y) / 2) with q | q <;>
      rcases abs_cases x with r | r <;> rcases abs_cases y with s | s <;> linarith
  · rcases le_total 0 (x * y) with z | z
    · refine k₂.trans ?_
      rcases abs_cases ((y - x) / 2) with p | p <;>
        rcases abs_cases x with r | r <;> rcases abs_cases y with s | s <;> nlinarith
    · refine k₃.trans ?_
      rw [abs_neg]
      rcases abs_cases ((y + x) / 2) with p | p <;>
        rcases abs_cases x with r | r <;> rcases abs_cases y with s | s <;> nlinarith

lemma lt {x y : ℝ} (a : |x| < 1) (b : |x| + |y| < 2) : M x y < 1 := by
  have := h.le (x := x) (y := y) (m := max |x| ((|x| + |y|) / 2)) (le_max_left _ _)
    (by linarith [le_max_right |x| ((|x| + |y|) / 2)])
  exact this.trans_lt (max_lt a (by linarith))

end Hex

structure Vec (M : ℝ → ℝ → ℝ) (x y : ℝ) : Prop where
  one : 1 ≤ x
  two : x < 2
  flat : |y| < x
  ha : M (x - 1) (y + 1) < 1
  hb : M (x - 1) (y - 1) < 1
  hc : M (x - 2) y ≤ 1

lemma Vec.close_aux {M : ℝ → ℝ → ℝ} (h : Hex M) {x y z w : ℝ} (u : Vec M x y) (v : Vec M z w)
    (c : |y - w| ≤ x - z ∨ (0 ≤ x - z ∧ x - z ≤ y - w) ∨ (x - z ≤ 0 ∧ -(x - z) ≤ y - w)) :
    M (x - z) (y - w) < 1 := by
  by_contra! n
  have n0 : 0 < M (x - z) (y - w) := by linarith
  obtain ⟨p, q, e, f⟩ := h.dual (x - z) (y - w)
  rcases c with c | ⟨c, d⟩ | ⟨c, d⟩
  · obtain ⟨c1, c2⟩ := abs_le.mp c
    have k := h.tri₁.push_lt (P := p - q) (Q := p + q) (g₁ := ((x - z) - (y - w)) / 2)
      (g₂ := ((x - z) + (y - w)) / 2) (s := (x - 2 - y) / 2) (t := (x - 2 + y) / 2)
      (fun s t => by linarith [f (s + t) (t - s)]) (by linarith) (by linarith)
      (by ring_nf at n0 ⊢; exact n0) (by ring_nf at e ⊢; exact e)
      (by have := u.hb; ring_nf at this ⊢; exact this)
      (by have := u.ha; ring_nf at this ⊢; exact this)
    have k' := f (2 - z) (-w)
    have := v.hc
    rw [← h.neg, neg_sub] at this
    linarith
  · have k := h.tri₂.push (P := p + q) (Q := 2 * q) (g₁ := x - z)
      (g₂ := ((y - w) - (x - z)) / 2) (s := 1 - z) (t := (z - w - 2) / 2)
      (fun s t => by linarith [f s (s + 2 * t)]) (by linarith) (by linarith)
      (by ring_nf at n0 ⊢; exact n0) (by ring_nf at e ⊢; exact e)
      (by have := v.hc; rw [← h.neg] at this; ring_nf at this ⊢; exact this)
      (by have := v.hb.le; rw [← h.neg] at this; ring_nf at this ⊢; exact this)
    have k' := f (x - 1) (y + 1)
    linarith [u.ha]
  · have k := h.tri₃.push (P := 2 * q) (Q := q - p) (g₁ := ((y - w) + (x - z)) / 2)
      (g₂ := -(x - z)) (s := (x + y - 2) / 2) (t := 1 - x)
      (fun s t => by linarith [f (-t) (2 * s + t)]) (by linarith) (by linarith)
      (by ring_nf at n0 ⊢; exact n0) (by ring_nf at e ⊢; exact e)
      (by have := u.ha.le; ring_nf at this ⊢; exact this)
      (by have := u.hc; ring_nf at this ⊢; exact this)
    have k' := f (1 - z) (1 - w)
    have := v.hb
    rw [h.rev] at this
    linarith

lemma Vec.close {M : ℝ → ℝ → ℝ} (h : Hex M) {x y z w : ℝ} (u : Vec M x y) (v : Vec M z w) :
    M (x - z) (y - w) < 1 := by
  by_cases c : |y - w| ≤ x - z ∨ (0 ≤ x - z ∧ x - z ≤ y - w) ∨ (x - z ≤ 0 ∧ -(x - z) ≤ y - w)
  · exact u.close_aux h v c
  · rw [h.rev]
    refine v.close_aux h u ?_
    push Not at c
    obtain ⟨c1, c2, c3⟩ := c
    rcases le_total 0 (x - z) with e | e
    · have := c2 e
      right; right
      refine ⟨by linarith, ?_⟩
      by_contra! q
      exact c1.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)
    · have := c3 e
      rcases le_total 0 (w - y) with g | g
      · by_cases q : z - x ≤ w - y
        · exact .inr (.inl ⟨by linarith, q⟩)
        · exact .inl (abs_le.mpr ⟨by linarith, by linarith⟩)
      · exact .inl (abs_le.mpr ⟨by linarith, by linarith⟩)

lemma Vec.contact {M : ℝ → ℝ → ℝ} (h : Hex M) {x y : ℝ} (e : M x y = 1) (f : |y| < x)
    (g : x + |y| < 2) : Vec M x y := by
  obtain ⟨f1, f2⟩ := abs_lt.mp f
  have g1 := le_abs_self y
  have g2 := neg_abs_le y
  have x0 : 0 < x := (abs_nonneg y).trans_lt f
  have one : 1 ≤ x := by
    have := h.le (x := x) (y := y) (m := x) (abs_of_pos x0).le (by rw [abs_of_pos x0]; linarith)
    linarith
  refine ⟨one, by linarith [abs_nonneg y], f, ?_, ?_, ?_⟩
  · have k := h.tri₁.opp (s := 1 - (x - y) / 2) (t := (x + y) / 2) (by linarith) (by linarith)
      (le_max_left _ _) (le_max_right _ _)
    rw [← h.neg] at k
    ring_nf at k ⊢
    refine k.trans_lt (max_lt ?_ ?_) <;> linarith
  · have k := h.tri₁.opp (s := (x - y) / 2) (t := 1 - (x + y) / 2) (by linarith) (by linarith)
      (le_max_left _ _) (le_max_right _ _)
    ring_nf at k ⊢
    refine k.trans_lt (max_lt ?_ ?_) <;> linarith
  · have : |x - 2| = 2 - x := by rw [abs_of_neg (by linarith)]; ring
    exact h.le (by rw [this]; linarith) (by rw [this]; linarith)

structure Fan (M : ℝ → ℝ → ℝ) (u₁ u₂ v₁ v₂ : ℝ) : Prop where
  hu : M u₁ u₂ = 1
  hv : M v₁ v₂ = 1
  u0 : u₁ < 0
  u1 : -1 < u₁
  u2 : u₂ < 2 - u₁
  u3 : 2 ≤ u₂ - u₁
  v0 : 0 < v₁
  v1 : v₁ < 1
  v2 : v₂ < 2 + v₁
  v3 : 2 ≤ v₂ + v₁
  sep : 1 ≤ M (v₁ - u₁) (v₂ - u₂)

lemma Fan.mirror {M : ℝ → ℝ → ℝ} {u₁ u₂ v₁ v₂ : ℝ} (h : Hex M) (f : Fan M u₁ u₂ v₁ v₂) :
    Fan (fun x y => M (-x) y) (-v₁) v₂ (-u₁) u₂ := by
  refine ⟨by simpa using f.hv, by simpa using f.hu, by linarith [f.v0], by linarith [f.v1],
    by linarith [f.v2], by linarith [f.v3], by linarith [f.u0], by linarith [f.u1],
    by linarith [f.u2], by linarith [f.u3], ?_⟩
  have := f.sep
  rw [← h.neg] at this
  ring_nf at this ⊢
  exact this

lemma Fan.ha {M : ℝ → ℝ → ℝ} {u₁ u₂ v₁ v₂ : ℝ} (h : Hex M) (f : Fan M u₁ u₂ v₁ v₂) :
    M (v₁ - u₁ - 1) (v₂ - u₂ + 1) < 1 := by
  obtain ⟨hu, hv, u0, u1, u2, u3, v0, v1, v2, v3, sep⟩ := f
  have z1 : |v₂ - u₂| < v₁ - u₁ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have w1 : 1 ≤ v₁ - u₁ := by
    have a0 : |v₁ - u₁| = v₁ - u₁ := abs_of_pos (by linarith)
    have := h.le (x := v₁ - u₁) (y := v₂ - u₂) (m := v₁ - u₁) a0.le (by rw [a0]; linarith)
    linarith
  rcases le_or_gt 2 ((v₁ - u₁) - (v₂ - u₂)) with c | c
  · have a0 : |v₁ - u₁ - 1| = v₁ - u₁ - 1 := abs_of_nonneg (by linarith)
    have a1 : |v₂ - u₂ + 1| ≤ v₁ - u₁ - 1 :=
      abs_le.mpr ⟨by linarith [(abs_lt.mp z1).1], by linarith⟩
    exact h.lt (by rw [a0]; linarith) (by rw [a0]; linarith)
  by_contra! n
  obtain ⟨p, q, e, f⟩ := h.dual (v₁ - u₁ - 1) (v₂ - u₂ + 1)
  have n0 : 0 < M (v₁ - u₁ - 1) (v₂ - u₂ + 1) := by linarith
  have f' : ∀ s t, (p + q) * s + 2 * q * t ≤ M s (s + 2 * t) :=
    fun s t => by linarith [f s (s + 2 * t)]
  have g1 : 0 ≤ v₁ - u₁ - 1 := by linarith
  have g2 : 0 ≤ (2 - ((v₁ - u₁) - (v₂ - u₂))) / 2 := by linarith
  have n1 : 0 < M (v₁ - u₁ - 1) (v₁ - u₁ - 1 + 2 * ((2 - ((v₁ - u₁) - (v₂ - u₂))) / 2)) := by
    ring_nf at n0 ⊢
    exact n0
  have e1 : (p + q) * (v₁ - u₁ - 1) + 2 * q * ((2 - ((v₁ - u₁) - (v₂ - u₂))) / 2) =
      M (v₁ - u₁ - 1) (v₁ - u₁ - 1 + 2 * ((2 - ((v₁ - u₁) - (v₂ - u₂))) / 2)) := by
    ring_nf at e ⊢
    exact e
  have hP := h.tri₂.left_nonneg f' g1 g2 n1 e1
  have hQ := h.tri₂.right_nonneg f' g1 g2 n1 e1
  have k1 := f v₁ v₂
  have k2 : 0 ≤ (p + q) * (1 + u₁) := mul_nonneg hP (by linarith)
  have k3 : 0 ≤ 2 * q * ((u₂ - u₁ - 2) / 2) := mul_nonneg hQ (by linarith)
  have k4 : (p + q) * (1 + u₁) ≤ 0 := by nlinarith
  have k5 : p + q = 0 := by
    rcases hP.eq_or_lt with z | z
    · exact z.symm
    · nlinarith [mul_pos z (by linarith : 0 < 1 + u₁)]
  have k6 := f 0 2
  rw [h.c] at k6
  have k7 : p = -q := by linarith
  subst k7
  nlinarith

lemma Fan.vec {M : ℝ → ℝ → ℝ} {u₁ u₂ v₁ v₂ : ℝ} (h : Hex M) (f : Fan M u₁ u₂ v₁ v₂) :
    Vec M (v₁ - u₁) (v₂ - u₂) := by
  have z1 : |v₂ - u₂| < v₁ - u₁ :=
    abs_lt.mpr ⟨by linarith [f.u2, f.v3], by linarith [f.u3, f.v2]⟩
  have w1 : 1 ≤ v₁ - u₁ := by
    have a0 : |v₁ - u₁| = v₁ - u₁ := abs_of_pos (by linarith [f.u0, f.v0])
    have := h.le (x := v₁ - u₁) (y := v₂ - u₂) (m := v₁ - u₁) a0.le (by rw [a0]; linarith)
    linarith [f.sep]
  refine ⟨w1, by linarith [f.u1, f.v1], z1, f.ha h, ?_, ?_⟩
  · have := (f.mirror h).ha h.mirror
    rw [← h.neg] at this
    ring_nf at this ⊢
    exact this
  · have : |v₁ - u₁ - 2| = 2 - (v₁ - u₁) := by
      rw [abs_of_neg (by linarith [f.u1, f.v1])]
      ring
    exact h.le (by rw [this]; linarith) (by rw [this]; linarith)

end Hexagon
section Geometry

def Good (x y : ℝ) : Prop :=
  (|y| ≤ |x| ∧ |x| + |y| < 2) ∨ (|x| ≤ |y| ∧ |x| < 1 ∧ |y| < |x| + 2)

lemma Good.split {M : ℝ → ℝ → ℝ} (h : Hex M) {x y : ℝ} (g : Good x y) (e : M x y = 1) :
    (|y| < |x| ∧ |x| + |y| < 2 ∧ |y| < 1) ∨
      (0 < |x| ∧ |x| < 1 ∧ |x| < |y| ∧ 1 < |y| ∧ |y| < |x| + 2 ∧ 2 ≤ |x| + |y|) := by
  have key : |x| < 1 → 2 ≤ |x| + |y| := by
    intro a
    by_contra! b
    linarith [h.lt a b]
  rcases g with ⟨a, b⟩ | ⟨a, b, c⟩
  · left
    have : |y| < |x| := by
      by_contra! q
      have : |x| < 1 := by linarith
      linarith [key this]
    exact ⟨this, b, by linarith⟩
  · right
    have k := key b
    exact ⟨by linarith, b, by linarith, by linarith, c, k⟩

structure Geo (V : Type u) where
  M : ℝ → ℝ → ℝ
  hex : Hex M
  X : V → ℝ
  Y : V → ℝ
  sep : ∀ i j, i ≠ j → 1 ≤ M (X j - X i) (Y j - Y i)
  good : ∀ i j, M (X j - X i) (Y j - Y i) = 1 → Good (X j - X i) (Y j - Y i)

namespace Geo

variable {V : Type u}

def neg (G : Geo V) : Geo V where
  M := G.M
  hex := G.hex
  X i := -G.X i
  Y i := -G.Y i
  sep i j e := by
    rw [neg_sub_neg, neg_sub_neg]
    exact G.sep j i e.symm
  good i j e := by
    rw [neg_sub_neg, neg_sub_neg] at e ⊢
    exact G.good j i e

def mirror (G : Geo V) : Geo V where
  M x y := G.M (-x) y
  hex := G.hex.mirror
  X i := -G.X i
  Y := G.Y
  sep i j e := by
    rw [neg_sub_neg, neg_sub]
    exact G.sep i j e
  good i j e := by
    rw [neg_sub_neg] at e ⊢
    rw [neg_sub] at e
    have := G.good i j e
    unfold Good at this ⊢
    rwa [abs_sub_comm (G.X i)]

variable (G : Geo V)

def Touch (i j : V) : Prop := G.M (G.X j - G.X i) (G.Y j - G.Y i) = 1
def Flat (i j : V) : Prop := G.Touch i j ∧ |G.Y j - G.Y i| < G.X j - G.X i
def NE (i j : V) : Prop := G.Touch i j ∧ 0 < G.X j - G.X i ∧ G.X j - G.X i < G.Y j - G.Y i
def NW (i j : V) : Prop := G.Touch i j ∧ G.X j - G.X i < 0 ∧ -(G.X j - G.X i) < G.Y j - G.Y i
def Up (q i j : V) : Prop := G.NW q i ∧ G.NE q j
def Step (i j : V) : Prop := G.Flat i j ∨ (∃ q, G.Up q i j) ∨ ∃ q, G.NE i q ∧ G.NW j q

variable {G} {i j k l q n : V}

lemma Touch.symm (e : G.Touch i j) : G.Touch j i := by
  unfold Touch at e ⊢
  rwa [G.hex.rev]

lemma Touch.ne (e : G.Touch i j) : i ≠ j := by
  rintro rfl
  unfold Touch at e
  rw [sub_self, sub_self, G.hex.zero] at e
  exact zero_ne_one e

lemma neg_touch : G.neg.Touch i j ↔ G.Touch j i := by
  unfold Touch neg
  simp only [neg_sub_neg]

lemma neg_ne : G.neg.NE i j ↔ G.NE j i := by
  unfold NE
  rw [neg_touch]
  unfold neg
  simp only [neg_sub_neg]

lemma neg_nw : G.neg.NW i j ↔ G.NW j i := by
  unfold NW
  rw [neg_touch]
  unfold neg
  simp only [neg_sub_neg]

lemma mirror_touch : G.mirror.Touch i j ↔ G.Touch i j := by
  unfold Touch mirror
  simp only [neg_sub_neg, neg_sub]

lemma mirror_ne : G.mirror.NE i j ↔ G.NW i j := by
  unfold NE NW
  rw [mirror_touch]
  unfold mirror
  simp only [neg_sub_neg, neg_sub, sub_pos, sub_neg]

lemma mirror_nw : G.mirror.NW i j ↔ G.NE i j := by
  unfold NE NW
  rw [mirror_touch]
  unfold mirror
  simp only [neg_sub_neg, neg_sub, sub_pos, sub_neg]

lemma NE.bounds (e : G.NE i j) : G.X j - G.X i < 1 ∧ 1 < G.Y j - G.Y i ∧
    G.Y j - G.Y i < 2 + (G.X j - G.X i) ∧ 2 ≤ (G.Y j - G.Y i) + (G.X j - G.X i) := by
  obtain ⟨t, a, b⟩ := e
  have g := (G.good i j t).split G.hex t
  rw [abs_of_pos a, abs_of_pos (a.trans b)] at g
  rcases g with g | g
  · linarith [g.1]
  · exact ⟨g.2.1, g.2.2.2.1, by linarith [g.2.2.2.2.1], by linarith [g.2.2.2.2.2]⟩

lemma NW.bounds (e : G.NW i j) : -1 < G.X j - G.X i ∧ 1 < G.Y j - G.Y i ∧
    G.Y j - G.Y i < 2 - (G.X j - G.X i) ∧ 2 ≤ (G.Y j - G.Y i) - (G.X j - G.X i) := by
  have := (mirror_ne.mpr e).bounds
  unfold mirror at this
  simp only [neg_sub_neg] at this
  exact ⟨by linarith [this.1], this.2.1, by linarith [this.2.2.1], by linarith [this.2.2.2]⟩

lemma Touch.split (e : G.Touch i j) :
    G.Flat i j ∨ G.Flat j i ∨ G.NE i j ∨ G.NW i j ∨ G.NE j i ∨ G.NW j i := by
  have g := (G.good i j e).split G.hex e
  have c := abs_sub_comm (G.Y j) (G.Y i)
  rcases g with ⟨g, _, _⟩ | ⟨g0, _, g, _⟩
  · rcases abs_cases (G.X j - G.X i) with ⟨a, b⟩ | ⟨a, b⟩
    · exact .inl ⟨e, by linarith⟩
    · exact .inr (.inl ⟨e.symm, by linarith⟩)
  · rcases abs_cases (G.X j - G.X i) with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases abs_cases (G.Y j - G.Y i) with ⟨a', b'⟩ | ⟨a', b'⟩
    · exact .inr (.inr (.inl ⟨e, by linarith, by linarith⟩))
    · exact .inr (.inr (.inr (.inr (.inr ⟨e.symm, by linarith, by linarith⟩))))
    · exact .inr (.inr (.inr (.inl ⟨e, by linarith, by linarith⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨e.symm, by linarith, by linarith⟩))))

lemma Touch.steep (e : G.Touch i j) (h : |G.X j - G.X i| < G.Y j - G.Y i) :
    G.NE i j ∨ G.NW i j := by
  obtain ⟨a, b⟩ := abs_lt.mp h
  rcases e.split with g | g | g | g | g | g
  · linarith [le_abs_self (G.Y j - G.Y i), g.2]
  · linarith [neg_abs_le (G.Y i - G.Y j), g.2]
  · exact .inl g
  · exact .inr g
  · linarith [g.2.1, g.2.2]
  · linarith [g.2.1, g.2.2]

lemma Flat.bound (e : G.Flat i j) : |G.Y j - G.Y i| < 1 := by
  have g := (G.good i j e.1).split G.hex e.1
  rw [abs_of_pos ((abs_nonneg _).trans_lt e.2)] at g
  rcases g with g | g
  · exact g.2.2
  · linarith [e.2, g.2.2.1]

lemma NE.uniq (a : G.NE q i) (b : G.NE q j) : i = j := by
  by_contra ne
  have s := G.sep j i (Ne.symm ne)
  obtain ⟨a1, a2, a3, a4⟩ := a.bounds
  obtain ⟨b1, b2, b3, b4⟩ := b.bounds
  have k := G.hex.tri₂.near (s := G.X i - G.X q) (t := ((G.Y i - G.Y q) - (G.X i - G.X q)) / 2)
    (u := G.X j - G.X q) (v := ((G.Y j - G.Y q) - (G.X j - G.X q)) / 2)
    a.2.1.le a1 (by linarith [a.2.2]) (by linarith) b.2.1.le b1 (by linarith [b.2.2])
    (by linarith) (by linarith) (by linarith)
  rw [show G.X i - G.X q - (G.X j - G.X q) = G.X i - G.X j by ring,
    show G.X i - G.X j + 2 * (((G.Y i - G.Y q) - (G.X i - G.X q)) / 2 -
      ((G.Y j - G.Y q) - (G.X j - G.X q)) / 2) = G.Y i - G.Y j by ring] at k
  linarith

lemma NW.uniq (a : G.NW q i) (b : G.NW q j) : i = j :=
  (mirror_ne.mpr a).uniq (mirror_ne.mpr b)

lemma NE.uniq' (a : G.NE i q) (b : G.NE j q) : i = j :=
  (neg_ne.mpr a).uniq (neg_ne.mpr b)

lemma NW.uniq' (a : G.NW i q) (b : G.NW j q) : i = j :=
  (neg_nw.mpr a).uniq (neg_nw.mpr b)

lemma Up.fan (u : G.Up q i j) : Fan G.M (G.X i - G.X q) (G.Y i - G.Y q)
    (G.X j - G.X q) (G.Y j - G.Y q) := by
  obtain ⟨a, b⟩ := u
  obtain ⟨a1, a2, a3, a4⟩ := a.bounds
  obtain ⟨b1, b2, b3, b4⟩ := b.bounds
  have ne : i ≠ j := by
    rintro rfl
    linarith [a.2.1, b.2.1]
  have s := G.sep i j ne
  refine ⟨a.1, b.1, a.2.1, a1, a3, a4, b.2.1, b1, b3, b4, ?_⟩
  rwa [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]

lemma Up.neg (a : G.NE i q) (b : G.NW j q) : G.neg.Up q j i :=
  ⟨neg_nw.mpr b, neg_ne.mpr a⟩

lemma Up.vec (u : G.Up q i j) : Vec G.M (G.X j - G.X i) (G.Y j - G.Y i) := by
  have := u.fan.vec G.hex
  rwa [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at this

lemma Step.vec (s : G.Step i j) : Vec G.M (G.X j - G.X i) (G.Y j - G.Y i) := by
  rcases s with s | ⟨q, s⟩ | ⟨q, a, b⟩
  · have g := (G.good i j s.1).split G.hex s.1
    rw [abs_of_pos ((abs_nonneg _).trans_lt s.2)] at g
    refine Vec.contact G.hex s.1 s.2 ?_
    rcases g with g | g
    · exact g.2.1
    · linarith [s.2, g.2.2.1]
  · exact s.vec
  · have := (Up.neg a b).vec
    unfold Geo.neg at this
    simpa only [neg_sub_neg] using this

lemma Step.right (a : G.Step i j) (b : G.Step i k) : j = k := by
  by_contra ne
  have h := a.vec.close G.hex b.vec
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h
  linarith [G.sep k j (Ne.symm ne)]

lemma Step.left (a : G.Step j i) (b : G.Step k i) : j = k := by
  by_contra ne
  have h := a.vec.close G.hex b.vec
  rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left] at h
  linarith [G.sep j k ne]

variable (G) in
def Meet (i j k l : V) : Prop := ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
  G.X i + s * (G.X j - G.X i) = G.X k + t * (G.X l - G.X k) ∧
  G.Y i + s * (G.Y j - G.Y i) = G.Y k + t * (G.Y l - G.Y k)

lemma Meet.swap (h : G.Meet i j k l) : G.Meet k l i j := by
  obtain ⟨s, t, a, b, c, d, e, f⟩ := h
  exact ⟨t, s, c, d, a, b, e.symm, f.symm⟩

lemma Meet.rev (h : G.Meet i j k l) : G.Meet i j l k := by
  obtain ⟨s, t, a, b, c, d, e, f⟩ := h
  exact ⟨s, 1 - t, a, b, by linarith, by linarith, by linarith, by linarith⟩

lemma Meet.neg (h : G.Meet i j k l) : G.neg.Meet i j k l := by
  obtain ⟨s, t, a, b, c, d, e, f⟩ := h
  refine ⟨s, t, a, b, c, d, ?_, ?_⟩ <;> unfold Geo.neg <;> simp only <;> linarith

lemma comb {M : ℝ → ℝ → ℝ} (h : Hex M) {x y u v : ℝ} (a : M x y = 1) (b : M u v = 1)
    (s t : ℝ) : M (s * x + t * u) (s * y + t * v) ≤ |s| + |t| := by
  have := h.add (s * x) (s * y) (t * u) (t * v)
  rwa [h.smul, h.smul, a, b, mul_one, mul_one] at this

lemma touch_touch (a : G.Touch i j) (b : G.Touch k l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k)
    (jl : j ≠ l) : ¬ G.Meet i j k l := by
  rintro ⟨s, t, s0, s1, t0, t1, ex, ey⟩
  have h := G.hex
  have e1 := G.sep k i ik.symm
  have e2 := G.sep l j jl.symm
  have e3 := G.sep l i il.symm
  have e4 := G.sep k j jk.symm
  unfold Touch at a b
  set d₁ := G.X j - G.X i with hd₁
  set d₂ := G.Y j - G.Y i with hd₂
  set u₁ := G.X l - G.X k with hu₁
  set u₂ := G.Y l - G.Y k with hu₂
  have c1 := comb h a b (-s) t
  have c2 := comb h a b (1 - s) (-(1 - t))
  have c3 := comb h a b (-s) (-(1 - t))
  have c4 := comb h a b (1 - s) t
  rw [show G.X i - G.X k = -s * d₁ + t * u₁ by linarith,
    show G.Y i - G.Y k = -s * d₂ + t * u₂ by linarith] at e1
  rw [show G.X j - G.X l = (1 - s) * d₁ + -(1 - t) * u₁ by linarith,
    show G.Y j - G.Y l = (1 - s) * d₂ + -(1 - t) * u₂ by linarith] at e2
  rw [show G.X i - G.X l = -s * d₁ + -(1 - t) * u₁ by linarith,
    show G.Y i - G.Y l = -s * d₂ + -(1 - t) * u₂ by linarith] at e3
  rw [show G.X j - G.X k = (1 - s) * d₁ + t * u₁ by linarith,
    show G.Y j - G.Y k = (1 - s) * d₂ + t * u₂ by linarith] at e4
  simp only [abs_neg, abs_of_nonneg s0, abs_of_nonneg t0, abs_of_nonneg (sub_nonneg.mpr s1),
    abs_of_nonneg (sub_nonneg.mpr t1)] at c1 c2 c3 c4
  have hs : s = 1 / 2 := by linarith
  have ht : t = 1 / 2 := by linarith
  subst hs ht
  have p1 := h.smul (1 / 2) (u₁ - d₁) (u₂ - d₂)
  have p2 := h.smul (-(1 / 2)) (d₁ + u₁) (d₂ + u₂)
  rw [show (1 / 2 : ℝ) * (u₁ - d₁) = -(1 / 2) * d₁ + 1 / 2 * u₁ by ring,
    show (1 / 2 : ℝ) * (u₂ - d₂) = -(1 / 2) * d₂ + 1 / 2 * u₂ by ring,
    abs_of_pos (by norm_num)] at p1
  rw [show -(1 / 2 : ℝ) * (d₁ + u₁) = -(1 / 2) * d₁ + -(1 - 1 / 2) * u₁ by ring,
    show -(1 / 2 : ℝ) * (d₂ + u₂) = -(1 / 2) * d₂ + -(1 - 1 / 2) * u₂ by ring,
    abs_neg, abs_of_pos (by norm_num)] at p2
  have q1 := comb h a b 1 1
  have q2 := comb h a b 1 (-1)
  norm_num at q1 q2
  refine h.cross d₁ d₂ u₁ u₂ a b (by linarith) ?_
  rw [h.rev]
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, h.rev] at q2
  linarith

lemma exits {l a b : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) (ab : a + b ≤ 1) (out : a < 0 ∨ b < 0) :
    ∃ c s, 0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧
      (((1 - c) * (1 - l) + c * a = 0 ∧ (1 - c) * l + c * b = s) ∨
        ((1 - c) * (1 - l) + c * a = s ∧ (1 - c) * l + c * b = 0)) := by
  by_cases h : a < 0 ∧ 0 ≤ (1 - l) * b - l * a
  · obtain ⟨ha, hs⟩ := h
    have pos : 0 < 1 - l - a := by linarith
    refine ⟨(1 - l) / (1 - l - a), ((1 - l) * b - l * a) / (1 - l - a),
      div_nonneg (by linarith) pos.le, (div_le_one pos).mpr (by linarith),
      div_nonneg hs pos.le, (div_le_one pos).mpr (by nlinarith), .inl ⟨?_, ?_⟩⟩ <;>
      field_simp <;> ring
  · have hb : b < 0 ∧ (1 - l) * b - l * a ≤ 0 := by
      push Not at h
      rcases lt_or_ge a 0 with ha | ha
      · have := h ha
        refine ⟨?_, this.le⟩
        by_contra! q
        nlinarith [mul_nonneg (sub_nonneg.mpr l1) q, mul_nonneg l0 (neg_nonneg.mpr ha.le)]
      · have hb := out.resolve_left (not_lt.mpr ha)
        exact ⟨hb, by nlinarith [mul_nonneg (sub_nonneg.mpr l1) (neg_nonneg.mpr hb.le), mul_nonneg l0 ha]⟩
    obtain ⟨hb, hs⟩ := hb
    have pos : 0 < l - b := by linarith
    refine ⟨l / (l - b), (l * a - (1 - l) * b) / (l - b),
      div_nonneg l0 pos.le, (div_le_one pos).mpr (by linarith),
      div_nonneg (by linarith) pos.le, (div_le_one pos).mpr (by nlinarith), .inr ⟨?_, ?_⟩⟩ <;>
      field_simp <;> ring

lemma solve {u₁ u₂ v₁ v₂ : ℝ} (d : u₁ * v₂ - u₂ * v₁ < 0) (r s : ℝ) :
    ∃ a b, r = a * u₁ + b * v₁ ∧ s = a * u₂ + b * v₂ := by
  refine ⟨(r * v₂ - s * v₁) / (u₁ * v₂ - u₂ * v₁), (u₁ * s - u₂ * r) / (u₁ * v₂ - u₂ * v₁),
    ?_, ?_⟩ <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff d.ne] <;> ring

lemma Up.det (u : G.Up q i j) : (G.X i - G.X q) * (G.Y j - G.Y q) -
    (G.Y i - G.Y q) * (G.X j - G.X q) < 0 := by
  have a := mul_pos (neg_pos.mpr u.1.2.1) (by linarith [u.2.bounds.2.1] : 0 < G.Y j - G.Y q)
  have b := mul_pos u.2.2.1 (by linarith [u.1.bounds.2.1] : 0 < G.Y i - G.Y q)
  linarith

lemma Up.inside (u : G.Up q i j) (ki : k ≠ i) (kj : k ≠ j) (kq : k ≠ q) {a b : ℝ} (a0 : 0 ≤ a)
    (b0 : 0 ≤ b) (ab : a + b ≤ 1)
    (ex : G.X k - G.X q = a * (G.X i - G.X q) + b * (G.X j - G.X q))
    (ey : G.Y k - G.Y q = a * (G.Y i - G.Y q) + b * (G.Y j - G.Y q)) : False := by
  have c := comb G.hex u.1.1 u.2.1 a b
  rw [← ex, ← ey, abs_of_nonneg a0, abs_of_nonneg b0] at c
  have s := G.sep q k kq.symm
  have t : G.Touch q k := le_antisymm (by linarith) s
  have sum : a + b = 1 := by linarith
  have h1 := u.1.2.2
  have h2 := u.2.2.2
  have h3 := u.1.2.1
  have h4 := u.2.2.1
  have st : |G.X k - G.X q| < G.Y k - G.Y q := by
    rw [abs_lt, ex, ey]
    constructor
    · rcases b0.eq_or_lt with z | z
      · have : a = 1 := by linarith
        subst z this
        linarith
      · nlinarith [mul_nonneg a0 (by linarith : 0 ≤ (G.Y i - G.Y q) + (G.X i - G.X q)),
          mul_pos z (by linarith : 0 < (G.Y j - G.Y q) + (G.X j - G.X q))]
    · rcases b0.eq_or_lt with z | z
      · have : a = 1 := by linarith
        subst z this
        linarith
      · nlinarith [mul_nonneg a0 (by linarith : 0 ≤ (G.Y i - G.Y q) - (G.X i - G.X q)),
          mul_pos z (by linarith : 0 < (G.Y j - G.Y q) - (G.X j - G.X q))]
  rcases t.steep st with g | g
  · exact kj (g.uniq u.2)
  · exact ki (g.uniq u.1)

lemma Up.exit (u : G.Up q i j) (ki : k ≠ i) (kj : k ≠ j) (kq : k ≠ q) {l : ℝ} (l0 : 0 ≤ l)
    (l1 : l ≤ 1)
    (side : (G.X i - G.X q) * (G.Y j - G.Y q) - (G.Y i - G.Y q) * (G.X j - G.X q) ≤
      (G.X k - G.X q) * (G.Y j - G.Y i) - (G.Y k - G.Y q) * (G.X j - G.X i)) :
    ∃ n, (n = i ∨ n = j) ∧ ∃ c s, 0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧
      G.X q + s * (G.X n - G.X q) =
        (1 - c) * (G.X i + l * (G.X j - G.X i)) + c * G.X k ∧
      G.Y q + s * (G.Y n - G.Y q) =
        (1 - c) * (G.Y i + l * (G.Y j - G.Y i)) + c * G.Y k := by
  have d := u.det
  obtain ⟨a, b, ex, ey⟩ := solve d (G.X k - G.X q) (G.Y k - G.Y q)
  have ab : a + b ≤ 1 := by
    by_contra! h
    have : (G.X k - G.X q) * (G.Y j - G.Y i) - (G.Y k - G.Y q) * (G.X j - G.X i) =
        (a + b) * ((G.X i - G.X q) * (G.Y j - G.Y q) - (G.Y i - G.Y q) * (G.X j - G.X q)) := by
      rw [ex, ey]
      ring
    rw [this] at side
    nlinarith [mul_pos (sub_pos.mpr h) (neg_pos.mpr d)]
  have out : a < 0 ∨ b < 0 := by
    by_contra! h
    exact u.inside ki kj kq h.1 h.2 ab ex ey
  obtain ⟨c, s, c0, c1, s0, s1, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exits l0 l1 ab out
  · refine ⟨j, .inr rfl, c, s, c0, c1, s0, s1, ?_, ?_⟩
    · linear_combination (-(G.X i - G.X q)) * h1 - (G.X j - G.X q) * h2 - c * ex
    · linear_combination (-(G.Y i - G.Y q)) * h1 - (G.Y j - G.Y q) * h2 - c * ey
  · refine ⟨i, .inl rfl, c, s, c0, c1, s0, s1, ?_, ?_⟩
    · linear_combination (-(G.X i - G.X q)) * h1 - (G.X j - G.X q) * h2 - c * ex
    · linear_combination (-(G.Y i - G.Y q)) * h1 - (G.Y j - G.Y q) * h2 - c * ey

lemma Up.cross_aux (u : G.Up q i j) (ki : k ≠ i) (kj : k ≠ j) (kq : k ≠ q)
    (nc : ∀ n, (n = i ∨ n = j) → ¬ G.Meet q n k l)
    (side : (G.X i - G.X q) * (G.Y j - G.Y q) - (G.Y i - G.Y q) * (G.X j - G.X q) ≤
      (G.X k - G.X q) * (G.Y j - G.Y i) - (G.Y k - G.Y q) * (G.X j - G.X i)) :
    ¬ G.Meet i j k l := by
  rintro ⟨s, t, s0, s1, t0, t1, ex, ey⟩
  obtain ⟨n, hn, c, r, c0, c1, r0, r1, fx, fy⟩ := u.exit ki kj kq s0 s1 side
  refine nc n hn ⟨r, (1 - c) * t, r0, r1, mul_nonneg (by linarith) t0, by nlinarith, ?_, ?_⟩
  · rw [fx, ex]
    ring
  · rw [fy, ey]
    ring

lemma Up.cross (u : G.Up q i j) (ki : k ≠ i) (kj : k ≠ j) (kq : k ≠ q) (li : l ≠ i)
    (lj : l ≠ j) (lq : l ≠ q) (nc : ∀ n, (n = i ∨ n = j) → ¬ G.Meet q n k l) :
    ¬ G.Meet i j k l := by
  intro m
  by_cases h : (G.X i - G.X q) * (G.Y j - G.Y q) - (G.Y i - G.Y q) * (G.X j - G.X q) ≤
      (G.X k - G.X q) * (G.Y j - G.Y i) - (G.Y k - G.Y q) * (G.X j - G.X i)
  · exact u.cross_aux ki kj kq nc h m
  refine u.cross_aux li lj lq (fun n hn e => nc n hn e.rev) ?_ m.rev
  by_contra! h'
  push Not at h
  obtain ⟨s, t, s0, s1, t0, t1, ex, ey⟩ := m
  have key : (1 - t) * ((G.X k - G.X q) * (G.Y j - G.Y i) - (G.Y k - G.Y q) * (G.X j - G.X i)) +
      t * ((G.X l - G.X q) * (G.Y j - G.Y i) - (G.Y l - G.Y q) * (G.X j - G.X i)) =
      (G.X i - G.X q) * (G.Y j - G.Y q) - (G.Y i - G.Y q) * (G.X j - G.X q) := by
    linear_combination (-(G.Y j - G.Y i)) * ex + (G.X j - G.X i) * ey
  rcases t0.eq_or_lt with z | z
  · subst z
    linarith
  · nlinarith [mul_pos z (sub_pos.mpr h'), mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr h.le)]

lemma Up.above (u : G.Up q i j) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    |G.X i + s * (G.X j - G.X i) - G.X q| < G.Y i + s * (G.Y j - G.Y i) - G.Y q := by
  have h1 := u.1.2.2
  have h2 := u.2.2.2
  have h3 := u.1.2.1
  have h4 := u.2.2.1
  rw [abs_lt]
  rcases s0.eq_or_lt with z | z
  · subst z
    constructor <;> linarith
  · have p := mul_pos z (by linarith : 0 < (G.Y j - G.Y q) + (G.X j - G.X q))
    have p' := mul_pos z (by linarith : 0 < (G.Y j - G.Y q) - (G.X j - G.X q))
    have r := mul_nonneg (sub_nonneg.mpr s1) (by linarith : 0 ≤ (G.Y i - G.Y q) + (G.X i - G.X q))
    have r' := mul_nonneg (sub_nonneg.mpr s1) (by linarith : 0 ≤ (G.Y i - G.Y q) - (G.X i - G.X q))
    constructor <;> linarith

lemma Up.apex_touch (u : G.Up q i j) (t : G.Touch q l) (li : l ≠ i) (lj : l ≠ j) :
    ¬ G.Meet i j q l := by
  rintro ⟨s, r, s0, s1, r0, r1, ex, ey⟩
  have h := u.above s0 s1
  rw [ex, ey, add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_of_nonneg r0] at h
  have rp : 0 < r := by
    rcases r0.eq_or_lt with z | z
    · subst z
      simp at h
    · exact z
  rcases t.steep (lt_of_mul_lt_mul_left h r0) with g | g
  · exact lj (g.uniq u.2)
  · exact li (g.uniq u.1)

lemma Up.touch (u : G.Up q i j) (t : G.Touch k l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k)
    (jl : j ≠ l) : ¬ G.Meet i j k l := by
  by_cases hk : k = q
  · subst hk
    exact u.apex_touch t il.symm jl.symm
  by_cases hl : l = q
  · subst hl
    exact fun m => u.apex_touch t.symm ik.symm jk.symm m.rev
  refine u.cross ik.symm jk.symm hk il.symm jl.symm hl ?_
  rintro n (rfl | rfl)
  · exact touch_touch u.1.1 t (Ne.symm hk) (Ne.symm hl) ik il
  · exact touch_touch u.2.1 t (Ne.symm hk) (Ne.symm hl) jk jl

lemma Step.touch (a : G.Step i j) (t : G.Touch k l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k)
    (jl : j ≠ l) : ¬ G.Meet i j k l := by
  rcases a with a | ⟨q, u⟩ | ⟨q, a, b⟩
  · exact touch_touch a.1 t ik il jk jl
  · exact u.touch t ik il jk jl
  · intro m
    exact (Up.neg a b).touch (neg_touch.mpr t.symm) jk jl ik il m.neg.swap.rev.swap

lemma Up.step (u : G.Up q i j) (t : G.Step k l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k)
    (jl : j ≠ l) : ¬ G.Meet i j k l := by
  have fl := t.vec.flat
  by_cases hk : k = q
  · subst hk
    rintro ⟨s, r, s0, s1, r0, r1, ex, ey⟩
    have h := u.above s0 s1
    rw [ex, ey, add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_of_nonneg r0] at h
    have h1 := lt_of_mul_lt_mul_left h r0
    linarith [le_abs_self (G.X l - G.X k), le_abs_self (G.Y l - G.Y k)]
  by_cases hl : l = q
  · subst hl
    rintro ⟨s, r, s0, s1, r0, r1, ex, ey⟩
    have h := u.above s0 s1
    rw [ex, ey, show G.X k + r * (G.X l - G.X k) - G.X l = (1 - r) * (G.X k - G.X l) by ring,
      show G.Y k + r * (G.Y l - G.Y k) - G.Y l = (1 - r) * (G.Y k - G.Y l) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr r1)] at h
    have h1 := lt_of_mul_lt_mul_left h (sub_nonneg.mpr r1)
    linarith [neg_abs_le (G.X k - G.X l), neg_abs_le (G.Y l - G.Y k)]
  refine u.cross ik.symm jk.symm hk il.symm jl.symm hl ?_
  rintro n (rfl | rfl) m
  · exact t.touch u.1.1 hk ik.symm hl il.symm m.swap
  · exact t.touch u.2.1 hk jk.symm hl jl.symm m.swap

lemma neg_step : G.neg.Step j i ↔ G.Step i j := by
  unfold Step Flat Up
  rw [neg_touch]
  simp only [neg_ne, neg_nw]
  unfold Geo.neg
  simp only [neg_sub_neg]
  constructor
  · rintro (h | ⟨q, h⟩ | ⟨q, h⟩)
    · exact .inl h
    · exact .inr (.inr ⟨q, h.2, h.1⟩)
    · exact .inr (.inl ⟨q, h.2, h.1⟩)
  · rintro (h | ⟨q, h⟩ | ⟨q, h⟩)
    · exact .inl h
    · exact .inr (.inr ⟨q, h.2, h.1⟩)
    · exact .inr (.inl ⟨q, h.2, h.1⟩)

lemma Step.step (a : G.Step i j) (t : G.Step k l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k)
    (jl : j ≠ l) : ¬ G.Meet i j k l := by
  rcases a with a | ⟨q, u⟩ | ⟨q, a, b⟩
  · exact fun m => t.touch a.1 ik.symm jk.symm il.symm jl.symm m.swap
  · exact u.step t ik il jk jl
  · intro m
    exact (Up.neg a b).step (neg_step.mpr t) jl jk il ik m.neg.swap.rev.swap.rev

end Geo

end Geometry
section GoodHexagon

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma line_lt {q v : E} {o s t : ℝ} (ho : ‖q + o • v‖ < 1) (ht : ‖q + t • v‖ ≤ 1)
    (h : (o < s ∧ s < t) ∨ (t < s ∧ s < o)) : ‖q + s • v‖ < 1 := by
  have ne : t - o ≠ 0 := by
    rcases h with h | h
    · linarith [h.1, h.2]
    · linarith [h.1, h.2]
  set c := (s - o) / (t - o) with hc
  have c0 : 0 < c := by
    rcases h with h | h
    · exact div_pos (by linarith [h.1]) (by linarith [h.1, h.2])
    · exact div_pos_of_neg_of_neg (by linarith [h.2]) (by linarith [h.1, h.2])
  have c1 : c < 1 := by
    rcases h with h | h
    · exact (div_lt_one (by linarith [h.1, h.2])).mpr (by linarith [h.2])
    · exact (div_lt_one_of_neg (by linarith [h.1, h.2])).mpr (by linarith [h.1])
  have hs : s = (1 - c) * o + c * t := by
    have : c * (t - o) = s - o := div_mul_cancel₀ _ ne
    linarith
  have e : q + s • v = (1 - c) • (q + o • v) + c • (q + t • v) := by
    rw [hs]
    (match_scalars <;> ring1)
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg c0.le]
  nlinarith

lemma line_ge {q v : E} {r s t : ℝ} (rs : r < s) (st : s < t) (hr : ‖q + r • v‖ ≤ 1)
    (hs : ‖q + s • v‖ = 1) (ht : ‖q + t • v‖ ≤ 1) (o : ℝ) : 1 ≤ ‖q + o • v‖ := by
  by_contra! h
  rcases lt_trichotomy o s with e | e | e
  · exact (line_lt h ht (.inl ⟨e, st⟩)).ne hs
  · subst e
    exact h.ne hs
  · exact (line_lt h hr (.inr ⟨rs, e⟩)).ne hs

lemma line_finite {q v : E} {o : ℝ} (ho : ‖q + o • v‖ < 1) :
    {s : ℝ | ‖q + s • v‖ = 1}.Finite := by
  have a : ({s : ℝ | ‖q + s • v‖ = 1} ∩ Set.Ioi o).Subsingleton := by
    rintro s ⟨hs, os⟩ t ⟨ht, ot⟩
    rcases lt_trichotomy s t with e | e | e
    · exact absurd hs (line_lt ho ht.le (.inl ⟨os, e⟩)).ne
    · exact e
    · exact absurd ht (line_lt ho hs.le (.inl ⟨ot, e⟩)).ne
  have b : ({s : ℝ | ‖q + s • v‖ = 1} ∩ Set.Iio o).Subsingleton := by
    rintro s ⟨hs, os⟩ t ⟨ht, ot⟩
    rcases lt_trichotomy s t with e | e | e
    · exact absurd ht (line_lt ho hs.le (.inr ⟨e, ot⟩)).ne
    · exact e
    · exact absurd hs (line_lt ho ht.le (.inr ⟨e, os⟩)).ne
  refine (a.finite.union b.finite).subset fun s hs => ?_
  rcases lt_trichotomy s o with e | e | e
  · exact .inr ⟨hs, e⟩
  · subst e
    exact absurd hs ho.ne
  · exact .inl ⟨hs, e⟩

lemma norm_one {x y : E} (h : ‖y‖ = 1) (e : x = y) : ‖x‖ = 1 := by rw [e, h]

lemma norm_one' {x y : E} (h : ‖y‖ = 1) (e : x = -y) : ‖x‖ = 1 := by rw [e, norm_neg, h]

def Long (v : E) : Prop := ‖v‖ = 1 ∧ ∃ p : E, ∃ l : ℝ, 1 < l ∧ ‖p‖ = 1 ∧ ‖p + v‖ = 1 ∧
  ‖p + l • v‖ = 1

def LongAt (r d : E) : Prop := ‖r‖ = 1 ∧ ‖d‖ = 1 ∧ ∃ t : ℝ, 0 < t ∧ ‖r - t • d‖ = 1 ∧
  ‖r - (1 + t) • d‖ = 1

lemma LongAt.long {r d : E} (h : LongAt r d) : Long d := by
  obtain ⟨hr, hd, t, t0, a, b⟩ := h
  refine ⟨hd, r - (1 + t) • d, 1 + t, by linarith, b, ?_, ?_⟩
  · exact norm_one a (by (match_scalars <;> ring1))
  · exact norm_one hr (by (match_scalars <;> ring1))

lemma LongAt.neg {r d : E} (h : LongAt r d) : LongAt (-r) (-d) := by
  obtain ⟨hr, hd, t, t0, a, b⟩ := h
  refine ⟨by rwa [norm_neg], by rwa [norm_neg], t, t0, ?_, ?_⟩
  · exact norm_one' a (by (match_scalars <;> ring1))
  · exact norm_one' b (by (match_scalars <;> ring1))

lemma LongAt.flat {r d : E} (h : LongAt r d) {s : ℝ} : 1 ≤ ‖r - s • d‖ := by
  obtain ⟨hr, hd, t, t0, a, b⟩ := h
  have := line_ge (q := r) (v := d) (r := -(1 + t)) (s := -t) (t := 0) (by linarith) (by linarith)
    (by rw [neg_smul, ← sub_eq_add_neg, b]) (by rw [neg_smul, ← sub_eq_add_neg, a])
    (by rw [zero_smul, add_zero, hr]) (-s)
  rwa [neg_smul, ← sub_eq_add_neg] at this

lemma exists_form (dim : Module.finrank ℝ E = 2) {r : E} (hr : r ≠ 0) :
    ∃ g : E →ₗ[ℝ] ℝ, g r = 0 ∧ ∀ z, g z = 0 → ∃ c : ℝ, z = c • r := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  have sp := finrank_span_singleton (K := ℝ) hr
  have lt : Submodule.span ℝ {r} < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => ?_
    rw [h, finrank_top, dim] at sp
    omega
  obtain ⟨g, g0, le⟩ := Submodule.exists_le_ker_of_lt_top _ lt
  have hk : Module.finrank ℝ (LinearMap.ker g) = 1 := by
    have a := LinearMap.finrank_range_add_finrank_ker g
    rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr g0), finrank_top,
      Module.finrank_self, dim] at a
    omega
  have eq := Submodule.eq_of_le_of_finrank_eq le (by rw [sp, hk])
  refine ⟨g, le (Submodule.mem_span_singleton_self r), fun z hz => ?_⟩
  have : z ∈ Submodule.span ℝ {r} := by
    rw [eq]
    exact hz
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
  exact ⟨c, hc.symm⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma sides {S : Set E} {g : E → ℝ} (z : ∀ x ∈ S, g x ≠ 0)
    (h : ∀ x ∈ S, ∀ y ∈ S, 0 < g x * g y → x = y) : S.Finite := by
  have a : (S ∩ {x | 0 < g x}).Subsingleton :=
    fun x hx y hy => h x hx.1 y hy.1 (mul_pos hx.2 hy.2)
  have b : (S ∩ {x | g x < 0}).Subsingleton :=
    fun x hx y hy => h x hx.1 y hy.1 (mul_pos_of_neg_of_neg hx.2 hy.2)
  refine (a.finite.union b.finite).subset fun x hx => ?_
  rcases lt_or_gt_of_ne (z x hx) with e | e
  · exact .inr ⟨hx, e⟩
  · exact .inl ⟨hx, e⟩

lemma form_ratio {g : E →ₗ[ℝ] ℝ} {r x y : E} (k : ∀ z, g z = 0 → ∃ c : ℝ, z = c • r)
    (h : 0 < g x * g y) : ∃ l m : ℝ, 0 < m ∧ m = g y / g x ∧ y = l • r + m • x := by
  have hx : g x ≠ 0 := by
    intro e
    rw [e, zero_mul] at h
    exact lt_irrefl _ h
  have : g (y - (g y / g x) • x) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hx, sub_self]
  obtain ⟨l, hl⟩ := k _ this
  refine ⟨l, g y / g x, ?_, rfl, ?_⟩
  · have : g y / g x = g x * g y / (g x * g x) := by field_simp
    rw [this]
    exact div_pos h (mul_self_pos.mpr hx)
  · rw [← hl]
    (match_scalars <;> ring1)

lemma long_finite (dim : Module.finrank ℝ E = 2) (r : E) : {d | LongAt r d}.Finite := by
  by_cases hr : ‖r‖ = 1
  swap
  · exact Set.finite_empty.subset fun d h => (hr h.1).elim
  have r0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  obtain ⟨g, gr, k⟩ := exists_form dim r0
  have aux : ∀ d e : E, LongAt r d → LongAt r e → ∀ l m : ℝ, 0 < m → e = l • r + m • d →
      l ≤ 0 := by
    intro d e hd he l m m0 eq
    by_contra! l0
    set s := min 1 (1 / (l + m)) with hs
    have s0 : 0 < s := lt_min one_pos (by positivity)
    have s2 : s * (l + m) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (min_le_right 1 (1 / (l + m))) (by linarith : 0 ≤ l + m)
      rwa [one_div_mul_cancel (by linarith)] at this
    have f := he.flat (s := s)
    have dd : ‖r - d‖ ≤ 1 := by
      obtain ⟨_, _, t, t0, a, b⟩ := hd
      by_contra! q
      have key : r - d = (t / (1 + t)) • r + (1 / (1 + t)) • (r - (1 + t) • d) := by
        have : (1 : ℝ) + t ≠ 0 := by linarith
        match_scalars <;> field_simp
        ring
      have := norm_add_le ((t / (1 + t)) • r) ((1 / (1 + t)) • (r - (1 + t) • d))
      rw [← key, norm_smul, norm_smul, hr, b, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)] at this
      have e : t / (1 + t) * 1 + 1 / (1 + t) * 1 = 1 := by
        field_simp
        ring
      linarith
    have key : r - s • e = (1 - s * (l + m)) • r + (s * m) • (r - d) := by
      rw [eq]
      (match_scalars <;> ring1)
    rw [key] at f
    have := f.trans (norm_add_le _ _)
    rw [norm_smul, norm_smul, hr, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by positivity)] at this
    nlinarith [mul_pos s0 l0, mul_pos s0 m0, mul_le_mul_of_nonneg_left dd (mul_pos s0 m0).le]
  refine sides (g := g) ?_ ?_
  · intro d hd h0
    obtain ⟨c, rfl⟩ := k d h0
    have f := hd.flat (s := 1 / c)
    have c0 : c ≠ 0 := by
      rintro rfl
      have := hd.2.1
      simp at this
    rw [smul_smul, one_div_mul_cancel c0, one_smul, sub_self, norm_zero] at f
    linarith
  · intro d hd e he h
    obtain ⟨l, m, m0, _, eq⟩ := form_ratio k h
    have l1 := aux d e hd he l m m0 eq
    have l2 := aux e d he hd (-l / m) (1 / m) (by positivity) (by
      rw [eq]
      match_scalars <;> field_simp
      ring)
    have l3 : l = 0 := by
      refine le_antisymm l1 ?_
      by_contra! q
      have : 0 < -l / m := div_pos (by linarith) m0
      linarith
    subst l3
    have hm : ‖e‖ = ‖m • d‖ := by rw [eq, zero_smul, zero_add]
    rw [norm_smul, he.2.1, hd.2.1, Real.norm_of_nonneg m0.le, mul_one] at hm
    rw [eq, ← hm, zero_smul, zero_add, one_smul]

lemma circle_finite (dim : Module.finrank ℝ E = 2) {w : E} (hw : ‖w‖ = 1) (nl : ¬ Long w) :
    {a : E | ‖a‖ = 1 ∧ ‖a - w‖ = 1}.Finite := by
  have w0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  obtain ⟨g, gw, k⟩ := exists_form dim w0
  have aux : ∀ x y : E, (‖x‖ = 1 ∧ ‖x - w‖ = 1) → (‖y‖ = 1 ∧ ‖y - w‖ = 1) → ∀ l m : ℝ, 0 < m →
      m ≤ 1 → y = l • w + m • x → x = y := by
    rintro x y ⟨x1, x2⟩ ⟨y1, y2⟩ l m m0 m1 eq
    rcases m1.eq_or_lt with z | z
    · subst z
      rcases lt_trichotomy l 0 with q | q | q
      · refine (nl ⟨hw, y - w, 1 - l, by linarith, y2, by rwa [sub_add_cancel], ?_⟩).elim
        exact norm_one x1 (by rw [eq]; (match_scalars <;> ring1))
      · rw [eq, q, zero_smul, zero_add, one_smul]
      · refine (nl ⟨hw, x - w, 1 + l, by linarith, x2, by rwa [sub_add_cancel], ?_⟩).elim
        exact norm_one y1 (by rw [eq]; (match_scalars <;> ring1))
    · exfalso
      have o1 : ‖m • x + (0 : ℝ) • w‖ < 1 := by
        rw [zero_smul, add_zero, norm_smul, x1, Real.norm_of_nonneg m0.le, mul_one]
        exact z
      have o2 : ‖m • x + (-m) • w‖ < 1 := by
        rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, norm_smul, x2, Real.norm_of_nonneg m0.le,
          mul_one]
        exact z
      have p1 : ‖m • x + l • w‖ = 1 := by rw [← y1, eq, add_comm]
      have p2 : ‖m • x + (l - 1) • w‖ = 1 := norm_one y2 (by rw [eq]; (match_scalars <;> ring1))
      have l0 : 0 < l := by
        rcases lt_trichotomy l 0 with q | q | q
        · exact absurd p1 (line_lt o1 p2.le (.inr ⟨by linarith, q⟩)).ne
        · subst q
          exact absurd p1 o1.ne
        · exact q
      have l1 : l - 1 < -m := by
        rcases lt_trichotomy (l - 1) (-m) with q | q | q
        · exact q
        · rw [q] at p2
          exact absurd p2 o2.ne
        · exact absurd p2 (line_lt o2 p1.le (.inl ⟨q, by linarith⟩)).ne
      have := norm_add_le (m • x) (l • w)
      rw [p1, norm_smul, norm_smul, x1, hw, Real.norm_of_nonneg m0.le, Real.norm_of_nonneg l0.le]
        at this
      linarith
  refine sides (g := g) ?_ ?_
  · rintro a ⟨a1, a2⟩ h0
    obtain ⟨c, rfl⟩ := k a h0
    rw [norm_smul, hw, mul_one, Real.norm_eq_abs] at a1
    rw [show c • w - w = (c - 1) • w by (match_scalars <;> ring1), norm_smul, hw, mul_one, Real.norm_eq_abs] at a2
    rcases abs_cases c with p | p <;> rcases abs_cases (c - 1) with q | q <;> linarith
  · intro x hx y hy h
    obtain ⟨l, m, m0, em, eq⟩ := form_ratio k h
    rcases le_total m 1 with q | q
    · exact aux x y hx hy l m m0 q eq
    · refine (aux y x hy hx (-l / m) (1 / m) (by positivity) ((div_le_one m0).mpr q) ?_).symm
      rw [eq]
      match_scalars <;> field_simp
      ring

lemma sphere_connected (dim : Module.finrank ℝ E = 2) :
    IsPreconnected (Metric.sphere (0 : E) 1) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  refine isPreconnected_sphere ?_ 0 1
  rw [← Module.finrank_eq_rank, dim]
  norm_num

lemma exists_unit (dim : Module.finrank ℝ E = 2) : ∃ a : E, ‖a‖ = 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact exists_norm_eq E zero_le_one

lemma partner (dim : Module.finrank ℝ E = 2) {a : E} (ha : ‖a‖ = 1) :
    ∃ b : E, ‖b‖ = 1 ∧ ‖b - a‖ = 1 := by
  have c : ContinuousOn (fun z : E => ‖z - a‖) (Metric.sphere 0 1) := by fun_prop
  have h := (sphere_connected dim).intermediate_value (a := a) (b := -a) (by simpa using ha)
    (by simpa using ha) c
  have : (1 : ℝ) ∈ Set.Icc ‖a - a‖ ‖-a - a‖ := by
    rw [sub_self, norm_zero, show -a - a = (-2 : ℝ) • a by (match_scalars <;> ring1), norm_smul, ha]
    norm_num
  obtain ⟨b, hb, e⟩ := h this
  exact ⟨b, by simpa using hb, e⟩

lemma pick (dim : Module.finrank ℝ E = 2)
    (nb : ¬ ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖x + y‖ = 2 ∧ ‖x - y‖ = 2)
    {F : Set E} (hF : F.Finite) (F1 : ∀ w ∈ F, ‖w‖ = 1) :
    ∃ a : E, ‖a‖ = 1 ∧ a ∉ F ∧ ∀ w ∈ F, ‖a - w‖ ≠ 1 := by
  by_cases long : ∃ v : E, Long v
  · obtain ⟨v, hv, p, l, l1, p0, p1, pl⟩ := long
    have ge := line_ge (q := p) (v := v) (r := 0) (s := 1) (t := l) one_pos l1
      (by rw [zero_smul, add_zero, p0]) (by rw [one_smul, p1]) pl.le
    have cont : Continuous fun s : ℝ => ‖p + s • v‖ := by fun_prop
    set I := {s : ℝ | ‖p + s • v‖ ≤ 1} with hI
    have cl : IsClosed I := isClosed_le cont continuous_const
    have bd : I ⊆ Set.Icc (-2) 2 := by
      intro s hs
      have h1 : ‖s • v‖ ≤ ‖p + s • v‖ + ‖p‖ := by
        have := norm_sub_le (p + s • v) p
        rwa [add_sub_cancel_left] at this
      rw [norm_smul, hv, mul_one, p0, Real.norm_eq_abs] at h1
      have hs' : ‖p + s • v‖ ≤ 1 := hs
      exact abs_le.mp (by linarith)
    have cp : IsCompact I := isCompact_Icc.of_isClosed_subset cl bd
    have ne : I.Nonempty := ⟨0, by simp [hI, p0]⟩
    have m0 := cp.sInf_mem ne
    have m1 := cp.sSup_mem ne
    set s₀ := sInf I
    set s₁ := sSup I
    have b0 : ∀ s ∈ I, s₀ ≤ s := fun s hs => csInf_le cp.bddBelow hs
    have b1 : ∀ s ∈ I, s ≤ s₁ := fun s hs => le_csSup cp.bddAbove hs
    have z0 := b0 0 (by simp [hI, p0])
    have zl := b1 l pl.le
    have mem : ∀ s, s₀ ≤ s → s ≤ s₁ → ‖p + s • v‖ = 1 := by
      intro s h0 h1
      refine le_antisymm ?_ (ge s)
      have cv : Convex ℝ I := by
        intro s hs t ht a b a0 b0 ab
        have : p + (a • s + b • t) • v = a • (p + s • v) + b • (p + t • v) := by
          have hb : b = 1 - a := by linarith
          subst hb
          simp only [smul_eq_mul]
          (match_scalars <;> ring1)
        change ‖p + (a • s + b • t) • v‖ ≤ 1
        rw [this]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg a0, Real.norm_of_nonneg b0]
        have hs' : ‖p + s • v‖ ≤ 1 := hs
        have ht' : ‖p + t • v‖ ≤ 1 := ht
        nlinarith
      exact cv.ordConnected.out m0 m1 ⟨h0, h1⟩
    have width : s₁ - s₀ < 2 := by
      by_contra! w
      refine nb ⟨p + (s₀ + 2) • v, -(p + s₀ • v), mem _ (by linarith) (by linarith), ?_, ?_, ?_⟩
      · rw [norm_neg]
        exact mem _ le_rfl (by linarith)
      · rw [show p + (s₀ + 2) • v + -(p + s₀ • v) = (2 : ℝ) • v by (match_scalars <;> ring1), norm_smul, hv]
        norm_num
      · rw [show p + (s₀ + 2) • v - -(p + s₀ • v) = (2 : ℝ) • (p + (s₀ + 1) • v) by (match_scalars <;> ring1),
          norm_smul, mem _ (by linarith) (by linarith)]
        norm_num
    have bad : ∀ w ∈ F, {s : ℝ | s ∈ Set.Ioo (s₁ - 1) (s₀ + 1) ∧ ‖p + s • v - w‖ = 1}.Finite := by
      intro w hw
      by_cases pv : w = v ∨ w = -v
      · refine Set.finite_empty.subset ?_
        rintro s ⟨⟨h0, h1⟩, h⟩
        exfalso
        rcases pv with rfl | rfl
        · have := b0 (s - 1) (by
            exact (norm_one h (by (match_scalars <;> ring1)) : ‖p + (s - 1) • w‖ = 1).le)
          linarith
        · have := b1 (s + 1) (by
            exact (norm_one h (by (match_scalars <;> ring1)) : ‖p + (s + 1) • v‖ = 1).le)
          linarith
      · have v0 : v ≠ 0 := by
          rintro rfl
          simp at hv
        obtain ⟨g, gv, k⟩ := exists_form dim v0
        have gp : g p ≠ 0 := by
          intro h0
          obtain ⟨c, hc⟩ := k p h0
          have := ge (-c)
          rw [neg_smul, ← hc, add_neg_cancel, norm_zero] at this
          linarith
        set c := g w / g p with hc
        obtain ⟨t, ht⟩ := k (w - c • p) (by
          rw [map_sub, map_smul, smul_eq_mul, hc, div_mul_cancel₀ _ gp, sub_self])
        have hw' : w = c • p + t • v := by rw [← ht]; (match_scalars <;> ring1)
        have low : ∀ e x : ℝ, |e| ≤ ‖e • p + x • v‖ := by
          intro e x
          rcases eq_or_ne e 0 with rfl | he
          · simp
          · rw [show e • p + x • v = e • (p + (x / e) • v) by
              match_scalars <;> field_simp, norm_smul, Real.norm_eq_abs]
            exact le_mul_of_one_le_right (abs_nonneg _) (ge _)
        have cw := low c t
        rw [← hw', F1 w hw] at cw
        have c0 : c ≠ 0 := by
          intro h0
          rw [h0, zero_smul, zero_add] at hw'
          have h1 := F1 w hw
          rw [hw', norm_smul, hv, mul_one, Real.norm_eq_abs] at h1
          rcases (abs_eq zero_le_one).mp h1 with q | q
          · exact pv (.inl (by rw [hw', q, one_smul]))
          · exact pv (.inr (by rw [hw', q, neg_one_smul]))
        rcases lt_or_ge |1 - c| 1 with q | q
        · have fin := line_finite (q := p - w) (v := v) (o := t) (by
            rw [hw', show p - (c • p + t • v) + t • v = (1 - c) • p by (match_scalars <;> ring1), norm_smul, p0,
              mul_one, Real.norm_eq_abs]
            exact q)
          refine fin.subset fun s hs => ?_
          exact norm_one hs.2 (by (match_scalars <;> ring1))
        · refine Set.finite_empty.subset ?_
          rintro s ⟨_, h⟩
          exfalso
          have h2 := low (1 - c) (s - t)
          rw [show (1 - c) • p + (s - t) • v = p + s • v - w by rw [hw']; (match_scalars <;> ring1), h] at h2
          rcases abs_cases (1 - c) with q' | q' <;> rcases abs_cases c with r' | r' <;>
            first
            | linarith
            | exact c0 (by linarith)
    have self : {s : ℝ | p + s • v ∈ F}.Finite := by
      refine hF.preimage (f := fun s : ℝ => p + s • v) (Set.injOn_of_injective ?_)
      intro s t h
      have h' : (s - t) • v = 0 := by
        have : p + s • v = p + t • v := h
        rw [sub_smul, sub_eq_zero]
        exact add_left_cancel this
      rcases smul_eq_zero.mp h' with q | q
      · linarith
      · rw [q, norm_zero] at hv
        exact absurd hv zero_ne_one
    have inf : (Set.Ioo (s₁ - 1) (s₀ + 1)).Infinite := Set.Ioo_infinite (by linarith)
    obtain ⟨s, hs, hn⟩ := inf.exists_notMem_finite ((hF.biUnion bad).union self)
    refine ⟨p + s • v, mem s (by linarith [hs.1]) (by linarith [hs.2]), ?_, ?_⟩
    · exact fun h => hn (.inr h)
    · exact fun w hw h => hn (.inl (Set.mem_biUnion hw ⟨hs, h⟩))
  · push Not at long
    have inf : (Metric.sphere (0 : E) 1).Infinite := by
      refine (sphere_connected dim).infinite_of_nontrivial ?_
      obtain ⟨a, ha⟩ := exists_unit dim
      refine ⟨a, by simpa using ha, -a, by simpa using ha, fun h => ?_⟩
      have : (2 : ℝ) • a = 0 := by
        rw [two_smul]
        nth_rw 1 [h]
        exact neg_add_cancel a
      rcases smul_eq_zero.mp this with q | q
      · norm_num at q
      · rw [q, norm_zero] at ha
        exact zero_ne_one ha
    obtain ⟨a, ha, hn⟩ := inf.exists_notMem_finite
      ((hF.biUnion fun w hw => circle_finite dim (F1 w hw) (long w)).union hF)
    have ha' : ‖a‖ = 1 := by simpa using ha
    exact ⟨a, ha', fun h => hn (.inr h),
      fun w hw h => hn (.inl (Set.mem_biUnion hw ⟨ha', h⟩))⟩

def Free (W : Set E) (h : E) : Prop :=
  ∀ r ∈ W, ‖r‖ = 1 → r ≠ h ∧ r ≠ -h ∧ ¬ LongAt r h ∧ ¬ LongAt r (-h)

lemma good_hexagon (dim : Module.finrank ℝ E = 2)
    (nb : ¬ ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖x + y‖ = 2 ∧ ‖x - y‖ = 2)
    {W : Set E} (hW : W.Finite) (sym : ∀ r ∈ W, -r ∈ W) :
    ∃ a b : E, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖b - a‖ = 1 ∧ Free W a ∧ Free W b ∧ Free W (b - a) := by
  set F := {d : E | ‖d‖ = 1 ∧ (d ∈ W ∨ ∃ r ∈ W, LongAt r d)} with hF
  have fin : F.Finite := by
    refine (hW.union (hW.biUnion fun r _ => long_finite dim r)).subset ?_
    rintro d ⟨_, h | ⟨r, hr, h⟩⟩
    · exact .inl h
    · exact .inr (Set.mem_biUnion hr h)
  have negF : ∀ d ∈ F, -d ∈ F := by
    rintro d ⟨d1, h | ⟨r, hr, h⟩⟩
    · exact ⟨by rwa [norm_neg], .inl (sym d h)⟩
    · exact ⟨by rwa [norm_neg], .inr ⟨-r, sym r hr, h.neg⟩⟩
  have free : ∀ h, ‖h‖ = 1 → h ∉ F → Free W h := by
    intro h h1 hn r hr _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl
      exact hn ⟨h1, .inl hr⟩
    · rintro rfl
      exact hn ⟨h1, .inl (by simpa using sym _ hr)⟩
    · exact fun q => hn ⟨h1, .inr ⟨r, hr, q⟩⟩
    · exact fun q => hn ⟨h1, .inr ⟨-r, sym r hr, by simpa using q.neg⟩⟩
  obtain ⟨a, a1, an, aw⟩ := pick dim nb fin fun w hw => hw.1
  obtain ⟨b, b1, c1⟩ := partner dim a1
  refine ⟨a, b, a1, b1, c1, free a a1 an, free b b1 ?_, free _ c1 ?_⟩
  · exact fun h => aw b h (by rwa [norm_sub_rev])
  · intro h
    refine aw _ (negF _ h) ?_
    rw [show a - -(b - a) = b by abel]
    exact b1

lemma cone_lt {h h' r : E} {s t : ℝ} (h1 : ‖h‖ = 1) (h2 : ‖h'‖ = 1)
    (h3 : ‖h' - h‖ = 1) (f1 : r ≠ h ∧ ¬ LongAt r h) (f2 : r ≠ h' ∧ ¬ LongAt r h')
    (hr : ‖r‖ = 1) (s0 : 0 ≤ s) (t0 : 0 ≤ t) (e : r = s • h + t • h') : s < 1 ∧ t < 1 := by
  have key : ∀ h h' : E, ∀ s t : ℝ, ‖h‖ = 1 → ‖h'‖ = 1 → ‖h' - h‖ = 1 → r ≠ h' → ¬ LongAt r h →
      0 ≤ s → 0 ≤ t → r = s • h + t • h' → t < 1 := by
    intro h h' s t h1 h2 h3 f1 f2 s0 t0 e
    have le : t ≤ 1 := by
      have := norm_add_le r (s • (h' - h))
      rw [show r + s • (h' - h) = (s + t) • h' by rw [e]; (match_scalars <;> ring1), norm_smul, norm_smul, h2, h3, hr,
        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg s0] at this
      linarith
    refine lt_of_le_of_ne le fun q => ?_
    subst q
    rcases s0.eq_or_lt with z | z
    · exact f1 (by rw [e, ← z, zero_smul, zero_add, one_smul])
    · refine f2 ⟨hr, h1, s, z, ?_, ?_⟩
      · exact norm_one h2 (by rw [e]; (match_scalars <;> ring1))
      · exact norm_one h3 (by rw [e]; (match_scalars <;> ring1))
  exact ⟨key h' h t s h2 h1 (by rwa [norm_sub_rev]) f1.1 f2.2 t0 s0 (by rw [e, add_comm]),
    key h h' s t h1 h2 h3 f2.1 f1.2 s0 t0 e⟩

end GoodHexagon
section Extension

lemma Hex.flat_le {M : ℝ → ℝ → ℝ} (h : Hex M) (x : ℝ) : M x 0 ≤ |x| :=
  h.le le_rfl (by rw [abs_zero]; linarith [abs_nonneg x])

lemma Tri.inner {R : ℝ → ℝ → ℝ} (h : Tri R) {A g v m : ℝ} (Rv : R v m = 1) (A0 : 0 < A)
    (g0 : 0 < g) (v0 : 0 < v) (v1 : v < 1) (m0 : 0 < m) (m1 : m < 1) (gm : g < m) (Av : A < v) :
    R A g < 1 := by
  rcases le_total (g * v) (A * m) with q | q
  · have k := h.add (g / m * v) (g / m * m) (A - g / m * v) 0
    rw [h.smul, Rv, h.fst_ax, add_zero, div_mul_cancel₀ _ m0.ne', add_sub_cancel] at k
    have r0 : 0 ≤ A - g / m * v := by
      rw [div_mul_eq_mul_div, sub_nonneg]
      exact (div_le_iff₀ m0).mpr q
    rw [abs_of_pos (div_pos g0 m0), abs_of_nonneg r0] at k
    have r1 : g / m < 1 := (div_lt_one m0).mpr gm
    nlinarith [mul_pos (sub_pos.mpr r1) (sub_pos.mpr v1)]
  · have k := h.add (A / v * v) (A / v * m) 0 (g - A / v * m)
    rw [h.smul, Rv, h.snd_ax, add_zero, div_mul_cancel₀ _ v0.ne', add_sub_cancel] at k
    have r0 : 0 ≤ g - A / v * m := by
      rw [div_mul_eq_mul_div, sub_nonneg]
      exact (div_le_iff₀ v0).mpr q
    rw [abs_of_pos (div_pos A0 v0), abs_of_nonneg r0] at k
    have r1 : A / v < 1 := (div_lt_one v0).mpr Av
    nlinarith [mul_pos (sub_pos.mpr r1) (sub_pos.mpr m1)]

lemma Fan.far {M : ℝ → ℝ → ℝ} {u₁ u₂ v₁ v₂ : ℝ} (h : Hex M) (f : Fan M u₁ u₂ v₁ v₂) {s t : ℝ}
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 < t) (t1 : t < 1 / 2) (pos : 0 < v₂ - u₂)
    (c : 1 ≤ M ((1 - s) * (v₁ - u₁) + t) ((1 - s) * (v₂ - u₂))) :
    M (s * (v₁ - u₁) - t) (s * (v₂ - u₂)) < 1 := by
  obtain ⟨hu, hv, u0, u1, u2, u3, v0, v1, v2, v3, sep⟩ := f
  have lt : v₂ - u₂ < v₁ - u₁ := by linarith
  have W0 : 0 < v₁ - u₁ := by linarith
  have W2 : v₁ - u₁ < 2 := by linarith
  have c1 : 1 ≤ (1 - s) * (v₁ - u₁) + t := by
    have a0 : 0 ≤ (1 - s) * (v₁ - u₁) := mul_nonneg (by linarith) W0.le
    have a1 : 0 ≤ (1 - s) * (v₂ - u₂) := mul_nonneg (by linarith) pos.le
    have a2 : (1 - s) * (v₂ - u₂) ≤ (1 - s) * (v₁ - u₁) :=
      mul_le_mul_of_nonneg_left lt.le (by linarith)
    refine c.trans (h.le ?_ ?_)
    · rw [abs_of_nonneg (by linarith)]
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg a1]
      linarith
  have b1 : 0 ≤ s * (v₂ - u₂) := mul_nonneg s0 pos.le
  have b2 : s * (v₂ - u₂) ≤ s * (v₁ - u₁) := mul_le_mul_of_nonneg_left lt.le s0
  set A := s * (v₁ - u₁) - t with hA
  have A1 : A ≤ v₁ - u₁ - 1 := by linarith
  rcases le_or_gt A 0 with z | z
  · refine h.lt ?_ ?_
    · rw [abs_of_nonpos z]
      linarith [mul_nonneg s0 W0.le]
    · rw [abs_of_nonpos z, abs_of_nonneg b1]
      linarith
  rcases le_or_gt (s * (v₂ - u₂)) A with y | y
  · refine h.lt ?_ ?_
    · rw [abs_of_pos z]
      linarith
    · rw [abs_of_pos z, abs_of_nonneg b1]
      linarith
  set g := (s * (v₂ - u₂) - A) / 2 with hg
  set m := (v₂ - v₁) / 2 with hm
  have g0 : 0 < g := by linarith
  have m1 : m < 1 := by linarith
  have m0 : 0 < m := by linarith
  have e1 : 2 * g ≤ t - 2 * s * (1 - m) := by
    have : 2 * g = s * ((v₂ - u₂) - (v₁ - u₁)) + t := by rw [hg, hA]; ring
    rw [this]
    have : (v₂ - u₂) - (v₁ - u₁) ≤ -2 * (1 - m) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this s0]
  have e2 : t < 2 * s := by nlinarith
  have gm : g < m := by nlinarith [mul_pos (sub_pos.mpr e2) (sub_pos.mpr m1), mul_pos t0 m0]
  have Rv : M v₁ (v₁ + 2 * m) = 1 := by
    rw [← hv]
    congr 1
    rw [hm]
    ring
  have goal := h.tri₂.inner (m := m) Rv z g0 v0 v1 m0 m1 gm (by linarith)
  have last : s * (v₂ - u₂) = A + 2 * g := by rw [hg]; ring
  rw [last]
  exact goal

namespace Geo

variable {V : Type u} {G : Geo V} {i j k l q n : V}

lemma touch_far (a : G.Touch i j) (li : l ≠ i) (lj : l ≠ j) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    1 / 2 ≤ G.M (G.X l - (G.X i + s * (G.X j - G.X i))) (G.Y l - (G.Y i + s * (G.Y j - G.Y i))) := by
  have h := G.hex
  have e1 := G.sep i l li.symm
  have e2 := G.sep j l lj.symm
  unfold Touch at a
  have k1 := h.add (G.X l - (G.X i + s * (G.X j - G.X i))) (G.Y l - (G.Y i + s * (G.Y j - G.Y i)))
    (s * (G.X j - G.X i)) (s * (G.Y j - G.Y i))
  have k2 := h.add (G.X l - (G.X i + s * (G.X j - G.X i))) (G.Y l - (G.Y i + s * (G.Y j - G.Y i)))
    (-(1 - s) * (G.X j - G.X i)) (-(1 - s) * (G.Y j - G.Y i))
  rw [h.smul, a, abs_of_nonneg s0] at k1
  rw [h.smul, a, abs_neg, abs_of_nonneg (sub_nonneg.mpr s1)] at k2
  rw [show G.X l - (G.X i + s * (G.X j - G.X i)) + s * (G.X j - G.X i) = G.X l - G.X i by ring,
    show G.Y l - (G.Y i + s * (G.Y j - G.Y i)) + s * (G.Y j - G.Y i) = G.Y l - G.Y i by ring] at k1
  rw [show G.X l - (G.X i + s * (G.X j - G.X i)) + -(1 - s) * (G.X j - G.X i) = G.X l - G.X j by
      ring,
    show G.Y l - (G.Y i + s * (G.Y j - G.Y i)) + -(1 - s) * (G.Y j - G.Y i) = G.Y l - G.Y j by
      ring] at k2
  linarith

lemma touch_site (a : G.Touch i j) (li : l ≠ i) (lj : l ≠ j) {s k : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (hk : k < 1 / 2) (hx : |G.X i + s * (G.X j - G.X i) - G.X l| ≤ k)
    (hy : G.Y i + s * (G.Y j - G.Y i) = G.Y l) : False := by
  have h := touch_far a li lj s0 s1
  rw [hy, sub_self] at h
  have := h.trans (G.hex.flat_le _)
  rw [abs_sub_comm] at this
  linarith

lemma Up.site (u : G.Up q i j) (li : l ≠ i) (lj : l ≠ j) {s k : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (hk : k < 1 / 2) (hx : |G.X i + s * (G.X j - G.X i) - G.X l| ≤ k)
    (hy : G.Y i + s * (G.Y j - G.Y i) = G.Y l) : False := by
  have h := G.hex
  by_cases lq : l = q
  · subst lq
    have := u.above s0 s1
    rw [hy, sub_self] at this
    exact (abs_nonneg _).not_gt this
  by_cases side : (G.X i - G.X q) * (G.Y j - G.Y q) - (G.Y i - G.Y q) * (G.X j - G.X q) ≤
      (G.X l - G.X q) * (G.Y j - G.Y i) - (G.Y l - G.Y q) * (G.X j - G.X i)
  · obtain ⟨n, hn, c, r, c0, c1, r0, r1, ex, ey⟩ := u.exit li lj lq s0 s1 side
    have t : G.Touch q n ∧ l ≠ n := by
      rcases hn with rfl | rfl
      · exact ⟨u.1.1, li⟩
      · exact ⟨u.2.1, lj⟩
    refine touch_site t.1 lq t.2 r0 r1 hk ?_ (by rw [ey, hy]; ring)
    rw [ex, show (1 - c) * (G.X i + s * (G.X j - G.X i)) + c * G.X l - G.X l =
      (1 - c) * (G.X i + s * (G.X j - G.X i) - G.X l) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr c1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hx
  · push Not at side
    set t := G.X i + s * (G.X j - G.X i) - G.X l with ht
    have key : 0 < t * (G.Y j - G.Y i) := by
      have : (G.X i - G.X q) * (G.Y j - G.Y q) - (G.Y i - G.Y q) * (G.X j - G.X q) -
          ((G.X l - G.X q) * (G.Y j - G.Y i) - (G.Y l - G.Y q) * (G.X j - G.X i)) =
          t * (G.Y j - G.Y i) := by
        rw [ht, ← hy]
        ring
      linarith
    have e1 := G.sep i l li.symm
    have e2 := G.sep l j lj
    have x1 : G.X l - G.X i = s * (G.X j - G.X i) - t := by rw [ht]; ring
    have x2 : G.X j - G.X l = (1 - s) * (G.X j - G.X i) + t := by rw [ht]; ring
    have y1 : G.Y l - G.Y i = s * (G.Y j - G.Y i) := by rw [← hy]; ring
    have y2 : G.Y j - G.Y l = (1 - s) * (G.Y j - G.Y i) := by rw [← hy]; ring
    rw [x1, y1] at e1
    rw [x2, y2] at e2
    have f := u.fan
    have w1 : G.X j - G.X q - (G.X i - G.X q) = G.X j - G.X i := by ring
    have w2 : G.Y j - G.Y q - (G.Y i - G.Y q) = G.Y j - G.Y i := by ring
    obtain ⟨b1, b2⟩ := abs_le.mp hx
    rcases lt_trichotomy t 0 with z | z | z
    · have neg : G.Y j - G.Y i < 0 := by
        by_contra! q
        nlinarith
      have g := (f.mirror h).far h.mirror (s := 1 - s) (t := -t) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by
          convert e1 using 1
          rw [← h.neg]
          congr 1 <;> ring)
      have g' : G.M ((1 - s) * (G.X j - G.X i) + t) ((1 - s) * (G.Y j - G.Y i)) < 1 := by
        convert g using 1
        rw [← h.neg]
        congr 1 <;> ring
      linarith
    · rw [z, zero_mul] at key
      exact lt_irrefl _ key
    · have pos : 0 < G.Y j - G.Y i := by
        by_contra! q
        nlinarith
      have g := f.far h s0 s1 z (by linarith) (by rwa [w2]) (by rwa [w1, w2])
      rw [w1, w2] at g
      linarith

lemma Step.site (a : G.Step i j) (li : l ≠ i) (lj : l ≠ j) {s k : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (hk : k < 1 / 2) (hx : |G.X i + s * (G.X j - G.X i) - G.X l| ≤ k)
    (hy : G.Y i + s * (G.Y j - G.Y i) = G.Y l) : False := by
  rcases a with a | ⟨q, u⟩ | ⟨q, a, b⟩
  · exact touch_site a.1 li lj s0 s1 hk hx hy
  · exact u.site li lj s0 s1 hk hx hy
  · refine (Up.neg a b).site lj li (s := 1 - s) (by linarith) (by linarith) hk ?_ ?_
    · unfold Geo.neg
      simp only
      rw [← abs_neg]
      convert hx using 2
      ring
    · unfold Geo.neg
      simp only
      rw [← hy]
      ring

lemma site_site (ne : i ≠ j) {k t : ℝ} (hk : k < 1 / 2) (a : |t - G.X i| ≤ k)
    (b : |t - G.X j| ≤ k) : G.Y i ≠ G.Y j := by
  intro e
  have s := G.sep i j ne
  rw [e, sub_self] at s
  have := s.trans (G.hex.flat_le _)
  obtain ⟨a1, a2⟩ := abs_le.mp a
  obtain ⟨b1, b2⟩ := abs_le.mp b
  have : |G.X j - G.X i| ≤ 2 * k := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

lemma wedge {k d e s : ℝ} (t : G.Touch i j) (li : l ≠ i) (d2 : d ^ 2 = 1) (e2 : e ^ 2 = 1)
    (x0 : 0 < d * (G.X j - G.X i)) (xk : d * (G.X j - G.X i) ≤ 2 * k) (hk : k < 1 / 2)
    (y1 : 1 < e * (G.Y j - G.Y i)) (s0 : 0 ≤ s) (sx : 2 * s ≤ d * (G.X j - G.X i))
    (lx : d * (G.X l - G.X i) = s + k) (ly : -s ≤ e * (G.Y l - G.Y i))
    (lt : e * (G.Y l - G.Y i) * (d * (G.X j - G.X i)) ≤ e * (G.Y j - G.Y i) * s) : False := by
  have h := G.hex
  have sp := G.sep i l li.symm
  have da : |d| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, d2, one_pow]
  have ea : |e| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, e2, one_pow]
  have ax : |G.X l - G.X i| = s + k := by
    rw [← one_mul |G.X l - G.X i|, ← da, ← abs_mul, lx, abs_of_nonneg (by linarith)]
  rcases le_or_gt (e * (G.Y l - G.Y i)) 0 with z | z
  · have ay : |G.Y l - G.Y i| ≤ s := by
      rw [← one_mul |G.Y l - G.Y i|, ← ea, ← abs_mul, abs_of_nonpos z]
      linarith
    have := h.lt (x := G.X l - G.X i) (y := G.Y l - G.Y i) (by rw [ax]; linarith)
      (by rw [ax]; linarith)
    linarith
  · set y := e * (G.Y l - G.Y i) with hy
    set D := e * (G.Y j - G.Y i) with hD
    set x := d * (G.X j - G.X i) with hx
    have D0 : 0 < D := by linarith
    set r := y / D with hr
    have r0 : 0 < r := div_pos z D0
    have rx : r * x ≤ s := by
      rw [hr, div_mul_eq_mul_div, div_le_iff₀ D0]
      linarith
    have eY : G.Y l - G.Y i = r * (G.Y j - G.Y i) := by
      have : D * (G.Y l - G.Y i) = y * (G.Y j - G.Y i) := by rw [hD, hy]; ring
      rw [hr, div_mul_eq_mul_div, eq_div_iff D0.ne']
      linarith
    have k1 := h.add (r * (G.X j - G.X i)) (r * (G.Y j - G.Y i))
      (G.X l - G.X i - r * (G.X j - G.X i)) 0
    rw [h.smul, t, abs_of_pos r0, mul_one, add_sub_cancel, add_zero, ← eY] at k1
    have k2 := h.flat_le (G.X l - G.X i - r * (G.X j - G.X i))
    have k3 : |G.X l - G.X i - r * (G.X j - G.X i)| = s + k - r * x := by
      rw [← one_mul |_|, ← da, ← abs_mul, show d * (G.X l - G.X i - r * (G.X j - G.X i)) =
        s + k - r * x by rw [← lx, hx]; ring, abs_of_nonneg (by linarith)]
    have x1 : x ≤ 1 := by linarith
    have r1 : r ≤ 1 / 2 := by
      by_contra! q
      nlinarith
    nlinarith [mul_nonneg r0.le (sub_nonneg.mpr x1)]

lemma exists_width [Finite V] (G : Geo V) : ∃ k : ℝ, 0 < k ∧ k < 1 / 2 ∧
    ∀ i j, |G.X j - G.X i| < 1 → |G.X j - G.X i| ≤ 2 * k := by
  set S := insert (1 / 2 : ℝ) (Set.range (fun p : V × V => |G.X p.2 - G.X p.1|) ∩ Set.Iio 1)
    with hS
  have fin : S.Finite := ((Set.finite_range _).inter_of_left _).insert _
  obtain ⟨m, hm, mx⟩ := Set.exists_max_image S id fin ⟨_, Set.mem_insert _ _⟩
  have m0 : (1 / 2 : ℝ) ≤ m := mx _ (Set.mem_insert _ _)
  have m1 : m < 1 := by
    rcases hm with rfl | hm
    · norm_num
    · exact hm.2
  refine ⟨m / 2, by linarith, by linarith, fun i j h => ?_⟩
  have := mx _ (Set.mem_insert_of_mem _ ⟨⟨(i, j), rfl⟩, h⟩)
  simp only [id] at this
  linarith

end Geo

end Extension

section Coordinates

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def plane (a b : E) (x y : ℝ) : ℝ := ‖((x - y) / 2) • a + ((x + y) / 2) • b‖

lemma plane_hex (nb : ¬ ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖x + y‖ = 2 ∧ ‖x - y‖ = 2)
    {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖b - a‖ = 1) : Hex (plane a b) := by
  refine ⟨fun x y u v => ?_, fun c x y => ?_, ?_, ?_, ?_, fun x y => ?_, fun x y u v e f g k => ?_⟩
  · unfold plane
    refine le_trans (le_of_eq (congrArg norm ?_)) (norm_add_le _ _)
    (match_scalars <;> ring1)
  · unfold plane
    rw [← Real.norm_eq_abs, ← norm_smul]
    congr 1
    (match_scalars <;> ring1)
  · exact norm_one ha (by (match_scalars <;> ring1))
  · exact norm_one hb (by (match_scalars <;> ring1))
  · exact norm_one hc (by (match_scalars <;> ring1))
  · obtain ⟨g, g1, e⟩ := exists_dual_vector'' ℝ (((x - y) / 2) • a + ((x + y) / 2) • b)
    have lin : ∀ u v : ℝ, (g a + g b) / 2 * u + (g b - g a) / 2 * v =
        g (((u - v) / 2) • a + ((u + v) / 2) • b) := by
      intro u v
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    refine ⟨(g a + g b) / 2, (g b - g a) / 2, ?_, fun u v => ?_⟩
    · rw [lin, e]
      rfl
    · rw [lin]
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine (g.le_opNorm _).trans ?_
      exact mul_le_of_le_one_left (norm_nonneg _) g1
  · refine nb ⟨_, _, e, f, Eq.trans (congrArg norm ?_) g, Eq.trans (congrArg norm ?_) k⟩ <;> (match_scalars <;> ring1)

lemma plane_coords (dim : Module.finrank ℝ E = 2) {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖b - a‖ = 1) (z : E) : ∃ x y : ℝ, z = ((x - y) / 2) • a + ((x + y) / 2) • b := by
  have a0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  obtain ⟨g, ga, k⟩ := exists_form dim a0
  have gb : g b ≠ 0 := by
    intro h
    obtain ⟨c, rfl⟩ := k b h
    rw [norm_smul, ha, mul_one, Real.norm_eq_abs] at hb
    rw [show c • a - a = (c - 1) • a by (match_scalars <;> ring1), norm_smul, ha, mul_one, Real.norm_eq_abs] at hc
    rcases abs_cases c with p | p <;> rcases abs_cases (c - 1) with q | q <;> linarith
  obtain ⟨c, hz⟩ := k (z - (g z / g b) • b) (by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ gb, sub_self])
  refine ⟨g z / g b + c, g z / g b - c, ?_⟩
  rw [show (g z / g b + c - (g z / g b - c)) / 2 = c by ring,
    show (g z / g b + c + (g z / g b - c)) / 2 = g z / g b by ring, ← hz]
  (match_scalars <;> ring1)

lemma good_aux {W : Set E} {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖b - a‖ = 1)
    (fa : Free W a) (fb : Free W b) (fc : Free W (b - a)) {r : E} (hr : r ∈ W) (r1 : ‖r‖ = 1)
    {x y : ℝ} (e : r = ((x - y) / 2) • a + ((x + y) / 2) • b) (c : |y| ≤ x ∨ |x| ≤ y) :
    Good x y := by
  obtain ⟨a1, a2, a3, a4⟩ := fa r hr r1
  obtain ⟨b1, b2, b3, b4⟩ := fb r hr r1
  obtain ⟨c1, c2, c3, c4⟩ := fc r hr r1
  rcases c with c | c
  · obtain ⟨p, q⟩ := abs_le.mp c
    have x0 : 0 ≤ x := (abs_nonneg _).trans c
    obtain ⟨u, v⟩ := cone_lt (s := (x - y) / 2) (t := (x + y) / 2) ha hb hc ⟨a1, a3⟩ ⟨b1, b3⟩ r1
      (by linarith) (by linarith) e
    left
    rw [abs_of_nonneg x0]
    refine ⟨c, ?_⟩
    rcases abs_cases y with w | w <;> linarith
  · obtain ⟨p, q⟩ := abs_le.mp c
    have y0 : 0 ≤ y := (abs_nonneg _).trans c
    right
    rw [abs_of_nonneg y0]
    refine ⟨c, ?_⟩
    rcases le_total 0 x with z | z
    · obtain ⟨u, v⟩ := cone_lt (h := b) (h' := b - a) (s := x) (t := (y - x) / 2) hb hc
        (by rw [show b - a - b = -a by abel, norm_neg, ha]) ⟨b1, b3⟩ ⟨c1, c3⟩ r1 z (by linarith)
        (by rw [e]; (match_scalars <;> ring1))
      rw [abs_of_nonneg z]
      exact ⟨u, by linarith⟩
    · obtain ⟨u, v⟩ := cone_lt (h := b - a) (h' := -a) (s := (x + y) / 2) (t := -x) hc
        (by rw [norm_neg, ha]) (by rw [show -a - (b - a) = -b by abel, norm_neg, hb]) ⟨c1, c3⟩
        ⟨a2, a4⟩ r1 (by linarith) (by linarith) (by rw [e]; (match_scalars <;> ring1))
      rw [abs_of_nonpos z]
      exact ⟨by linarith, by linarith⟩

theorem exists_geo (dim : Module.finrank ℝ E = 2)
    (nb : ¬ ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖x + y‖ = 2 ∧ ‖x - y‖ = 2)
    {V : Type u} [Finite V] (z : V → E) (sep : ∀ i j, i ≠ j → 1 ≤ ‖z j - z i‖) :
    ∃ G : Geo V, ∀ i j, G.M (G.X j - G.X i) (G.Y j - G.Y i) = ‖z j - z i‖ := by
  set W := Set.range fun p : V × V => z p.2 - z p.1 with hW
  have sym : ∀ r ∈ W, -r ∈ W := by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact ⟨(j, i), by simp⟩
  obtain ⟨a, b, ha, hb, hc, fa, fb, fc⟩ := good_hexagon dim nb (Set.finite_range _) sym
  choose X Y hz using fun i => plane_coords dim ha hb hc (z i)
  have eq : ∀ i j, z j - z i = ((X j - X i - (Y j - Y i)) / 2) • a +
      ((X j - X i + (Y j - Y i)) / 2) • b := by
    intro i j
    rw [hz i, hz j]
    (match_scalars <;> ring1)
  have val : ∀ i j, plane a b (X j - X i) (Y j - Y i) = ‖z j - z i‖ := by
    intro i j
    rw [eq i j]
    rfl
  refine ⟨⟨plane a b, plane_hex nb ha hb hc, X, Y, fun i j h => ?_, fun i j h => ?_⟩, val⟩
  · rw [val]
    exact sep i j h
  · rw [val] at h
    have mem : z j - z i ∈ W := ⟨(i, j), rfl⟩
    by_cases c : |Y j - Y i| ≤ X j - X i ∨ |X j - X i| ≤ Y j - Y i
    · exact good_aux ha hb hc fa fb fc mem h (eq i j) c
    · have g := good_aux ha hb hc fa fb fc (sym _ mem) (by rwa [norm_neg])
        (x := -(X j - X i)) (y := -(Y j - Y i)) (by rw [eq i j]; (match_scalars <;> ring1)) (by
          rw [abs_neg, abs_neg]
          push Not at c
          rcases abs_cases (X j - X i) with p | p <;> rcases abs_cases (Y j - Y i) with q | q <;>
            first
            | (left; linarith)
            | (right; linarith)
            | (rcases le_total (X j - X i) (Y j - Y i) with w | w
               · left; linarith
               · right; linarith))
      unfold Good at g ⊢
      rwa [abs_neg, abs_neg] at g

end Coordinates
section Heights

variable {V : Type u}

lemma param {x y : V → ℝ} {i j : V} {t : ℝ} (ne : x i ≠ x j) (h : t ∈ Set.uIcc (x i) (x j)) :
    ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ x i + s * (x j - x i) = t ∧
      y i + s * (y j - y i) = height x y i j t := by
  have d : x j - x i ≠ 0 := sub_ne_zero.mpr ne.symm
  refine ⟨(t - x i) / (x j - x i), ?_, ?_, ?_, ?_⟩
  · rcases lt_or_gt_of_ne ne with e | e
    · rw [Set.uIcc_of_le e.le] at h
      exact div_nonneg (by linarith [h.1]) (by linarith)
    · rw [Set.uIcc_of_ge e.le] at h
      exact div_nonneg_of_nonpos (by linarith [h.2]) (by linarith)
  · rcases lt_or_gt_of_ne ne with e | e
    · rw [Set.uIcc_of_le e.le] at h
      exact (div_le_one (by linarith)).mpr (by linarith [h.2])
    · rw [Set.uIcc_of_ge e.le] at h
      exact (div_le_one_of_neg (by linarith)).mpr (by linarith [h.1])
  · rw [div_mul_cancel₀ _ d]
    ring
  · unfold height
    ring

namespace Geo

variable {G : Geo V} {i j l m : V} {k t : ℝ}

lemma rise (a : G.Touch i j) (h : 1 < G.Y j - G.Y i) : G.NE i j ∨ G.NW i j := by
  rcases a.split with g | g | g | g | g | g
  · linarith [g.bound, le_abs_self (G.Y j - G.Y i)]
  · linarith [g.bound, neg_abs_le (G.Y i - G.Y j)]
  · exact .inl g
  · exact .inr g
  · linarith [g.bounds.2.1]
  · linarith [g.bounds.2.1]

lemma cases_touch (a : G.Touch i j) : G.Step i j ∨ G.Step j i ∨
    (G.Touch i j ∧ 1 < G.Y j - G.Y i) ∨ (G.Touch j i ∧ 1 < G.Y i - G.Y j) := by
  rcases a.split with g | g | g | g | g | g
  · exact .inl (.inl g)
  · exact .inr (.inl (.inl g))
  · exact .inr (.inr (.inl ⟨g.1, g.bounds.2.1⟩))
  · exact .inr (.inr (.inl ⟨g.1, g.bounds.2.1⟩))
  · exact .inr (.inr (.inr ⟨g.1, g.bounds.2.1⟩))
  · exact .inr (.inr (.inr ⟨g.1, g.bounds.2.1⟩))

lemma short_touch (a : G.Touch i j) : G.X j < G.X i + 2 := by
  rcases a.split with g | g | g | g | g | g
  · have := (Step.vec (.inl g)).two
    linarith
  · linarith [(abs_nonneg _).trans_lt g.2]
  · linarith [g.bounds.1]
  · linarith [g.2.1]
  · linarith [g.2.1]
  · linarith [g.bounds.1]

lemma rise_lt (a : G.Touch i j) (h : 1 < G.Y j - G.Y i) : |G.X j - G.X i| < 1 := by
  rcases rise a h with g | g
  · rw [abs_of_pos g.2.1]
    exact g.bounds.1
  · rw [abs_of_neg g.2.1]
    linarith [g.bounds.1]

lemma rise_ne (a : G.Touch i j) (h : 1 < G.Y j - G.Y i) : G.X i ≠ G.X j := by
  intro e
  rcases rise a h with g | g <;> linarith [g.2.1]

lemma upper_ne (a : G.Touch i j) (ha : 1 < G.Y j - G.Y i) (b : G.Touch i l)
    (hb : 1 < G.Y l - G.Y i) (ne : j ≠ l) : (G.NW i j ∧ G.NE i l) ∨ (G.NW i l ∧ G.NE i j) := by
  rcases rise a ha with g | g <;> rcases rise b hb with g' | g'
  · exact (ne (g.uniq g')).elim
  · exact .inr ⟨g', g⟩
  · exact .inl ⟨g, g'⟩
  · exact (ne (g.uniq g')).elim

lemma lower_ne (a : G.Touch j i) (ha : 1 < G.Y i - G.Y j) (b : G.Touch l i)
    (hb : 1 < G.Y i - G.Y l) (ne : j ≠ l) : (G.NW j i ∧ G.NE l i) ∨ (G.NW l i ∧ G.NE j i) := by
  rcases rise a ha with g | g <;> rcases rise b hb with g' | g'
  · exact (ne (g.uniq' g')).elim
  · exact .inr ⟨g', g⟩
  · exact .inl ⟨g, g'⟩
  · exact (ne (g.uniq' g')).elim

lemma upper_step (a : G.Touch i j) (ha : 1 < G.Y j - G.Y i) (b : G.Touch i l)
    (hb : 1 < G.Y l - G.Y i) (lt : G.X j < G.X l) : G.Step j l := by
  rcases upper_ne a ha b hb (fun e => lt.ne (congrArg _ e)) with g | g
  · exact .inr (.inl ⟨i, g⟩)
  · linarith [g.1.2.1, g.2.2.1]

lemma lower_step (a : G.Touch j i) (ha : 1 < G.Y i - G.Y j) (b : G.Touch l i)
    (hb : 1 < G.Y i - G.Y l) (lt : G.X j < G.X l) : G.Step j l := by
  rcases lower_ne a ha b hb (fun e => lt.ne (congrArg _ e)) with g | g
  · linarith [g.1.2.1, g.2.2.1]
  · exact .inr (.inr ⟨i, g.2, g.1⟩)

lemma upper_x (a : G.Touch i j) (ha : 1 < G.Y j - G.Y i) (b : G.Touch i l)
    (hb : 1 < G.Y l - G.Y i) (ne : j ≠ l) : G.X j ≠ G.X l := by
  intro e
  rcases upper_ne a ha b hb ne with g | g <;> linarith [g.1.2.1, g.2.2.1]

lemma lower_x (a : G.Touch j i) (ha : 1 < G.Y i - G.Y j) (b : G.Touch l i)
    (hb : 1 < G.Y i - G.Y l) (ne : j ≠ l) : G.X j ≠ G.X l := by
  intro e
  rcases lower_ne a ha b hb ne with g | g <;> linarith [g.1.2.1, g.2.2.1]

lemma step_x (a : G.Step i j) : G.X i ≠ G.X j := by
  have := a.vec.one
  intro e
  linarith

lemma step_height (a : G.Step i j) (li : l ≠ i) (lj : l ≠ j) (hk : k < 1 / 2) (h1 : G.X i ≤ t)
    (h2 : t ≤ G.X j) (h : |t - G.X l| ≤ k) : height G.X G.Y i j t ≠ G.Y l := by
  intro e
  obtain ⟨s, s0, s1, ex, ey⟩ := param (y := G.Y) (step_x a) (Set.mem_uIcc_of_le h1 h2)
  exact a.site li lj s0 s1 hk (by rwa [ex]) (ey.trans e)

lemma touch_height (a : G.Touch i j) (ne : G.X i ≠ G.X j) (li : l ≠ i) (lj : l ≠ j)
    (hk : k < 1 / 2) (ht : t ∈ Set.uIcc (G.X i) (G.X j)) (h : |t - G.X l| ≤ k) :
    height G.X G.Y i j t ≠ G.Y l := by
  intro e
  obtain ⟨s, s0, s1, ex, ey⟩ := param (y := G.Y) ne ht
  exact touch_site a li lj s0 s1 hk (by rwa [ex]) (ey.trans e)

lemma step_apart (a : G.Step i j) (b : G.Step l m) (il : i ≠ l) (im : i ≠ m) (jl : j ≠ l)
    (jm : j ≠ m) (h1 : G.X i ≤ t) (h2 : t ≤ G.X j) (h3 : G.X l ≤ t) (h4 : t ≤ G.X m) :
    height G.X G.Y i j t ≠ height G.X G.Y l m t := by
  intro e
  obtain ⟨s, s0, s1, ex, ey⟩ := param (y := G.Y) (step_x a) (Set.mem_uIcc_of_le h1 h2)
  obtain ⟨r, r0, r1, fx, fy⟩ := param (y := G.Y) (step_x b) (Set.mem_uIcc_of_le h3 h4)
  exact a.step b il im jl jm
    ⟨s, r, s0, s1, r0, r1, ex.trans fx.symm, ey.trans (e.trans fy.symm)⟩

lemma touch_apart (a : G.Touch i j) (ne : G.X i ≠ G.X j) (b : G.Step l m) (il : i ≠ l)
    (im : i ≠ m) (jl : j ≠ l) (jm : j ≠ m) (ht : t ∈ Set.uIcc (G.X i) (G.X j)) (h3 : G.X l ≤ t)
    (h4 : t ≤ G.X m) : height G.X G.Y i j t ≠ height G.X G.Y l m t := by
  intro e
  obtain ⟨s, s0, s1, ex, ey⟩ := param (y := G.Y) ne ht
  obtain ⟨r, r0, r1, fx, fy⟩ := param (y := G.Y) (step_x b) (Set.mem_uIcc_of_le h3 h4)
  exact b.touch a il.symm jl.symm im.symm jm.symm
    ⟨r, s, r0, r1, s0, s1, fx.trans ex.symm, fy.trans (e.symm.trans ey.symm)⟩

end Geo

end Heights

section Rows

def Geo.frame {V : Type u} (G : Geo V) (k : ℝ) (pos : 0 < k) (half : k < 1 / 2)
    (near : ∀ i j, |G.X j - G.X i| < 1 → |G.X j - G.X i| ≤ 2 * k) :
    AdaptedFromDeGroot.Frame V where
  x := G.X
  y := G.Y
  k := k
  pos := pos
  half := half
  Touch := G.Touch
  Step := G.Step
  touch_symm _ _ e := e.symm
  no_loop _ e := e.ne rfl
  gap a := by linarith [a.vec.one]
  flat a := a.vec.flat.le
  right a b := a.right b
  left a b := a.left b
  short a := Geo.short_touch a
  narrow a h := near _ _ (Geo.rise_lt a h)
  lean a h := Geo.rise_ne a h
  cases a := Geo.cases_touch a
  upper a ha b hb lt := Geo.upper_step a ha b hb lt
  lower a ha b hb lt := Geo.lower_step a ha b hb lt
  upper_x a ha b hb ne := Geo.upper_x a ha b hb ne
  lower_x a ha b hb ne := Geo.lower_x a ha b hb ne
  site_site ne a b := Geo.site_site ne half a b
  step_site a li lj h1 h2 h := Geo.step_height a li lj half h1 h2 h
  step_step a b il im jl jm h1 h2 h3 h4 := Geo.step_apart a b il im jl jm h1 h2 h3 h4
  touch_site a ne li lj ht h := Geo.touch_height a ne li lj half ht h
  touch_step a ne b il im jl jm ht h3 h4 := Geo.touch_apart a ne b il im jl jm ht h3 h4
  wedge t li d2 e2 x0 xk y1 s0 sx lx ly lt :=
    Geo.wedge t li d2 e2 x0 xk half y1 s0 sx lx ly lt

theorem rows {V : Type u} [Fintype V] (G : Geo V) : ∃ s : Finset V,
    (5 - Real.sqrt 5) / 10 * (Fintype.card V : ℝ) ≤ (s.card : ℝ) ∧
      ∀ i ∈ s, ∀ j ∈ s, ¬ G.Touch i j := by
  obtain ⟨k, pos, half, near⟩ := Geo.exists_width G
  obtain ⟨s, large, free⟩ := (G.frame k pos half near).independent
  exact ⟨s, large, free⟩

end Rows

theorem independent_set {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (dim : Module.finrank ℝ E = 2)
    (nb : ¬ ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖x + y‖ = 2 ∧ ‖x - y‖ = 2)
    (P : Finset E) (sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ ‖x - y‖) :
    ∃ S ⊆ P, (5 - Real.sqrt 5) / 10 * (P.card : ℝ) ≤ (S.card : ℝ) ∧
      ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≠ 1 := by
  obtain ⟨G, hG⟩ := exists_geo dim nb (fun i : {x // x ∈ P} => (i : E))
    (fun i j h => sep j j.2 i i.2 fun e => h (Subtype.ext e.symm))
  obtain ⟨s, hs, free⟩ := rows G
  rw [Fintype.card_coe] at hs
  refine ⟨s.map (Function.Embedding.subtype _), ?_, by rwa [Finset.card_map], ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact i.2
  · intro x hx y hy e
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact free j hj i hi ((hG j i).trans e)

end

end Erdos1066.NormedPlanes
