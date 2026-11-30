/-
  Formalization of the Sharp Two-Block Factorization Splitting Theorem,
  Improved Large-Gap Fairness Bounds, Non-Negative Irreducibility, and
  Converse Lifting Criterion for 0-1 Polynomials.

  Addresses the open questions in Section 4 of:
    Emina Hasanbegović, "Structural Results on the Unfair 0-1 Polynomial Conjecture",
    arXiv:2611.14596v1 (November 2026).

  Author: Rajath Gadagkar (rajathgadagkar@gmail.com)
  Pure Lean 4 core (zero Mathlib, zero sorry, zero native_decide).
-/

namespace HasanbegovicPolynomials

/-! ## 1. Ordered Commutative Semiring Abstraction -/

/-- A linearly ordered commutative semiring with `0 < 1`, additive cancellation
    for `≤`, and no zero divisors among nonnegative elements.
    Instantiated by `ℝ`, `ℚ`, `ℤ`, and `ℕ`. -/
class OrdSemiring (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  le : R → R → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  zero_mul : ∀ a, mul zero a = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ {a b}, le a b → ∀ c, le (add c a) (add c b)
  mul_le_mul_of_nonneg_left : ∀ {a b c}, le a b → le zero c → le (mul c a) (mul c b)
  zero_ne_one : zero ≠ one
  zero_le_one : le zero one
  add_left_cancel_le : ∀ {a b c}, le (add a b) (add a c) → le b c
  mul_pos_ne_zero : ∀ {a b}, a ≠ zero → b ≠ zero → le zero a → le zero b → mul a b ≠ zero

/-- Consistency witness: `Nat` is an `OrdSemiring`. -/
instance : OrdSemiring Nat where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  le := (· ≤ ·)
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc
  zero_add := Nat.zero_add
  mul_comm := Nat.mul_comm
  mul_assoc := Nat.mul_assoc
  one_mul := Nat.one_mul
  zero_mul := Nat.zero_mul
  left_distrib := Nat.left_distrib
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  le_antisymm := Nat.le_antisymm
  le_total := Nat.le_total
  add_le_add_left := fun h c => Nat.add_le_add_left h c
  mul_le_mul_of_nonneg_left := fun h _ => Nat.mul_le_mul_left _ h
  zero_ne_one := by decide
  zero_le_one := by decide
  add_left_cancel_le := fun h => Nat.le_of_add_le_add_left h
  mul_pos_ne_zero := fun ha hb _ _ => Nat.mul_ne_zero ha hb

section Theory
variable {R : Type} [OrdSemiring R]

local infixl:65 " +ₛ " => OrdSemiring.add
local infixl:70 " *ₛ " => OrdSemiring.mul
local infix:50 " ≤ₛ " => OrdSemiring.le
local notation "𝟎" => (OrdSemiring.zero : R)
local notation "𝟏" => (OrdSemiring.one : R)

theorem ite_true_of {P : Prop} [Decidable P] {α : Type} {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · contradiction

theorem ite_false_of {P : Prop} [Decidable P] {α : Type} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · contradiction
  · rfl

theorem add_zero (a : R) : a +ₛ 𝟎 = a := by
  rw [OrdSemiring.add_comm, OrdSemiring.zero_add]

theorem mul_one (a : R) : a *ₛ 𝟏 = a := by
  rw [OrdSemiring.mul_comm, OrdSemiring.one_mul]

theorem mul_zero (a : R) : a *ₛ 𝟎 = 𝟎 := by
  rw [OrdSemiring.mul_comm, OrdSemiring.zero_mul]

theorem add_le_add_right {a b : R} (h : a ≤ₛ b) (c : R) : a +ₛ c ≤ₛ b +ₛ c := by
  rw [OrdSemiring.add_comm a c, OrdSemiring.add_comm b c]
  exact OrdSemiring.add_le_add_left h c

theorem add_le_add {a b c d : R} (hab : a ≤ₛ b) (hcd : c ≤ₛ d) : a +ₛ c ≤ₛ b +ₛ d :=
  OrdSemiring.le_trans (add_le_add_right hab c) (OrdSemiring.add_le_add_left hcd b)

theorem nonneg_add {a b : R} (ha : 𝟎 ≤ₛ a) (hb : 𝟎 ≤ₛ b) : 𝟎 ≤ₛ a +ₛ b := by
  have h := add_le_add ha hb
  rw [OrdSemiring.zero_add] at h
  exact h

theorem nonneg_mul {a b : R} (ha : 𝟎 ≤ₛ a) (hb : 𝟎 ≤ₛ b) : 𝟎 ≤ₛ a *ₛ b := by
  have h := OrdSemiring.mul_le_mul_of_nonneg_left hb ha
  rw [mul_zero] at h
  exact h

theorem le_add_of_nonneg_right {a b : R} (hb : 𝟎 ≤ₛ b) : a ≤ₛ a +ₛ b := by
  have h := OrdSemiring.add_le_add_left hb a
  rw [add_zero] at h
  exact h

theorem le_add_of_nonneg_left {a b : R} (ha : 𝟎 ≤ₛ a) : b ≤ₛ a +ₛ b := by
  rw [OrdSemiring.add_comm]
  exact le_add_of_nonneg_right ha

theorem eq_zero_of_add_le_left {a b : R} (hb : 𝟎 ≤ₛ b) (h : a +ₛ b ≤ₛ a) : b = 𝟎 := by
  have h1 : a +ₛ b ≤ₛ a +ₛ 𝟎 := by rw [add_zero]; exact h
  exact OrdSemiring.le_antisymm (OrdSemiring.add_left_cancel_le h1) hb

theorem mul_eq_one_left {a b : R} (ha0 : 𝟎 ≤ₛ a) (hb0 : 𝟎 ≤ₛ b)
    (ha1 : a ≤ₛ 𝟏) (hb1 : b ≤ₛ 𝟏) (hab : a *ₛ b = 𝟏) : a = 𝟏 := by
  have h1 : a *ₛ b ≤ₛ a *ₛ 𝟏 := OrdSemiring.mul_le_mul_of_nonneg_left hb1 ha0
  rw [hab, mul_one] at h1
  exact OrdSemiring.le_antisymm ha1 h1

theorem mul_eq_one_right {a b : R} (ha0 : 𝟎 ≤ₛ a) (hb0 : 𝟎 ≤ₛ b)
    (ha1 : a ≤ₛ 𝟏) (hb1 : b ≤ₛ 𝟏) (hab : a *ₛ b = 𝟏) : b = 𝟏 := by
  rw [OrdSemiring.mul_comm] at hab
  exact mul_eq_one_left hb0 ha0 hb1 ha1 hab

/-! ## 2. Finite Sums and Polynomial Convolution -/

/-- `sumFin f n = f 0 +ₛ f 1 +ₛ ... +ₛ f (n - 1)`. -/
def sumFin (f : Nat → R) : Nat → R
  | 0 => 𝟎
  | n + 1 => sumFin f n +ₛ f n

theorem sumFin_nonneg {f : Nat → R} {n : Nat} (h : ∀ i, i < n → 𝟎 ≤ₛ f i) :
    𝟎 ≤ₛ sumFin f n := by
  induction n with
  | zero => exact OrdSemiring.le_refl 𝟎
  | succ k ih =>
    simp only [sumFin]
    exact nonneg_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumFin_zero {f : Nat → R} {n : Nat} (h : ∀ i, i < n → f i = 𝟎) :
    sumFin f n = 𝟎 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k), OrdSemiring.zero_add]

theorem sumFin_congr {f g : Nat → R} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    sumFin f n = sumFin g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumFin_add (f g : Nat → R) (n : Nat) :
    sumFin (fun i => f i +ₛ g i) n = sumFin f n +ₛ sumFin g n := by
  induction n with
  | zero =>
    simp only [sumFin]
    rw [OrdSemiring.zero_add]
  | succ k ih =>
    simp only [sumFin]
    rw [ih, OrdSemiring.add_assoc, ← OrdSemiring.add_assoc (sumFin g k) (f k) (g k),
        OrdSemiring.add_comm (sumFin g k) (f k), OrdSemiring.add_assoc (f k) (sumFin g k) (g k),
        ← OrdSemiring.add_assoc]

theorem sumFin_succ_left (f : Nat → R) (n : Nat) :
    sumFin f (n + 1) = f 0 +ₛ sumFin (fun i => f (i + 1)) n := by
  induction n with
  | zero =>
    simp only [sumFin]
    rw [OrdSemiring.zero_add, add_zero]
  | succ k ih =>
    change sumFin f (k + 1) +ₛ f (k + 1) = f 0 +ₛ (sumFin (fun i => f (i + 1)) k +ₛ f (k + 1))
    rw [ih, OrdSemiring.add_assoc]

theorem sumFin_rev (f : Nat → R) (n : Nat) :
    sumFin (fun i => f (n - 1 - i)) n = sumFin f n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumFin_succ_left]
    have h0 : k + 1 - 1 - 0 = k := by omega
    rw [h0]
    have hcongr :
        sumFin (fun i => f (k + 1 - 1 - (i + 1))) k =
        sumFin (fun i => f (k - 1 - i)) k :=
      sumFin_congr (fun i _ => by congr 1; omega)
    rw [hcongr, ih, OrdSemiring.add_comm]
    rfl

theorem sumFin_truncate {f : Nat → R} {m n : Nat}
    (hmn : m ≤ n) (hz : ∀ i, m ≤ i → i < n → f i = 𝟎) :
    sumFin f n = sumFin f m := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; rfl
    · have hle : m ≤ k := by omega
      simp only [sumFin]
      rw [ih hle (fun i h1 h2 => hz i h1 (Nat.lt_succ_of_lt h2)),
          hz k hle (Nat.lt_succ_self k), add_zero]

theorem sumFin_le_term {f : Nat → R} {n j : Nat}
    (hnn : ∀ i, i < n → 𝟎 ≤ₛ f i) (hj : j < n) : f j ≤ₛ sumFin f n := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumFin]
    by_cases hjk : j = k
    · subst hjk
      exact le_add_of_nonneg_left (sumFin_nonneg (fun i hi => hnn i (Nat.lt_succ_of_lt hi)))
    · have hj' : j < k := by omega
      exact OrdSemiring.le_trans
        (ih (fun i hi => hnn i (Nat.lt_succ_of_lt hi)) hj')
        (le_add_of_nonneg_right (hnn k (Nat.lt_succ_self k)))

theorem sumFin_le_two_terms {f : Nat → R} {n j l : Nat}
    (hnn : ∀ i, i < n → 𝟎 ≤ₛ f i) (hj : j < n) (hl : l < n) (hne : j ≠ l) :
    f j +ₛ f l ≤ₛ sumFin f n := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumFin]
    by_cases hjk : j = k
    · subst hjk
      have hl' : l < j := by omega
      have h1 : f l ≤ₛ sumFin f j :=
        sumFin_le_term (fun i hi => hnn i (Nat.lt_succ_of_lt hi)) hl'
      rw [OrdSemiring.add_comm (f j) (f l)]
      exact add_le_add_right h1 (f j)
    · by_cases hlk : l = k
      · subst hlk
        have hj' : j < l := by omega
        have h1 : f j ≤ₛ sumFin f l :=
          sumFin_le_term (fun i hi => hnn i (Nat.lt_succ_of_lt hi)) hj'
        exact add_le_add_right h1 (f l)
      · have hj' : j < k := by omega
        have hl' : l < k := by omega
        exact OrdSemiring.le_trans
          (ih (fun i hi => hnn i (Nat.lt_succ_of_lt hi)) hj' hl')
          (le_add_of_nonneg_right (hnn k (Nat.lt_succ_self k)))

theorem sumFin_eq_single {f : Nat → R} {n j : Nat}
    (hj : j < n) (hzero : ∀ i, i < n → i ≠ j → f i = 𝟎) :
    sumFin f n = f j := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumFin]
    by_cases hjk : j = k
    · subst hjk
      have hz : sumFin f j = 𝟎 :=
        sumFin_zero (fun i hi => hzero i (Nat.lt_succ_of_lt hi) (by omega))
      rw [hz, OrdSemiring.zero_add]
    · have hj' : j < k := by omega
      have hk : f k = 𝟎 := hzero k (Nat.lt_succ_self k) (fun h => hjk h.symm)
      rw [ih hj' (fun i hi hne => hzero i (Nat.lt_succ_of_lt hi) hne), hk, add_zero]

theorem sumFin_zero_or_one_le {f : Nat → R} {n : Nat}
    (h01 : ∀ i, i < n → f i = 𝟎 ∨ f i = 𝟏) :
    sumFin f n = 𝟎 ∨ 𝟏 ≤ₛ sumFin f n := by
  induction n with
  | zero => left; rfl
  | succ k ih =>
    simp only [sumFin]
    rcases ih (fun i hi => h01 i (Nat.lt_succ_of_lt hi)) with hsum | hsum
    · rcases h01 k (Nat.lt_succ_self k) with hk | hk
      · left; rw [hsum, hk, OrdSemiring.zero_add]
      · right; rw [hsum, hk, OrdSemiring.zero_add]; exact OrdSemiring.le_refl 𝟏
    · right
      have hnn_k : 𝟎 ≤ₛ f k := by
        rcases h01 k (Nat.lt_succ_self k) with hk | hk
        · rw [hk]; exact OrdSemiring.le_refl 𝟎
        · rw [hk]; exact OrdSemiring.zero_le_one
      exact OrdSemiring.le_trans hsum (le_add_of_nonneg_right hnn_k)

/-- Polynomial product (Cauchy convolution) of coefficient sequences `g` and `h`. -/
def conv (g h : Nat → R) (k : Nat) : R :=
  sumFin (fun i => g i *ₛ h (k - i)) (k + 1)

theorem conv_comm (g h : Nat → R) (k : Nat) : conv g h k = conv h g k := by
  unfold conv
  rw [← sumFin_rev (fun i => h i *ₛ g (k - i)) (k + 1)]
  apply sumFin_congr
  intro i hi
  have h1 : k + 1 - 1 - i = k - i := by omega
  have h2 : k - (k - i) = i := by omega
  rw [h1, h2, OrdSemiring.mul_comm]

theorem conv_add_right (g h1 h2 : Nat → R) (k : Nat) :
    conv g (fun j => h1 j +ₛ h2 j) k = conv g h1 k +ₛ conv g h2 k := by
  unfold conv
  rw [← sumFin_add]
  apply sumFin_congr
  intro i _
  exact OrdSemiring.left_distrib (g i) (h1 (k - i)) (h2 (k - i))

theorem conv_congr_right {g h1 h2 : Nat → R} (h : ∀ j, h1 j = h2 j) (k : Nat) :
    conv g h1 k = conv g h2 k := by
  unfold conv
  apply sumFin_congr
  intro i _
  rw [h (k - i)]

/-- Shifted polynomial `x^s * p(x)`. -/
def shiftPoly (p : Nat → R) (s : Nat) (k : Nat) : R :=
  if k < s then 𝟎 else p (k - s)

theorem conv_shift_lt (g p : Nat → R) {s k : Nat} (hk : k < s) :
    conv g (shiftPoly p s) k = 𝟎 := by
  unfold conv
  apply sumFin_zero
  intro i _
  have hlt : k - i < s := by omega
  simp only [shiftPoly, ite_true_of hlt]
  exact mul_zero (g i)

theorem conv_shift_ge (g p : Nat → R) {s k : Nat} (hk : s ≤ k) :
    conv g (shiftPoly p s) k = conv g p (k - s) := by
  unfold conv
  have hle : k - s + 1 ≤ k + 1 := by omega
  rw [sumFin_truncate hle]
  · apply sumFin_congr
    intro i hi
    have hge : ¬ (k - i < s) := by omega
    simp only [shiftPoly, ite_false_of hge]
    have hsub : k - i - s = k - s - i := by omega
    rw [hsub]
  · intro i h1 _
    have hlt : k - i < s := by omega
    simp only [shiftPoly, ite_true_of hlt]
    exact mul_zero (g i)

/-! ## 3. Core Definitions for 0-1 Polynomials and Fairness -/

def IsNonneg (p : Nat → R) : Prop := ∀ i, 𝟎 ≤ₛ p i

def IsZeroOne (p : Nat → R) : Prop := ∀ i, p i = 𝟎 ∨ p i = 𝟏

def HasDeg (p : Nat → R) (d : Nat) : Prop :=
  p d ≠ 𝟎 ∧ ∀ i, d < i → p i = 𝟎

/-- A normalized nonnegative factorization `f = g * h` with `g(0) = h(0) = 1`. -/
def IsNormFact (f g h : Nat → R) (r t : Nat) : Prop :=
  IsNonneg g ∧ IsNonneg h ∧ g 0 = 𝟏 ∧ h 0 = 𝟏 ∧
  HasDeg g r ∧ HasDeg h t ∧ ∀ k, conv g h k = f k

/-- A polynomial `f` is fair if every normalized nonnegative factorization
    `f = g * h` has both `g` and `h` as 0-1 polynomials. -/
def IsFair (f : Nat → R) : Prop :=
  ∀ g h r t, IsNormFact f g h r t → IsZeroOne g ∧ IsZeroOne h

/-- Two-block polynomial `f(x) = v(x) + x^s * w(x)`. -/
def twoBlock (v w : Nat → R) (s : Nat) (k : Nat) : R :=
  if k < s then v k else w (k - s)

/-- Our sharp threshold `N*(d_v, d_w) = max(2 d_v, 2 d_w, d_v + d_w + min(d_v, d_w))`. -/
def nStar (dv dw : Nat) : Nat :=
  max (max (2 * dv) (2 * dw)) (dv + dw + min dv dw)

theorem isZeroOne_le_one {p : Nat → R} (hp : IsZeroOne p) (i : Nat) : p i ≤ₛ 𝟏 := by
  rcases hp i with h | h
  · rw [h]; exact OrdSemiring.zero_le_one
  · rw [h]; exact OrdSemiring.le_refl 𝟏

theorem isZeroOne_nonneg {p : Nat → R} (hp : IsZeroOne p) : IsNonneg p := by
  intro i
  rcases hp i with h | h
  · rw [h]; exact OrdSemiring.le_refl 𝟎
  · rw [h]; exact OrdSemiring.zero_le_one

/-! ## 4. Basic Structural Lemmas (Lemmas 1, 2, Degree Additivity, and Propagation) -/

theorem normFact_symm {f g h : Nat → R} {r t : Nat} (hf : IsNormFact f g h r t) :
    IsNormFact f h g t r := by
  rcases hf with ⟨hg, hh, hg0, hh0, hdg, hdh, hconv⟩
  refine ⟨hh, hg, hh0, hg0, hdh, hdg, fun k => ?_⟩
  rw [conv_comm, hconv k]

theorem normFact_le_f_left {f g h : Nat → R} {r t : Nat}
    (hf : IsNormFact f g h r t) (i : Nat) : g i ≤ₛ f i := by
  rcases hf with ⟨hg, hh, _, hh0, _, _, hconv⟩
  rw [← hconv i]
  unfold conv
  have h1 := sumFin_le_term
    (f := fun j => g j *ₛ h (i - j)) (n := i + 1) (j := i)
    (fun j _ => nonneg_mul (hg j) (hh (i - j))) (Nat.lt_succ_self i)
  have hsub : i - i = 0 := by omega
  rw [hsub, hh0, mul_one] at h1
  exact h1

theorem normFact_le_f_right {f g h : Nat → R} {r t : Nat}
    (hf : IsNormFact f g h r t) (j : Nat) : h j ≤ₛ f j :=
  normFact_le_f_left (normFact_symm hf) j

/-- Lemma 1 (Support inclusion): if `f(i) = 0`, then `g(i) = 0` and `h(i) = 0`. -/
theorem lemma1_left {f g h : Nat → R} {r t : Nat}
    (hf : IsNormFact f g h r t) {i : Nat} (hfi : f i = 𝟎) : g i = 𝟎 := by
  have hle := normFact_le_f_left hf i
  rw [hfi] at hle
  exact OrdSemiring.le_antisymm hle (hf.1 i)

theorem lemma1_right {f g h : Nat → R} {r t : Nat}
    (hf : IsNormFact f g h r t) {j : Nat} (hfj : f j = 𝟎) : h j = 𝟎 :=
  lemma1_left (normFact_symm hf) hfj

/-- Degree additivity: if `f` has exact degree `n`, then `r + t = n`. -/
theorem deg_add_eq {f g h : Nat → R} {n r t : Nat}
    (hf : IsNormFact f g h r t) (hd : HasDeg f n) : r + t = n := by
  rcases hf with ⟨hg, hh, _, _, ⟨hgr, hg_hi⟩, ⟨hht, hh_hi⟩, hconv⟩
  have hprod : conv g h (r + t) = g r *ₛ h t := by
    unfold conv
    have hsingle := sumFin_eq_single (f := fun i => g i *ₛ h (r + t - i))
      (n := r + t + 1) (j := r) (by omega) (fun i _ hne => by
        by_cases hir : r < i
        · rw [hg_hi i hir, OrdSemiring.zero_mul]
        · have hti : t < r + t - i := by omega
          rw [hh_hi (r + t - i) hti, mul_zero])
    have hsub : r + t - r = t := by omega
    rw [hsub] at hsingle
    exact hsingle
  have hne : f (r + t) ≠ 𝟎 := by
    rw [← hconv (r + t), hprod]
    exact OrdSemiring.mul_pos_ne_zero hgr hht (hg r) (hh t)
  have hle1 : r + t ≤ n := by
    by_cases hgt : n < r + t
    · exact False.elim (hne (hd.2 (r + t) hgt))
    · omega
  have hle2 : n ≤ r + t := by
    by_cases hgt : r + t < n
    · have hzero : conv g h n = 𝟎 := by
        unfold conv
        apply sumFin_zero
        intro i _
        by_cases hir : r < i
        · rw [hg_hi i hir, OrdSemiring.zero_mul]
        · have hti : t < n - i := by omega
          rw [hh_hi (n - i) hti, mul_zero]
      rw [hconv n] at hzero
      exact False.elim (hd.1 hzero)
    · omega
  omega

/-- Leading coefficients of `g` and `h` equal `1` when `f` is a 0-1 polynomial of degree `n`. -/
theorem leading_coeffs_one {f g h : Nat → R} {n r t : Nat}
    (hf01 : IsZeroOne f) (hd : HasDeg f n) (hf : IsNormFact f g h r t) :
    g r = 𝟏 ∧ h t = 𝟏 := by
  have hrt : r + t = n := deg_add_eq hf hd
  have hgr1 : g r ≤ₛ 𝟏 := OrdSemiring.le_trans (normFact_le_f_left hf r) (isZeroOne_le_one hf01 r)
  have hht1 : h t ≤ₛ 𝟏 := OrdSemiring.le_trans (normFact_le_f_right hf t) (isZeroOne_le_one hf01 t)
  rcases hf with ⟨hg, hh, _, _, ⟨_, hg_hi⟩, ⟨_, hh_hi⟩, hconv⟩
  have hfn : f n = 𝟏 := by
    rcases hf01 n with h0 | h1
    · exact False.elim (hd.1 h0)
    · exact h1
  have hprod : g r *ₛ h t = 𝟏 := by
    have hsingle : conv g h n = g r *ₛ h t := by
      unfold conv
      have hs := sumFin_eq_single (f := fun i => g i *ₛ h (n - i))
        (n := n + 1) (j := r) (by omega) (fun i _ hne => by
          by_cases hir : r < i
          · rw [hg_hi i hir, OrdSemiring.zero_mul]
          · have hti : t < n - i := by omega
            rw [hh_hi (n - i) hti, mul_zero])
      have hsub : n - r = t := by omega
      rw [hsub] at hs
      exact hs
    rw [← hsingle, hconv n, hfn]
  exact ⟨mul_eq_one_left (hg r) (hh t) hgr1 hht1 hprod,
         mul_eq_one_right (hg r) (hh t) hgr1 hht1 hprod⟩

/-- Lemma 2 (Mutual exclusion of 1-coefficients): for `i > 0`, if `g(i) = 1` then `h(i) = 0`. -/
theorem lemma2 {f g h : Nat → R} {r t : Nat}
    (hf01 : IsZeroOne f) (hf : IsNormFact f g h r t)
    {i : Nat} (hi : 0 < i) (hgi : g i = 𝟏) : h i = 𝟎 := by
  rcases hf with ⟨hg, hh, hg0, hh0, _, _, hconv⟩
  have htwo := sumFin_le_two_terms
    (f := fun k => g k *ₛ h (i - k)) (n := i + 1) (j := i) (l := 0)
    (fun k _ => nonneg_mul (hg k) (hh (i - k))) (Nat.lt_succ_self i) (by omega) (by omega)
  have hsub1 : i - i = 0 := by omega
  have hsub2 : i - 0 = i := by omega
  rw [hsub1, hsub2, hgi, hh0, hg0, OrdSemiring.one_mul, OrdSemiring.one_mul] at htwo
  have hfi : sumFin (fun k => g k *ₛ h (i - k)) (i + 1) ≤ₛ 𝟏 := by
    change conv g h i ≤ₛ 𝟏
    rw [hconv i]
    exact isZeroOne_le_one hf01 i
  exact eq_zero_of_add_le_left (hh i) (OrdSemiring.le_trans htwo hfi)

/-- If `f = g * h` is 0-1 and `g` is a 0-1 polynomial, then `h` is also a 0-1 polynomial. -/
theorem zero_one_other_factor {f g h : Nat → R} {r t : Nat}
    (hf01 : IsZeroOne f) (hf : IsNormFact f g h r t) (hg01 : IsZeroOne g) :
    IsZeroOne h := by
  intro j
  -- Strong induction on `j`
  have hstrong : ∀ m, ∀ k, k < m → h k = 𝟎 ∨ h k = 𝟏 := by
    intro m
    induction m with
    | zero => intro k hk; omega
    | succ m ih =>
      intro k hk
      by_cases hkm : k < m
      · exact ih k hkm
      · have hkeq : k = m := by omega
        subst k
        rcases hf with ⟨_, hh, hg0, _, _, _, hconv⟩
        have hconv_m : conv g h m = f m := hconv m
        unfold conv at hconv_m
        rw [sumFin_succ_left] at hconv_m
        have hsub0 : m - 0 = m := by omega
        rw [hsub0, hg0, OrdSemiring.one_mul] at hconv_m
        have htail01 : ∀ i, i < m → g (i + 1) *ₛ h (m - (i + 1)) = 𝟎 ∨
                                    g (i + 1) *ₛ h (m - (i + 1)) = 𝟏 := by
          intro i hi
          have hlt : m - (i + 1) < m := by omega
          rcases hg01 (i + 1) with hg0' | hg1'
          · left; rw [hg0', OrdSemiring.zero_mul]
          · rcases ih (m - (i + 1)) hlt with hh0' | hh1'
            · left; rw [hh0', mul_zero]
            · right; rw [hg1', hh1', OrdSemiring.one_mul]
        rcases sumFin_zero_or_one_le htail01 with htail0 | htail1
        · rw [htail0, add_zero] at hconv_m
          rw [hconv_m]
          exact hf01 m
        · left
          have h1 : 𝟏 +ₛ h m ≤ₛ 𝟏 := by
            have hle1 : 𝟏 +ₛ h m ≤ₛ sumFin (fun i => g (i + 1) *ₛ h (m - (i + 1))) m +ₛ h m :=
              add_le_add_right htail1 (h m)
            rw [OrdSemiring.add_comm (sumFin _ m) (h m), hconv_m] at hle1
            exact OrdSemiring.le_trans hle1 (isZeroOne_le_one hf01 m)
          exact eq_zero_of_add_le_left (hh m) h1
  exact hstrong (j + 1) j (Nat.lt_succ_self j)

/-! ## 5. Main Theorem 1: Sharp Two-Block Factorization Splitting -/

theorem twoBlock_isZeroOne {v w : Nat → R} (hv01 : IsZeroOne v) (hw01 : IsZeroOne w) (s : Nat) :
    IsZeroOne (twoBlock v w s) := by
  intro k
  unfold twoBlock
  by_cases h : k < s
  · rw [ite_true_of h]; exact hv01 k
  · rw [ite_false_of h]; exact hw01 (k - s)

theorem twoBlock_hasDeg {v w : Nat → R} {dv dw n : Nat}
    (hdw : HasDeg w dw) (hs : dv < n - dw) (hn : dw ≤ n) :
    HasDeg (twoBlock v w (n - dw)) n := by
  constructor
  · unfold twoBlock
    have hge : ¬ (n < n - dw) := by omega
    rw [ite_false_of hge]
    have hsub : n - (n - dw) = dw := by omega
    rw [hsub]
    exact hdw.1
  · intro i hi
    unfold twoBlock
    have hge : ¬ (i < n - dw) := by omega
    rw [ite_false_of hge]
    exact hdw.2 (i - (n - dw)) (by omega)

/-- Auxiliary: if `r < s`, then `(g, h)` splits cleanly across the gap `s = n - dw`. -/
theorem splitting_oriented {v w g h : Nat → R} {dv dw n r t : Nat}
    (hv01 : IsZeroOne v) (hw01 : IsZeroOne w)
    (hdv : HasDeg v dv) (hdw : HasDeg w dw)
    (hpos : 1 ≤ dv + dw)
    (hn : nStar dv dw ≤ n)
    (hf : IsNormFact (twoBlock v w (n - dw)) g h r t)
    (hr_lt : r < n - dw) :
    let s := n - dw
    let h0 : Nat → R := fun j => if j ≤ dv then h j else 𝟎
    let h1 : Nat → R := fun j => h (s + j)
    r ≤ min dv dw ∧ IsNonneg h0 ∧ IsNonneg h1 ∧ h0 0 = 𝟏 ∧
    (∀ k, conv g h0 k = v k) ∧ (∀ k, conv g h1 k = w k) := by
  have hn_2dv : 2 * dv ≤ n := by unfold nStar at hn; omega
  have hn_2dw : 2 * dw ≤ n := by unfold nStar at hn; omega
  have hn_min : dv + dw + min dv dw ≤ n := by unfold nStar at hn; omega
  have hs_gt : dv < n - dw := by omega
  have hdw_le : dw ≤ n := by omega
  let s := n - dw
  have hf01 : IsZeroOne (twoBlock v w s) := twoBlock_isZeroOne hv01 hw01 s
  have hfd : HasDeg (twoBlock v w s) n := twoBlock_hasDeg hdw hs_gt hdw_le
  have hrt : r + t = n := deg_add_eq hf hfd
  have hlead : g r = 𝟏 ∧ h t = 𝟏 := leading_coeffs_one hf01 hfd hf
  -- Step 1: r ≤ dv (since f vanishes on (dv, s))
  have hr_le_dv : r ≤ dv := by
    by_cases hgt : dv < r
    · have hfr : twoBlock v w s r = 𝟎 := by
        unfold twoBlock
        rw [ite_true_of hr_lt]
        exact hdv.2 r hgt
      have hgr0 : g r = 𝟎 := lemma1_left hf hfr
      rw [hlead.1] at hgr0
      exact False.elim (OrdSemiring.zero_ne_one hgr0.symm)
    · omega
  -- Step 2: s ≤ t (if t < s then t ≤ dv, forcing r = t = dv > 0, contradicting Lemma 2)
  have hs_le_t : s ≤ t := by
    by_cases ht_lt : t < s
    · have ht_le_dv : t ≤ dv := by
        by_cases hgt : dv < t
        · have hft : twoBlock v w s t = 𝟎 := by
            unfold twoBlock
            rw [ite_true_of ht_lt]
            exact hdv.2 t hgt
          have hht0 : h t = 𝟎 := lemma1_right hf hft
          rw [hlead.2] at hht0
          exact False.elim (OrdSemiring.zero_ne_one hht0.symm)
        · omega
      have hreq : r = dv := by omega
      have hteq : t = dv := by omega
      have hdv_pos : 0 < dv := by omega
      have hgdv : g dv = 𝟏 := by rw [← hreq]; exact hlead.1
      have hhdv : h dv = 𝟏 := by rw [← hteq]; exact hlead.2
      have hhdv0 : h dv = 𝟎 := lemma2 hf01 hf hdv_pos hgdv
      rw [hhdv] at hhdv0
      exact False.elim (OrdSemiring.zero_ne_one hhdv0.symm)
    · omega
  -- Step 3: r ≤ dw and hence r ≤ min dv dw
  have hr_le_dw : r ≤ dw := by omega
  have hr_le_min : r ≤ min dv dw := by omega
  -- Step 4: Decompose h = h0 + x^s * h1
  let h0 : Nat → R := fun j => if j ≤ dv then h j else 𝟎
  let h1 : Nat → R := fun j => h (s + j)
  have hh0_nn : IsNonneg h0 := fun j => by
    dsimp only [h0]
    by_cases hle : j ≤ dv
    · rw [ite_true_of hle]; exact hf.2.1 j
    · rw [ite_false_of hle]; exact OrdSemiring.le_refl 𝟎
  have hh1_nn : IsNonneg h1 := fun j => hf.2.1 (s + j)
  have hh0_zero : h0 0 = 𝟏 := by
    dsimp only [h0]
    rw [ite_true_of (Nat.zero_le dv)]
    exact hf.2.2.2.1
  have hh_decomp : ∀ j, h j = h0 j +ₛ shiftPoly h1 s j := by
    intro j
    dsimp only [h0, h1, shiftPoly]
    by_cases hle : j ≤ dv
    · have hlt : j < s := by omega
      rw [ite_true_of hle, ite_true_of hlt, add_zero]
    · by_cases hlt : j < s
      · rw [ite_false_of hle, ite_true_of hlt, OrdSemiring.zero_add]
        have hfj : twoBlock v w s j = 𝟎 := by
          unfold twoBlock
          rw [ite_true_of hlt]
          exact hdv.2 j (by omega)
        exact lemma1_right hf hfj
      · rw [ite_false_of hle, ite_false_of hlt, OrdSemiring.zero_add]
        congr 1; omega
  -- Step 5: Show zero overlap, i.e. conv g h0 k = 0 for all k ≥ s
  have hzero_overlap : ∀ k, s ≤ k → conv g h0 k = 𝟎 := by
    intro k hk
    unfold conv
    apply sumFin_zero
    intro i _
    by_cases hir : r < i
    · rw [hf.2.2.2.2.1.2 i hir, OrdSemiring.zero_mul]
    · by_cases hki : dv < k - i
      · dsimp only [h0]
        rw [ite_false_of (by omega), mul_zero]
      · -- Boundary case: i ≤ r, k - i ≤ dv, s ≤ k, and s ≥ dv + min dv dw ≥ dv + r
        -- Forces k = s = r + dv, i = r, k - i = dv, and r = min dv dw!
        have hks : k = s := by omega
        have hir_eq : i = r := by omega
        have hki_eq : k - i = dv := by omega
        have hs_eq : s = r + dv := by omega
        have hr_pos : 0 < r := by omega
        -- Prove h dv = 0 in both subcases (dw ≤ dv vs dv < dw)
        have hhdv0 : h dv = 𝟎 := by
          by_cases hdw_le_dv : dw ≤ dv
          · -- Subcase dw ≤ dv: r = dw, so t = s and h s = 1; use (g * h)(s) ≤ 1
            have hreq : r = dw := by omega
            have hts : t = s := by omega
            have hhs1 : h s = 𝟏 := by rw [← hts]; exact hlead.2
            have htwo := sumFin_le_two_terms
              (f := fun j => g j *ₛ h (s - j)) (n := s + 1) (j := 0) (l := r)
              (fun j _ => nonneg_mul (hf.1 j) (hf.2.1 (s - j)))
              (by omega) (by omega) (by omega)
            have hsub0 : s - 0 = s := by omega
            have hsubr : s - r = dv := by omega
            rw [hsub0, hsubr, hf.2.2.1, hhs1, hlead.1, OrdSemiring.one_mul, OrdSemiring.one_mul] at htwo
            have hfs1 : sumFin (fun j => g j *ₛ h (s - j)) (s + 1) ≤ₛ 𝟏 := by
              change conv g h s ≤ₛ 𝟏
              rw [hf.2.2.2.2.2.2 s]
              exact isZeroOne_le_one hf01 s
            exact eq_zero_of_add_le_left (hf.2.1 dv) (OrdSemiring.le_trans htwo hfs1)
          · -- Subcase dv < dw: r = dv > 0, so g dv = 1; Lemma 2 gives h dv = 0
            have hreq : r = dv := by omega
            have hgdv1 : g dv = 𝟏 := by rw [← hreq]; exact hlead.1
            exact lemma2 hf01 hf (by omega) hgdv1
        dsimp only [h0]
        rw [hki_eq, ite_true_of (Nat.le_refl dv), hhdv0, mul_zero]
  -- Step 6: Extract conv g h0 = v and conv g h1 = w
  have hconv_v : ∀ k, conv g h0 k = v k := by
    intro k
    by_cases hk : k < s
    · have hfk := hf.2.2.2.2.2.2 k
      rw [conv_congr_right hh_decomp k, conv_add_right, conv_shift_lt g h1 hk, add_zero] at hfk
      unfold twoBlock at hfk
      rw [ite_true_of hk] at hfk
      exact hfk
    · rw [hzero_overlap k (by omega)]
      exact (hdv.2 k (by omega)).symm
  have hconv_w : ∀ k, conv g h1 k = w k := by
    intro k
    have hfk := hf.2.2.2.2.2.2 (s + k)
    rw [conv_congr_right hh_decomp (s + k), conv_add_right,
        hzero_overlap (s + k) (by omega), OrdSemiring.zero_add,
        conv_shift_ge g h1 (by omega)] at hfk
    have hsub : s + k - s = k := by omega
    rw [hsub] at hfk
    unfold twoBlock at hfk
    rw [ite_false_of (by omega), hsub] at hfk
    exact hfk
  exact ⟨hr_le_min, hh0_nn, hh1_nn, hh0_zero, hconv_v, hconv_w⟩

/-- **Theorem 1 (Sharp Two-Block Factorization Splitting Theorem).**
    For any 0-1 polynomials `v, w` with exact degrees `dv, dw`, `(dv, dw) ≠ (0, 0)`,
    and `n ≥ N*(dv, dw) = max(2 dv, 2 dw, dv + dw + min(dv, dw))`, every normalized
    nonnegative factorization `f = g * h` of `f(x) = x^(n - dw) w(x) + v(x)` splits
    cleanly across the gap: up to swapping `g` and `h`, the smaller factor divides
    both `v` and `w` with nonnegative quotients. -/
theorem factorization_splitting {v w g h : Nat → R} {dv dw n r t : Nat}
    (hv01 : IsZeroOne v) (hw01 : IsZeroOne w)
    (hdv : HasDeg v dv) (hdw : HasDeg w dw)
    (hpos : 1 ≤ dv + dw)
    (hn : nStar dv dw ≤ n)
    (hf : IsNormFact (twoBlock v w (n - dw)) g h r t) :
    ∃ (g' h0 h1 : Nat → R) (r' : Nat),
      (g' = g ∨ g' = h) ∧
      r' ≤ min dv dw ∧ IsNonneg g' ∧ IsNonneg h0 ∧ IsNonneg h1 ∧
      g' 0 = 𝟏 ∧ h0 0 = 𝟏 ∧ HasDeg g' r' ∧
      (∀ k, conv g' h0 k = v k) ∧ (∀ k, conv g' h1 k = w k) := by
  have hn_2dw : 2 * dw ≤ n := by unfold nStar at hn; omega
  have hs_gt : dv < n - dw := by unfold nStar at hn; omega
  have hdw_le : dw ≤ n := by omega
  let s := n - dw
  have hf01 : IsZeroOne (twoBlock v w s) := twoBlock_isZeroOne hv01 hw01 s
  have hfd : HasDeg (twoBlock v w s) n := twoBlock_hasDeg hdw hs_gt hdw_le
  have hrt : r + t = n := deg_add_eq hf hfd
  have hlead : g r = 𝟏 ∧ h t = 𝟏 := leading_coeffs_one hf01 hfd hf
  -- Lemma 5: either r < s or t < s
  have hsep : r < s ∨ t < s := by
    by_cases hr : r < s
    · exact Or.inl hr
    · by_cases ht : t < s
      · exact Or.inr ht
      · -- Both r ≥ s and t ≥ s forces n = 2*dw and r = t = dw > 0, contradicting Lemma 2
        have hreq : r = dw := by omega
        have hteq : t = dw := by omega
        have hdw_pos : 0 < dw := by omega
        have hgdw : g dw = 𝟏 := by rw [← hreq]; exact hlead.1
        have hhdw : h dw = 𝟏 := by rw [← hteq]; exact hlead.2
        have hhdw0 : h dw = 𝟎 := lemma2 hf01 hf hdw_pos hgdw
        rw [hhdw] at hhdw0
        exact False.elim (OrdSemiring.zero_ne_one hhdw0.symm)
  rcases hsep with hr_lt | ht_lt
  · have hsplt := splitting_oriented hv01 hw01 hdv hdw hpos hn hf hr_lt
    refine ⟨g, (fun j => if j ≤ dv then h j else 𝟎), (fun j => h (s + j)), r,
            Or.inl rfl, hsplt.1, hf.1, hsplt.2.1, hsplt.2.2.1,
            hf.2.2.1, hsplt.2.2.2.1, hf.2.2.2.2.1, hsplt.2.2.2.2.1, hsplt.2.2.2.2.2⟩
  · have hf_sym := normFact_symm hf
    have hsplt := splitting_oriented hv01 hw01 hdv hdw hpos hn hf_sym ht_lt
    refine ⟨h, (fun j => if j ≤ dv then g j else 𝟎), (fun j => g (s + j)), t,
            Or.inr rfl, hsplt.1, hf.2.1, hsplt.2.1, hsplt.2.2.1,
            hf.2.2.2.1, hsplt.2.2.2.1, hf.2.2.2.2.2.1, hsplt.2.2.2.2.1, hsplt.2.2.2.2.2⟩

/-! ## 6. Corollaries Answering Both Questions of Hasanbegović (arXiv:2611.14596v1) -/

/-- Helper: if `v` has exact degree `dv` and `g * h0 = v` with `g` of degree `r' ≤ dv`,
    then `h0` has exact degree `dv - r'`. -/
theorem quotient_hasDeg {v g h0 : Nat → R} {dv r' : Nat}
    (hg : IsNonneg g) (hh0 : IsNonneg h0)
    (hdv : HasDeg v dv) (hdg : HasDeg g r') (hr' : r' ≤ dv)
    (hconv : ∀ k, conv g h0 k = v k) :
    HasDeg h0 (dv - r') := by
  have hhi : ∀ j, dv - r' < j → h0 j = 𝟎 := by
    intro j hj
    by_cases h0j : h0 j = 𝟎
    · exact h0j
    · have hprod_ne : g r' *ₛ h0 j ≠ 𝟎 :=
        OrdSemiring.mul_pos_ne_zero hdg.1 h0j (hg r') (hh0 j)
      have hle := sumFin_le_term
        (f := fun i => g i *ₛ h0 (r' + j - i)) (n := r' + j + 1) (j := r')
        (fun i _ => nonneg_mul (hg i) (hh0 (r' + j - i))) (by omega)
      have hsub : r' + j - r' = j := by omega
      rw [hsub] at hle
      have hv0 : sumFin (fun i => g i *ₛ h0 (r' + j - i)) (r' + j + 1) = 𝟎 := by
        change conv g h0 (r' + j) = 𝟎
        rw [hconv (r' + j)]
        exact hdv.2 (r' + j) (by omega)
      rw [hv0] at hle
      exact False.elim (hprod_ne (OrdSemiring.le_antisymm hle (nonneg_mul (hg r') (hh0 j))))
  constructor
  · intro hzero
    have hcv : conv g h0 dv = 𝟎 := by
      unfold conv
      apply sumFin_zero
      intro i _
      by_cases hir : r' < i
      · rw [hdg.2 i hir, OrdSemiring.zero_mul]
      · by_cases hieq : i = r'
        · subst hieq; rw [hzero, mul_zero]
        · rw [hhi (dv - i) (by omega), mul_zero]
    rw [hconv dv] at hcv
    exact hdv.1 hcv
  · exact hhi

/-- **Corollary 1 (Improved Symmetric Large-Gap Fairness — Question 1 of arXiv:2611.14596v1).**
    If `n ≥ N*(dv, dw) = max(2 dv, 2 dw, dv + dw + min(dv, dw))` and EITHER `v` OR `w`
    is fair, then `f(x) = x^(n - dw) w(x) + v(x)` is fair. -/
theorem improved_large_gap_fairness {v w : Nat → R} {dv dw n : Nat}
    (hv01 : IsZeroOne v) (hw01 : IsZeroOne w)
    (hdv : HasDeg v dv) (hdw : HasDeg w dw)
    (hw0 : w 0 = 𝟏)
    (hpos : 1 ≤ dv + dw)
    (hn : nStar dv dw ≤ n)
    (hfair : IsFair v ∨ IsFair w) :
    IsFair (twoBlock v w (n - dw)) := by
  intro g h r t hf
  have hf01 : IsZeroOne (twoBlock v w (n - dw)) := twoBlock_isZeroOne hv01 hw01 (n - dw)
  rcases factorization_splitting hv01 hw01 hdv hdw hpos hn hf with
    ⟨g', h0, h1, r', hg'_eq, hr'_min, hg'_nn, hh0_nn, hh1_nn, hg'0, hh00, hdg', hcv, hcw⟩
  have hg'01 : IsZeroOne g' := by
    rcases hfair with hfv | hfw
    · have hdh0 : HasDeg h0 (dv - r') :=
        quotient_hasDeg hg'_nn hh0_nn hdv hdg' (by omega) hcv
      exact (hfv g' h0 r' (dv - r') ⟨hg'_nn, hh0_nn, hg'0, hh00, hdg', hdh0, hcv⟩).1
    · have hh10 : h1 0 = 𝟏 := by
        have hcw0 := hcw 0
        unfold conv at hcw0
        simp only [sumFin] at hcw0
        rw [OrdSemiring.zero_add, hg'0, OrdSemiring.one_mul] at hcw0
        rw [hcw0, hw0]
      have hdh1 : HasDeg h1 (dw - r') :=
        quotient_hasDeg hg'_nn hh1_nn hdw hdg' (by omega) hcw
      exact (hfw g' h1 r' (dw - r') ⟨hg'_nn, hh1_nn, hg'0, hh10, hdg', hdh1, hcw⟩).1
  rcases hg'_eq with rfl | rfl
  · exact ⟨hg'01, zero_one_other_factor hf01 hf hg'01⟩
  · exact ⟨zero_one_other_factor hf01 (normFact_symm hf) hg'01, hg'01⟩

/-- **Corollary 2 (Unconditional Fairness for Factor-Disjoint Blocks).**
    If `v` and `w` share no non-constant common nonnegative divisor (in particular,
    if `gcd(v, w) = 1`), then `f(x) = x^(n - dw) w(x) + v(x)` has NO nontrivial
    nonnegative factorization for any `n ≥ N*(dv, dw)` and is unconditionally fair —
    even without assuming `v` or `w` is fair. -/
theorem factor_disjoint_fair {v w : Nat → R} {dv dw n : Nat}
    (hv01 : IsZeroOne v) (hw01 : IsZeroOne w)
    (hdv : HasDeg v dv) (hdw : HasDeg w dw)
    (hpos : 1 ≤ dv + dw)
    (hn : nStar dv dw ≤ n)
    (hdisj : ∀ g' h0 h1 r', 1 ≤ r' → IsNonneg g' → IsNonneg h0 → IsNonneg h1 →
      g' 0 = 𝟏 → HasDeg g' r' → (∀ k, conv g' h0 k = v k) → (∀ k, conv g' h1 k = w k) → False) :
    IsFair (twoBlock v w (n - dw)) := by
  intro g h r t hf
  have hf01 : IsZeroOne (twoBlock v w (n - dw)) := twoBlock_isZeroOne hv01 hw01 (n - dw)
  rcases factorization_splitting hv01 hw01 hdv hdw hpos hn hf with
    ⟨g', h0, h1, r', hg'_eq, _, hg'_nn, hh0_nn, hh1_nn, hg'0, _, hdg', hcv, hcw⟩
  have hr'0 : r' = 0 := by
    by_cases h1r : 1 ≤ r'
    · exact False.elim (hdisj g' h0 h1 r' h1r hg'_nn hh0_nn hh1_nn hg'0 hdg' hcv hcw)
    · omega
  have hg'01 : IsZeroOne g' := by
    intro i
    by_cases hi : i = 0
    · subst hi; right; exact hg'0
    · left; exact hdg'.2 i (by omega)
  rcases hg'_eq with rfl | rfl
  · exact ⟨hg'01, zero_one_other_factor hf01 hf hg'01⟩
  · exact ⟨zero_one_other_factor hf01 (normFact_symm hf) hg'01, hg'01⟩

/-- **Corollary 3 (Converse Lifting Criterion — Question 2 of arXiv:2611.14596v1).**
    For ANY `s > dv` (no large-gap hypothesis needed!), if `w = v * q` for some
    nonnegative polynomial `q` with `q(0) = 1` and `twoBlock v w s` is fair, then `v` is fair. -/
theorem converse_multiple {v w q : Nat → R} {dv dq s : Nat}
    (hdv : HasDeg v dv) (hs : dv < s)
    (hq_nn : IsNonneg q) (hq0 : q 0 = 𝟏) (hdq : HasDeg q dq)
    (hwq : ∀ k, conv v q k = w k)
    (hfair_f : IsFair (twoBlock v w s)) :
    IsFair v := by
  intro g h0 r t hv_fact
  rcases hv_fact with ⟨hg_nn, hh0_nn, hg0, hh00, hdg, hdh0, hcv⟩
  -- Construct h1 = h0 * q and H = h0 + x^s * h1
  let h1 : Nat → R := fun k => conv h0 q k
  let H : Nat → R := fun k => h0 k +ₛ shiftPoly h1 s k
  have hh1_nn : IsNonneg h1 := fun k => by
    unfold h1 conv
    exact sumFin_nonneg (fun i _ => nonneg_mul (hh0_nn i) (hq_nn (k - i)))
  have hH_nn : IsNonneg H := fun k => by
    dsimp only [H, shiftPoly]
    by_cases hk : k < s
    · rw [ite_true_of hk, add_zero]; exact hh0_nn k
    · rw [ite_false_of hk]; exact nonneg_add (hh0_nn k) (hh1_nn (k - s))
  have hH0 : H 0 = 𝟏 := by
    dsimp only [H, shiftPoly]
    rw [ite_true_of (by omega), add_zero]
    exact hh00
  -- Degree of h0 is t ≤ dv (since r + t = dv)
  have hrt : r + t = dv := deg_add_eq ⟨hg_nn, hh0_nn, hg0, hh00, hdg, hdh0, hcv⟩ hdv
  -- Degree of h1 = h0 * q is t + dq
  have hdh1 : HasDeg h1 (t + dq) := by
    constructor
    · have hsingle : conv h0 q (t + dq) = h0 t *ₛ q dq := by
        unfold conv
        have hs' := sumFin_eq_single (f := fun i => h0 i *ₛ q (t + dq - i))
          (n := t + dq + 1) (j := t) (by omega) (fun i _ hne => by
            by_cases hit : t < i
            · rw [hdh0.2 i hit, OrdSemiring.zero_mul]
            · rw [hdq.2 (t + dq - i) (by omega), mul_zero])
        have hsub : t + dq - t = dq := by omega
        rw [hsub] at hs'
        exact hs'
      change conv h0 q (t + dq) ≠ 𝟎
      rw [hsingle]
      exact OrdSemiring.mul_pos_ne_zero hdh0.1 hdq.1 (hh0_nn t) (hq_nn dq)
    · intro i hi
      unfold h1 conv
      apply sumFin_zero
      intro j _
      by_cases hjt : t < j
      · rw [hdh0.2 j hjt, OrdSemiring.zero_mul]
      · rw [hdq.2 (i - j) (by omega), mul_zero]
  -- Degree of H is s + t + dq
  have hdH : HasDeg H (s + (t + dq)) := by
    constructor
    · dsimp only [H, shiftPoly]
      have hge : ¬ (s + (t + dq) < s) := by omega
      have hhi0 : h0 (s + (t + dq)) = 𝟎 := hdh0.2 (s + (t + dq)) (by omega)
      have hsub : s + (t + dq) - s = t + dq := by omega
      rw [ite_false_of hge, hhi0, OrdSemiring.zero_add, hsub]
      exact hdh1.1
    · intro i hi
      dsimp only [H, shiftPoly]
      have hge : ¬ (i < s) := by omega
      have hhi0 : h0 i = 𝟎 := hdh0.2 i (by omega)
      rw [ite_false_of hge, hhi0, OrdSemiring.zero_add]
      exact hdh1.2 (i - s) (by omega)
  -- Associativity of conv: conv g (conv h0 q) = conv (conv g h0) q = conv v q = w
  have hconv_assoc : ∀ k, conv g h1 k = w k := by
    intro k
    rw [← hwq k]
    -- Show conv g (conv h0 q) k = conv (conv g h0) q k by double-sum reindexing
    have hassoc_gen : ∀ (a b c : Nat → R) (m : Nat),
        conv a (conv b c) m = conv (conv a b) c m := by
      intro a b c m
      -- Both sides equal sum_{i=0}^m sum_{j=0}^{m-i} a i * b j * c (m - i - j)
      -- Prove by induction on `m` after expanding conv on the right?
      -- Even cleaner: prove for general triangle sum `tri f m`!
      let tri : (Nat → Nat → R) → Nat → R := fun F n =>
        sumFin (fun i => sumFin (fun j => F i j) (n - i)) n
      have htri_swap : ∀ (F : Nat → Nat → R) (n : Nat),
          tri F n = sumFin (fun s => sumFin (fun i => F i (s - i)) (s + 1)) n := by
        intro F n
        induction n with
        | zero => rfl
        | succ m ih =>
          dsimp only [tri] at ih ⊢
          change sumFin (fun i => sumFin (fun j => F i j) (m + 1 - i)) m +ₛ
                 sumFin (fun j => F m j) (m + 1 - m) =
                 sumFin (fun s => sumFin (fun i => F i (s - i)) (s + 1)) m +ₛ
                 sumFin (fun i => F i (m - i)) (m + 1)
          rw [← ih]
          have hstep :
              sumFin (fun i => sumFin (fun j => F i j) (m + 1 - i)) m =
              sumFin (fun i => sumFin (fun j => F i j) (m - i)) m +ₛ
              sumFin (fun i => F i (m - i)) m := by
            rw [← sumFin_add]
            apply sumFin_congr
            intro i hi
            have hsub : m + 1 - i = (m - i) + 1 := by omega
            rw [hsub]
            rfl
          rw [hstep, OrdSemiring.add_assoc]
          congr 1
          have hsubm : m + 1 - m = 1 := by omega
          rw [hsubm]
          change sumFin (fun i => F i (m - i)) m +ₛ (𝟎 +ₛ F m 0) =
                 sumFin (fun i => F i (m - i)) m +ₛ F m (m - m)
          have hsub0 : m - m = 0 := by omega
          rw [OrdSemiring.zero_add, hsub0]
      have hlhs : conv a (conv b c) m = tri (fun i j => a i *ₛ (b j *ₛ c (m - i - j))) (m + 1) := by
        unfold conv
        dsimp only [tri]
        apply sumFin_congr
        intro i hi
        have hsub : m + 1 - i = (m - i) + 1 := by omega
        rw [hsub]
        have hdist : ∀ (u : Nat → R) (x : R) (n : Nat),
            x *ₛ sumFin u n = sumFin (fun j => x *ₛ u j) n := by
          intro u x n
          induction n with
          | zero => exact mul_zero x
          | succ p ihp =>
            simp only [sumFin]
            rw [OrdSemiring.left_distrib, ihp]
        rw [hdist]
      have hrhs : conv (conv a b) c m =
          sumFin (fun s => sumFin (fun i => a i *ₛ (b (s - i) *ₛ c (m - s))) (s + 1)) (m + 1) := by
        unfold conv
        apply sumFin_congr
        intro s _
        have hdistR : ∀ (u : Nat → R) (x : R) (n : Nat),
            sumFin u n *ₛ x = sumFin (fun i => u i *ₛ x) n := by
          intro u x n
          induction n with
          | zero => exact OrdSemiring.zero_mul x
          | succ p ihp =>
            simp only [sumFin]
            rw [OrdSemiring.mul_comm (sumFin u p +ₛ u p) x, OrdSemiring.left_distrib,
                OrdSemiring.mul_comm x (sumFin u p), OrdSemiring.mul_comm x (u p), ihp]
        rw [hdistR]
        apply sumFin_congr
        intro i _
        exact OrdSemiring.mul_assoc (a i) (b (s - i)) (c (m - s))
      rw [hlhs, htri_swap, hrhs]
      apply sumFin_congr
      intro s _
      apply sumFin_congr
      intro i hi
      have hsub : m - i - (s - i) = m - s := by omega
      rw [hsub]
    rw [hassoc_gen g h0 q k]
    change sumFin (fun i => conv g h0 i *ₛ q (k - i)) (k + 1) =
           sumFin (fun i => v i *ₛ q (k - i)) (k + 1)
    apply sumFin_congr
    intro i _
    rw [hcv i]
  -- Show conv g H = twoBlock v w s
  have hconv_f : ∀ k, conv g H k = twoBlock v w s k := by
    intro k
    have hadd : conv g H k = conv g h0 k +ₛ conv g (shiftPoly h1 s) k :=
      conv_add_right g h0 (shiftPoly h1 s) k
    rw [hadd, hcv k]
    unfold twoBlock
    by_cases hk : k < s
    · rw [ite_true_of hk, conv_shift_lt g h1 hk, add_zero]
    · rw [ite_false_of hk, hdv.2 k (by omega), OrdSemiring.zero_add,
          conv_shift_ge g h1 (by omega), hconv_assoc (k - s)]
  -- Apply fairness of twoBlock v w s
  have hfair_res := hfair_f g H r (s + (t + dq)) ⟨hg_nn, hH_nn, hg0, hH0, hdg, hdH, hconv_f⟩
  refine ⟨hfair_res.1, fun j => ?_⟩
  by_cases hj : j < s
  · have hHj := hfair_res.2 j
    dsimp only [H, shiftPoly] at hHj
    rw [ite_true_of hj, add_zero] at hHj
    exact hHj
  · left; exact hdh0.2 j (by omega)

end Theory

/-! ## 7. Bound Dominance & Concrete Sharpness Witness -/

/-- Our threshold `nStar dv dw` never exceeds Hasanbegović's Theorem 4 bound
    `max (dw + 2 * dv) (2 * dw)` and strictly improves it whenever `0 < dw < dv`. -/
theorem nStar_le_hasanbegovic_thm4 (dv dw : Nat) :
    nStar dv dw ≤ max (dw + 2 * dv) (2 * dw) := by
  unfold nStar; omega

/-- Our threshold `nStar dv dw` never exceeds Hasanbegović's Corollary bound
    `dv + dw + max dv dw` and strictly improves it whenever `dv ≠ dw` and `min dv dw > 0`. -/
theorem nStar_le_hasanbegovic_cor (dv dw : Nat) :
    nStar dv dw ≤ dv + dw + max dv dw := by
  unfold nStar; omega

/-- Concrete sharpness example: at `dv = 4, dw = 3`, `nStar 4 3 = 10`,
    while at `n = 9 = nStar 4 3 - 1`, `g(x) = 1 + x^2` and `h(x) = 1 + x^4 + x^7`
    multiply to `f(x) = (1 + x^2 + x^4) + x^6(1 + x + x^3)`, which does NOT split. -/
def gWitness : Nat → Nat
  | 0 => 1
  | 2 => 1
  | _ => 0

def hWitness : Nat → Nat
  | 0 => 1
  | 4 => 1
  | 7 => 1
  | _ => 0

def vWitness : Nat → Nat
  | 0 => 1
  | 2 => 1
  | 4 => 1
  | _ => 0

def wWitness : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 3 => 1
  | _ => 0

theorem sharpness_witness_threshold : nStar 4 3 = 10 := by decide

theorem sharpness_witness_product :
    ∀ k, k ≤ 10 → conv gWitness hWitness k = twoBlock vWitness wWitness 6 k := by
  intro k hk
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | 10 => decide
  | k + 11 => omega

/-- `gWitness` cannot divide `vWitness` with any nonnegative quotient `q` over `Nat`:
    evaluating at degrees `0, 2, 4, 6` forces `q 0 = 1`, `q 2 = 0`, `q 4 = 1`, and `q 6 + q 4 = 0`, impossible. -/
theorem sharpness_witness_no_split :
    ¬ ∃ q : Nat → Nat, ∀ k, conv gWitness q k = vWitness k := by
  intro ⟨q, hq⟩
  have h0 := hq 0
  have h2 := hq 2
  have h4 := hq 4
  have h6 := hq 6
  change 0 + 1 * q 0 = 1 at h0
  change 0 + 1 * q 2 + 0 * q 1 + 1 * q 0 = 1 at h2
  change 0 + 1 * q 4 + 0 * q 3 + 1 * q 2 + 0 * q 1 + 0 * q 0 = 1 at h4
  change 0 + 1 * q 6 + 0 * q 5 + 1 * q 4 + 0 * q 3 + 0 * q 2 + 0 * q 1 + 0 * q 0 = 0 at h6
  omega

#print axioms factorization_splitting
#print axioms improved_large_gap_fairness
#print axioms factor_disjoint_fair
#print axioms converse_multiple
#print axioms nStar_le_hasanbegovic_thm4
#print axioms nStar_le_hasanbegovic_cor
#print axioms sharpness_witness_product
#print axioms sharpness_witness_no_split

end HasanbegovicPolynomials
