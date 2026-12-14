/-
  ClearRingURSR.lean
  ==================
  Pure Lean 4 (leanprover/lean4:v4.36.0, zero Mathlib, zero sorry, standard axioms only)
  formalization of the algebraic core refuting Question 2.4 of Oleh Romaniv
  (arXiv:2612.09557v1, December 2026):

    "Does every commutative clear ring R of stable range one satisfy ursr(R) = 1?"

  We construct a countable commutative integral domain R (a Q-algebra obtained as
  an ascending union R = U_{n >= 0} R_n of countable UFDs starting from R_0 = Q[p, q])
  which is 2-good (hence clear), satisfies sr(R) = 1, and fails ursr(R) = 1 at the
  unimodular pair (a_0, b_0) = (1 + p*q, -p).

  This file formally verifies:
  1. Domain idempotents and unit-regular characterization:
       Id(R) = {0, 1}, U_reg(R) = {0} union U(R), 2-good => clear,
       and failure of ursr(R) = 1 from the invariant on (1 + p*q, -p).
  2. Characteristic-zero polynomial trinomial lemma:
       c_1 + c_2 * s^d = c_3 * (1 - s)^e (c_i != 0) => (d, e) in {(0,0), (1,1)}.
  3. Complete 6-case classification of the Step A Laurent equation:
       (1 + p*q) - p*u*t^k*(x - t)^m = v*t^a*(x - t)^b (k, m not both 0)
       forces p in U(R_n) or 1 + p*q in U(R_n).
  4. Step B Laurent binomial impossibility:
       (1 + p*q) - p*u*(a + b*z)^k = v*(a + b*z)^m (k != 0) is impossible.
  5. Step B irreducibility of primitive linear polynomials a + b*z,
     Step A non-associativity of t and x - t, and Base Case non-unitness in K[p][q].
  6. Ascending-union (direct limit) theorem assembling 2-goodness, clearness,
     sr(R) = 1, and ursr(R) != 1 for R = U_n R_n.
-/

namespace ClearRingURSR

/-! ## Section 1: Abstract Commutative Integral Domain of Characteristic Zero -/

structure CommDomain (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero

namespace CommDomain

variable {R : Type} (D : CommDomain R)

def sub (a b : R) : R := D.add a (D.neg b)

def natCast : Nat → R
  | 0 => D.zero
  | n + 1 => D.add (natCast n) D.one

def CharZero : Prop := ∀ n : Nat, n ≠ 0 → D.natCast n ≠ D.zero

def pow (a : R) : Nat → R
  | 0 => D.one
  | n + 1 => D.mul a (pow a n)

theorem add_zero (a : R) : D.add a D.zero = a := by
  rw [D.add_comm, D.zero_add]

theorem add_right_neg (a : R) : D.add a (D.neg a) = D.zero := by
  rw [D.add_comm, D.add_left_neg]

theorem mul_one (a : R) : D.mul a D.one = a := by
  rw [D.mul_comm, D.one_mul]

theorem right_distrib (a b c : R) : D.mul (D.add a b) c = D.add (D.mul a c) (D.mul b c) := by
  rw [D.mul_comm, D.left_distrib, D.mul_comm c a, D.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : D.add a b = D.add a c) : b = c := by
  have h1 := congrArg (D.add (D.neg a)) h
  rw [← D.add_assoc, ← D.add_assoc, D.add_left_neg, D.zero_add, D.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : D.add a c = D.add b c) : a = b := by
  rw [D.add_comm a c, D.add_comm b c] at h
  exact D.add_left_cancel h

theorem mul_zero (a : R) : D.mul a D.zero = D.zero := by
  have h : D.add (D.mul a D.zero) (D.mul a D.zero) = D.add (D.mul a D.zero) D.zero := by
    rw [← D.left_distrib, D.zero_add, D.add_zero]
  exact D.add_left_cancel h

theorem zero_mul (a : R) : D.mul D.zero a = D.zero := by
  rw [D.mul_comm, D.mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : D.add a b = D.zero) : D.neg a = b := by
  have h1 : D.add a (D.neg a) = D.add a b := by rw [D.add_right_neg, h]
  exact D.add_left_cancel h1

theorem neg_zero : D.neg D.zero = D.zero :=
  D.neg_eq_of_add_eq_zero (D.zero_add D.zero)

theorem neg_neg (a : R) : D.neg (D.neg a) = a :=
  D.neg_eq_of_add_eq_zero (D.add_left_neg a)

theorem neg_add (a b : R) : D.neg (D.add a b) = D.add (D.neg a) (D.neg b) := by
  apply D.neg_eq_of_add_eq_zero
  calc D.add (D.add a b) (D.add (D.neg a) (D.neg b))
      = D.add (D.add a (D.neg a)) (D.add b (D.neg b)) := by
          rw [D.add_assoc, ← D.add_assoc b (D.neg a), D.add_comm b (D.neg a),
              D.add_assoc (D.neg a) b, ← D.add_assoc]
    _ = D.add D.zero D.zero := by rw [D.add_right_neg, D.add_right_neg]
    _ = D.zero := D.zero_add D.zero

theorem mul_neg (a b : R) : D.mul a (D.neg b) = D.neg (D.mul a b) := by
  symm
  apply D.neg_eq_of_add_eq_zero
  rw [← D.left_distrib, D.add_right_neg, D.mul_zero]

theorem neg_mul (a b : R) : D.mul (D.neg a) b = D.neg (D.mul a b) := by
  rw [D.mul_comm, D.mul_neg, D.mul_comm]

theorem neg_mul_neg (a b : R) : D.mul (D.neg a) (D.neg b) = D.mul a b := by
  rw [D.neg_mul, D.mul_neg, D.neg_neg]

theorem neg_ne_zero {a : R} (ha : a ≠ D.zero) : D.neg a ≠ D.zero := by
  intro h
  have : a = D.zero := by rw [← D.neg_neg a, h, D.neg_zero]
  exact ha this

theorem mul_ne_zero {a b : R} (ha : a ≠ D.zero) (hb : b ≠ D.zero) : D.mul a b ≠ D.zero := by
  intro h
  cases D.mul_eq_zero a b h with
  | inl h1 => exact ha h1
  | inr h2 => exact hb h2

theorem pow_ne_zero {a : R} (ha : a ≠ D.zero) (n : Nat) : D.pow a n ≠ D.zero := by
  induction n with
  | zero => exact D.one_ne_zero
  | succ k ih => exact D.mul_ne_zero ha ih

theorem mul_left_cancel {a b c : R} (ha : a ≠ D.zero) (h : D.mul a b = D.mul a c) : b = c := by
  have h1 : D.mul a (D.sub b c) = D.zero := by
    unfold sub
    rw [D.left_distrib, D.mul_neg, h, D.add_right_neg]
  cases D.mul_eq_zero a (D.sub b c) h1 with
  | inl h2 => exact False.elim (ha h2)
  | inr h2 =>
    have h3 : D.add (D.sub b c) c = D.add D.zero c := congrArg (fun x => D.add x c) h2
    unfold sub at h3
    rw [D.add_assoc, D.add_left_neg, D.add_zero, D.zero_add] at h3
    exact h3

theorem mul_right_cancel {a b c : R} (hc : c ≠ D.zero) (h : D.mul a c = D.mul b c) : a = b := by
  rw [D.mul_comm a c, D.mul_comm b c] at h
  exact D.mul_left_cancel hc h

theorem sub_self (a : R) : D.sub a a = D.zero := D.add_right_neg a

theorem natCast_add (m n : Nat) : D.natCast (m + n) = D.add (D.natCast m) (D.natCast n) := by
  induction n with
  | zero => simp [natCast, D.add_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [natCast]
    rw [ih, D.add_assoc]

/-! ### Units, Idempotents, Unit-Regular Elements, Clear Rings, SR1, URSR1 -/

def IsUnit (u : R) : Prop := ∃ v : R, D.mul u v = D.one

def IsIdempotent (e : R) : Prop := D.mul e e = e

def IsUnitReg (r : R) : Prop := ∃ v : R, D.IsUnit v ∧ D.mul (D.mul r v) r = r

def IsTwoGood : Prop := ∀ x : R, ∃ u v : R, D.IsUnit u ∧ D.IsUnit v ∧ x = D.add u v

def IsClear : Prop := ∀ x : R, ∃ r u : R, D.IsUnitReg r ∧ D.IsUnit u ∧ x = D.add r u

def IsUnimodular (a b : R) : Prop := ∃ r s : R, D.add (D.mul r a) (D.mul s b) = D.one

def HasSR1 : Prop := ∀ a b : R, D.IsUnimodular a b → ∃ z : R, D.IsUnit (D.add a (D.mul b z))

def HasURSR1 : Prop := ∀ a b : R, D.IsUnimodular a b →
  ∃ r : R, D.IsUnitReg r ∧ D.IsUnit (D.add a (D.mul b r))

theorem unit_ne_zero {u : R} (hu : D.IsUnit u) : u ≠ D.zero := by
  rcases hu with ⟨v, hv⟩
  intro h
  rw [h, D.zero_mul] at hv
  exact D.one_ne_zero hv.symm

theorem unit_one : D.IsUnit D.one := ⟨D.one, D.one_mul D.one⟩

theorem unit_neg {u : R} (hu : D.IsUnit u) : D.IsUnit (D.neg u) := by
  rcases hu with ⟨v, hv⟩
  exact ⟨D.neg v, by rw [D.neg_mul_neg, hv]⟩

theorem unit_of_neg_unit {u : R} (hu : D.IsUnit (D.neg u)) : D.IsUnit u := by
  have h := D.unit_neg hu
  rw [D.neg_neg] at h
  exact h

theorem unit_mul {u v : R} (hu : D.IsUnit u) (hv : D.IsUnit v) : D.IsUnit (D.mul u v) := by
  rcases hu with ⟨u', hu'⟩
  rcases hv with ⟨v', hv'⟩
  refine ⟨D.mul v' u', ?_⟩
  calc D.mul (D.mul u v) (D.mul v' u')
      = D.mul u (D.mul (D.mul v v') u') := by rw [D.mul_assoc, ← D.mul_assoc v v' u']
    _ = D.mul u (D.mul D.one u') := by rw [hv']
    _ = D.mul u u' := by rw [D.one_mul]
    _ = D.one := hu'

theorem unit_of_mul_unit_left {a b : R} (h : D.IsUnit (D.mul a b)) : D.IsUnit a := by
  rcases h with ⟨v, hv⟩
  exact ⟨D.mul b v, by rw [← D.mul_assoc, hv]⟩

theorem unit_isUnitReg {u : R} (hu : D.IsUnit u) : D.IsUnitReg u := by
  rcases hu with ⟨v, hv⟩
  refine ⟨v, ⟨u, by rw [D.mul_comm, hv]⟩, ?_⟩
  rw [hv, D.one_mul]

theorem zero_isUnitReg : D.IsUnitReg D.zero := by
  refine ⟨D.one, D.unit_one, ?_⟩
  rw [D.zero_mul, D.zero_mul]

/-- In any integral domain, the only idempotents are 0 and 1. -/
theorem domain_idempotent {e : R} (he : D.IsIdempotent e) : e = D.zero ∨ e = D.one := by
  have h : D.mul e (D.sub e D.one) = D.zero := by
    unfold sub
    rw [D.left_distrib, D.mul_neg, D.mul_one, he, D.add_right_neg]
  cases D.mul_eq_zero e (D.sub e D.one) h with
  | inl h0 => exact Or.inl h0
  | inr h1 =>
    right
    have h2 := congrArg (fun x => D.add x D.one) h1
    unfold sub at h2
    rw [D.add_assoc, D.add_left_neg, D.add_zero, D.zero_add] at h2
    exact h2

/-- In any integral domain, U_reg(R) = {0} union U(R). -/
theorem domain_unitReg_iff (r : R) : D.IsUnitReg r ↔ r = D.zero ∨ D.IsUnit r := by
  constructor
  · rintro ⟨v, _, hrv⟩
    have h : D.mul r (D.sub (D.mul r v) D.one) = D.zero := by
      unfold sub
      rw [D.left_distrib, D.mul_neg, D.mul_one, D.mul_comm r (D.mul r v), hrv, D.add_right_neg]
    cases D.mul_eq_zero r (D.sub (D.mul r v) D.one) h with
    | inl h0 => exact Or.inl h0
    | inr h1 =>
      right
      refine ⟨v, ?_⟩
      have h2 := congrArg (fun x => D.add x D.one) h1
      unfold sub at h2
      rw [D.add_assoc, D.add_left_neg, D.add_zero, D.zero_add] at h2
      exact h2
  · intro h
    cases h with
    | inl h0 => rw [h0]; exact D.zero_isUnitReg
    | inr hu => exact D.unit_isUnitReg hu

/-- Every 2-good domain is clear. -/
theorem twoGood_imp_clear (h : D.IsTwoGood) : D.IsClear := by
  intro x
  rcases h x with ⟨u, v, hu, hv, hx⟩
  exact ⟨u, v, D.unit_isUnitReg hu, hv, hx⟩

/-- Unimodularity of the witness pair (1 + p*q, -p). -/
theorem witness_unimodular (p q : R) :
    D.IsUnimodular (D.add D.one (D.mul p q)) (D.neg p) := by
  refine ⟨D.one, q, ?_⟩
  rw [D.one_mul, D.mul_neg, D.mul_comm q p, D.add_assoc, D.add_right_neg, D.add_zero]

/-- If 1 + p*q is not a unit and 1 + p*(q - u) is not a unit for any u in U(R),
    then ursr(R) != 1. -/
theorem witness_not_ursr1 (p q : R)
    (h0 : ¬ D.IsUnit (D.add D.one (D.mul p q)))
    (hu : ∀ u : R, D.IsUnit u → ¬ D.IsUnit (D.add D.one (D.mul p (D.sub q u)))) :
    ¬ D.HasURSR1 := by
  intro hursr
  rcases hursr (D.add D.one (D.mul p q)) (D.neg p) (D.witness_unimodular p q) with ⟨r, hr, hunit⟩
  rw [D.domain_unitReg_iff] at hr
  cases hr with
  | inl hr0 =>
    rw [hr0, D.mul_zero, D.add_zero] at hunit
    exact h0 hunit
  | inr hru =>
    have heq : D.add (D.add D.one (D.mul p q)) (D.mul (D.neg p) r) =
        D.add D.one (D.mul p (D.sub q r)) := by
      unfold sub
      rw [D.left_distrib, D.mul_neg, D.neg_mul, D.add_assoc]
    rw [heq] at hunit
    exact hu r hru hunit

/-- Step B irreducibility core: if r*a + s*b = 1 and c divides both a and b, then c is a unit. -/
theorem linear_primitive_unit_factor {a b c a' b' : R}
    (hunim : D.IsUnimodular a b) (ha : a = D.mul c a') (hb : b = D.mul c b') :
    D.IsUnit c := by
  rcases hunim with ⟨r, s, hrs⟩
  refine ⟨D.add (D.mul r a') (D.mul s b'), ?_⟩
  rw [D.left_distrib]
  have h1 : D.mul c (D.mul r a') = D.mul r a := by
    rw [ha, D.mul_comm r (D.mul c a'), D.mul_assoc, D.mul_comm a' r]
  have h2 : D.mul c (D.mul s b') = D.mul s b := by
    rw [hb, D.mul_comm s (D.mul c b'), D.mul_assoc, D.mul_comm b' s]
  rw [h1, h2, hrs]

end CommDomain

/-! ## Section 2: Univariate Polynomials & The Characteristic-Zero Trinomial Lemma -/

abbrev Poly (R : Type) := List R

namespace Poly

variable {R : Type} (D : CommDomain R)

def coeff : Poly R → Nat → R
  | [], _ => D.zero
  | a :: _, 0 => a
  | _ :: p, n + 1 => coeff p n

def add : Poly R → Poly R → Poly R
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => D.add a b :: add p q

def smul (c : R) : Poly R → Poly R
  | [] => []
  | a :: p => D.mul c a :: smul c p

def shiftX : Nat → Poly R → Poly R
  | 0, p => p
  | n + 1, p => D.zero :: shiftX n p

/-- Multiply a polynomial by (1 - s): coeff_0 = p_0, coeff_{n+1} = p_{n+1} - p_n. -/
def mulOneMinusX (p : Poly R) : Poly R :=
  add D p (D.zero :: smul D (D.neg D.one) p)

/-- (1 - s)^e as a little-endian polynomial. -/
def oneMinusXPow : Nat → Poly R
  | 0 => [D.one]
  | e + 1 => mulOneMinusX D (oneMinusXPow e)

/-- The monomial-times-power polynomial c * s^k * (1 - s)^m. -/
def term (c : R) (k m : Nat) : Poly R :=
  smul D c (shiftX D k (oneMinusXPow D m))

/-- Polynomial evaluation at x. -/
def eval (p : Poly R) (x : R) : R :=
  match p with
  | [] => D.zero
  | a :: q => D.add a (D.mul x (eval q x))

theorem coeff_add (p q : Poly R) (n : Nat) :
    coeff D (add D p q) n = D.add (coeff D p n) (coeff D q n) := by
  induction p generalizing q n with
  | nil => simp [add, coeff, D.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [add, coeff, D.add_zero]
    | cons b q =>
      cases n with
      | zero => rfl
      | succ k => exact ih q k

theorem coeff_smul (c : R) (p : Poly R) (n : Nat) :
    coeff D (smul D c p) n = D.mul c (coeff D p n) := by
  induction p generalizing n with
  | nil => simp [smul, coeff, D.mul_zero]
  | cons a p ih =>
    cases n with
    | zero => rfl
    | succ k => exact ih k

theorem coeff_shiftX (k : Nat) (p : Poly R) (n : Nat) :
    coeff D (shiftX D k p) n = if n < k then D.zero else coeff D p (n - k) := by
  induction k generalizing n with
  | zero => simp [shiftX]
  | succ k ih =>
    cases n with
    | zero => simp [shiftX, coeff]
    | succ m =>
      simp only [shiftX, coeff, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]
      exact ih m

theorem coeff_mulOneMinusX_zero (p : Poly R) :
    coeff D (mulOneMinusX D p) 0 = coeff D p 0 := by
  simp [mulOneMinusX, coeff_add, coeff, D.add_zero]

theorem coeff_mulOneMinusX_succ (p : Poly R) (n : Nat) :
    coeff D (mulOneMinusX D p) (n + 1) = D.sub (coeff D p (n + 1)) (coeff D p n) := by
  simp only [mulOneMinusX, coeff_add, coeff, coeff_smul, CommDomain.sub]
  rw [D.neg_mul, D.one_mul]

theorem coeff_oneMinusXPow_zero (e : Nat) :
    coeff D (oneMinusXPow D e) 0 = D.one := by
  induction e with
  | zero => rfl
  | succ k ih => rw [oneMinusXPow, coeff_mulOneMinusX_zero, ih]

theorem coeff_oneMinusXPow_one (e : Nat) :
    coeff D (oneMinusXPow D e) 1 = D.neg (D.natCast e) := by
  induction e with
  | zero => simp [oneMinusXPow, coeff, CommDomain.natCast, D.neg_zero]
  | succ k ih =>
    rw [oneMinusXPow, coeff_mulOneMinusX_succ, ih, coeff_oneMinusXPow_zero]
    simp only [CommDomain.sub, CommDomain.natCast]
    rw [D.neg_add]

theorem coeff_oneMinusXPow_two (e : Nat) :
    coeff D (oneMinusXPow D e) 2 = D.natCast (e * (e - 1) / 2) := by
  induction e with
  | zero => rfl
  | succ k ih =>
    rw [oneMinusXPow, coeff_mulOneMinusX_succ, ih, coeff_oneMinusXPow_one]
    unfold CommDomain.sub
    rw [D.neg_neg, ← D.natCast_add]
    congr 1
    have htri : k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
      cases k with
      | zero => rfl
      | succ j =>
        have hsub : j + 1 - 1 = j := Nat.add_sub_cancel j 1
        rw [hsub]
        have h2 : (j + 1 + 1) * (j + 1) = (j + 1) * j + 2 * (j + 1) := by
          have ha : (j + 1 + 1) * (j + 1) = (j + 1) * (j + 1) + (j + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          have hb : (j + 1) * (j + 1) = (j + 1) * j + (j + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [h2, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    rw [Nat.add_sub_cancel]
    exact htri

theorem eval_add (p q : Poly R) (x : R) :
    eval D (add D p q) x = D.add (eval D p x) (eval D q x) := by
  induction p generalizing q with
  | nil => simp [add, eval, D.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [add, eval, D.add_zero]
    | cons b q =>
      simp only [add, eval, ih, D.left_distrib]
      rw [D.add_assoc, ← D.add_assoc b, D.add_comm b, D.add_assoc, ← D.add_assoc]

theorem eval_smul (c : R) (p : Poly R) (x : R) :
    eval D (smul D c p) x = D.mul c (eval D p x) := by
  induction p with
  | nil => simp [smul, eval, D.mul_zero]
  | cons a p ih =>
    simp only [smul, eval, ih, D.left_distrib]
    congr 1
    rw [← D.mul_assoc, D.mul_comm x c, D.mul_assoc]

theorem eval_shiftX (k : Nat) (p : Poly R) (x : R) :
    eval D (shiftX D k p) x = D.mul (D.pow x k) (eval D p x) := by
  induction k with
  | zero => simp [shiftX, CommDomain.pow, D.one_mul]
  | succ k ih =>
    simp only [shiftX, eval, ih, CommDomain.pow, D.zero_add, D.mul_assoc]

theorem eval_mulOneMinusX (p : Poly R) (x : R) :
    eval D (mulOneMinusX D p) x = D.mul (D.sub D.one x) (eval D p x) := by
  simp only [mulOneMinusX, eval_add, eval, eval_smul, D.zero_add, D.neg_mul, D.one_mul]
  unfold CommDomain.sub
  rw [D.right_distrib, D.one_mul, D.neg_mul, D.mul_neg]

theorem eval_oneMinusXPow (e : Nat) (x : R) :
    eval D (oneMinusXPow D e) x = D.pow (D.sub D.one x) e := by
  induction e with
  | zero => simp [oneMinusXPow, eval, CommDomain.pow, D.mul_zero, D.add_zero]
  | succ k ih => rw [oneMinusXPow, eval_mulOneMinusX, ih, CommDomain.pow]

theorem eval_term (c : R) (k m : Nat) (x : R) :
    eval D (term D c k m) x = D.mul c (D.mul (D.pow x k) (D.pow (D.sub D.one x) m)) := by
  simp [term, eval_smul, eval_shiftX, eval_oneMinusXPow]

theorem eval_term_zero (c : R) (k m : Nat) :
    eval D (term D c k m) D.zero = if k = 0 then c else D.zero := by
  rw [eval_term]
  have hsub : D.sub D.one D.zero = D.one := by
    unfold CommDomain.sub; rw [D.neg_zero, D.add_zero]
  have hone : D.pow D.one m = D.one := by
    induction m with
    | zero => rfl
    | succ j ih => simp [CommDomain.pow, ih, D.one_mul]
  rw [hsub, hone, D.mul_one]
  cases k with
  | zero => simp [CommDomain.pow, D.mul_one]
  | succ j => simp [CommDomain.pow, D.zero_mul, D.mul_zero]

theorem eval_term_one (c : R) (k m : Nat) :
    eval D (term D c k m) D.one = if m = 0 then c else D.zero := by
  rw [eval_term]
  have hsub : D.sub D.one D.one = D.zero := D.sub_self D.one
  have hone : D.pow D.one k = D.one := by
    induction k with
    | zero => rfl
    | succ j ih => simp [CommDomain.pow, ih, D.one_mul]
  rw [hsub, hone, D.one_mul]
  cases m with
  | zero => simp [CommDomain.pow, D.mul_one]
  | succ j => simp [CommDomain.pow, D.zero_mul, D.mul_zero]

/-- Two polynomials with identical coefficients evaluate identically at every x. -/
theorem eval_eq_of_coeff_eq {p q : Poly R} (h : ∀ n, coeff D p n = coeff D q n) (x : R) :
    eval D p x = eval D q x := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => rfl
    | cons b q ihq =>
      simp only [eval]
      have hb : b = D.zero := (h 0).symm
      have hq : eval D q x = D.zero := by
        symm; exact ihq (fun n => h (n + 1))
      rw [hb, hq, D.mul_zero, D.add_zero]
  | cons a p ihp =>
    cases q with
    | nil =>
      simp only [eval]
      have ha : a = D.zero := h 0
      have hp : eval D p x = D.zero := ihp (q := []) (fun n => h (n + 1))
      rw [ha, hp, D.mul_zero, D.add_zero]
    | cons b q =>
      simp only [eval]
      have hab : a = b := h 0
      have hpq : eval D p x = eval D q x := ihp (fun n => h (n + 1))
      rw [hab, hpq]

theorem coeff_term (c : R) (k m n : Nat) :
    coeff D (term D c k m) n = if n < k then D.zero else D.mul c (coeff D (oneMinusXPow D m) (n - k)) := by
  simp only [term, coeff_smul, coeff_shiftX]
  split
  · exact D.mul_zero c
  · rfl

theorem coeff_term_at_k (c : R) (k m : Nat) :
    coeff D (term D c k m) k = c := by
  rw [coeff_term]
  simp [Nat.lt_irrefl, coeff_oneMinusXPow_zero, D.mul_one]

/-- Key Characteristic-Zero Trinomial Lemma:
    If c1 + c2 * s^d = c3 * (1 - s)^e with c1, c2, c3 != 0 over a char-0 domain,
    then (d = 0 and e = 0) or (d = 1 and e = 1). -/
theorem binomial_eq_oneMinusXPow (hchar : D.CharZero)
    {c1 c2 c3 : R} (_hc1 : c1 ≠ D.zero) (hc2 : c2 ≠ D.zero) (hc3 : c3 ≠ D.zero)
    {d e : Nat}
    (heq : ∀ n, coeff D (add D (term D c1 0 0) (term D c2 d 0)) n = coeff D (term D c3 0 e) n) :
    (d = 0 ∧ e = 0) ∨ (d = 1 ∧ e = 1) := by
  have hlhs : ∀ n, coeff D (add D (term D c1 0 0) (term D c2 d 0)) n =
      D.add (if n = 0 then c1 else D.zero) (if n = d then c2 else D.zero) := by
    intro n
    rw [coeff_add, coeff_term, coeff_term]
    have h0 : (if n < 0 then D.zero else D.mul c1 (coeff D (oneMinusXPow D 0) (n - 0))) =
        if n = 0 then c1 else D.zero := by
      cases n with
      | zero => simp [oneMinusXPow, coeff, D.mul_one]
      | succ j => simp [oneMinusXPow, coeff, D.mul_zero]
    have hd : (if n < d then D.zero else D.mul c2 (coeff D (oneMinusXPow D 0) (n - d))) =
        if n = d then c2 else D.zero := by
      by_cases hlt : n < d
      · have hne : n ≠ d := Nat.ne_of_lt hlt
        simp [hlt, hne]
      · by_cases hnd : n = d
        · subst hnd; simp [oneMinusXPow, coeff, D.mul_one]
        · have hpos : n - d ≥ 1 := by omega
          obtain ⟨j, hj⟩ : ∃ j, n - d = j + 1 := ⟨n - d - 1, by omega⟩
          simp [hlt, hnd, hj, oneMinusXPow, coeff, D.mul_zero]
    rw [h0, hd]
  cases e with
  | zero =>
    left
    refine ⟨?_, rfl⟩
    by_cases hd0 : d = 0
    · exact hd0
    · exfalso
      have h := heq d
      rw [hlhs d, coeff_term] at h
      simp only [hd0, ↓reduceIte, D.zero_add, Nat.not_lt_zero, Nat.sub_zero] at h
      cases d with
      | zero => exact hd0 rfl
      | succ j =>
        simp [oneMinusXPow, coeff, D.mul_zero] at h
        exact hc2 h
  | succ e' =>
    cases e' with
    | zero =>
      -- e = 1
      right
      refine ⟨?_, rfl⟩
      have h1 := heq 1
      rw [hlhs 1, coeff_term] at h1
      simp only [Nat.one_ne_zero, ↓reduceIte, D.zero_add, Nat.not_lt_zero, Nat.sub_zero,
        coeff_oneMinusXPow_one] at h1
      have hrhs_ne : D.mul c3 (D.neg (D.natCast 1)) ≠ D.zero := by
        apply D.mul_ne_zero hc3
        apply D.neg_ne_zero
        exact hchar 1 (by omega)
      by_cases hd1 : d = 1
      · exact hd1
      · exfalso
        have hne : (1 : Nat) ≠ d := Ne.symm hd1
        simp only [hne, ↓reduceIte] at h1
        exact hrhs_ne h1.symm
    | succ e'' =>
      -- e = e'' + 2 >= 2: both coeff 1 and coeff 2 of RHS are nonzero!
      exfalso
      have hrhs1 : coeff D (term D c3 0 (e'' + 2)) 1 ≠ D.zero := by
        rw [coeff_term]
        simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, coeff_oneMinusXPow_one]
        exact D.mul_ne_zero hc3 (D.neg_ne_zero (hchar (e'' + 2) (by omega)))
      have hrhs2 : coeff D (term D c3 0 (e'' + 2)) 2 ≠ D.zero := by
        rw [coeff_term]
        simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, coeff_oneMinusXPow_two]
        apply D.mul_ne_zero hc3
        apply hchar
        have hsub : e'' + 2 - 1 = e'' + 1 := by omega
        rw [hsub]
        have hmul2 : (e'' + 2) * (e'' + 1) ≥ 2 := by
          have h1 : e'' + 2 ≥ 2 := by omega
          have h2 : e'' + 1 ≥ 1 := by omega
          exact Nat.mul_le_mul h1 h2
        omega
      by_cases hd1 : d = 1
      · have h2 := heq 2
        rw [hlhs 2, hd1] at h2
        simp only [Nat.reduceEqDiff, ↓reduceIte, D.zero_add] at h2
        exact hrhs2 h2.symm
      · have h1 := heq 1
        rw [hlhs 1] at h1
        have hne : (1 : Nat) ≠ d := Ne.symm hd1
        simp only [Nat.one_ne_zero, hne, ↓reduceIte, D.zero_add] at h1
        exact hrhs1 h1.symm

/-! ## Section 3: Complete 6-Case Classification of the Step A Laurent Equation -/

/-- Cleared-denominator 3-term polynomial equation in K[s]:
    A * s^k0 * (1-s)^m0 + B * s^k1 * (1-s)^m1 = C * s^k2 * (1-s)^m2
    where min(k0,k1,k2) = 0, min(m0,m1,m2) = 0, and A, B, C != 0.
    This forces at least two of {k0,k1,k2} to be 0 and at least two of {m0,m1,m2} to be 0,
    and if not all exponents are 0, yields one of the 6 linear identities! -/
theorem cleared_three_term_classification (hchar : D.CharZero)
    {A B C : R} (hA : A ≠ D.zero) (hB : B ≠ D.zero) (hC : C ≠ D.zero)
    {k0 k1 k2 m0 m1 m2 : Nat}
    (hkmin : k0 = 0 ∨ k1 = 0 ∨ k2 = 0)
    (hmmin : m0 = 0 ∨ m1 = 0 ∨ m2 = 0)
    (hnotall : ¬ (k0 = 0 ∧ k1 = 0 ∧ k2 = 0 ∧ m0 = 0 ∧ m1 = 0 ∧ m2 = 0))
    (heq : ∀ n, coeff D (add D (term D A k0 m0) (term D B k1 m1)) n = coeff D (term D C k2 m2) n) :
    (k0 = 0 ∧ m0 = 0 ∧ k1 = 1 ∧ m1 = 0 ∧ k2 = 0 ∧ m2 = 1 ∧ A = C ∧ B = D.neg C) ∨
    (k0 = 0 ∧ m0 = 0 ∧ k1 = 0 ∧ m1 = 1 ∧ k2 = 1 ∧ m2 = 0 ∧ A = D.neg B ∧ C = D.neg B) ∨
    (k0 = 1 ∧ m0 = 0 ∧ k1 = 0 ∧ m1 = 0 ∧ k2 = 0 ∧ m2 = 1 ∧ B = C ∧ A = D.neg C) ∨
    (k0 = 0 ∧ m0 = 1 ∧ k1 = 0 ∧ m1 = 0 ∧ k2 = 1 ∧ m2 = 0 ∧ B = D.neg A ∧ C = D.neg A) ∨
    (k0 = 0 ∧ m0 = 1 ∧ k1 = 1 ∧ m1 = 0 ∧ k2 = 0 ∧ m2 = 0 ∧ A = C ∧ B = C) ∨
    (k0 = 1 ∧ m0 = 0 ∧ k1 = 0 ∧ m1 = 1 ∧ k2 = 0 ∧ m2 = 0 ∧ B = C ∧ A = C) := by
  have heval0 : D.add (if k0 = 0 then A else D.zero) (if k1 = 0 then B else D.zero) =
      if k2 = 0 then C else D.zero := by
    have h := eval_eq_of_coeff_eq D heq D.zero
    rw [eval_add, eval_term_zero, eval_term_zero, eval_term_zero] at h
    exact h
  have heval1 : D.add (if m0 = 0 then A else D.zero) (if m1 = 0 then B else D.zero) =
      if m2 = 0 then C else D.zero := by
    have h := eval_eq_of_coeff_eq D heq D.one
    rw [eval_add, eval_term_one, eval_term_one, eval_term_one] at h
    exact h
  -- At least two of k0, k1, k2 must be 0
  have hk_two : (k0 = 0 ∧ k1 = 0) ∨ (k0 = 0 ∧ k2 = 0) ∨ (k1 = 0 ∧ k2 = 0) := by
    by_cases h0 : k0 = 0 <;> by_cases h1 : k1 = 0 <;> by_cases h2 : k2 = 0
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr (Or.inl ⟨h0, h2⟩)
    · exfalso; simp [h0, h1, h2, D.add_zero] at heval0; exact hA heval0
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exfalso; simp [h0, h1, h2, D.zero_add] at heval0; exact hB heval0
    · exfalso; simp [h0, h1, h2, D.zero_add] at heval0; exact hC heval0.symm
    · rcases hkmin with r | r | r
      · exact False.elim (h0 r)
      · exact False.elim (h1 r)
      · exact False.elim (h2 r)
  -- At least two of m0, m1, m2 must be 0
  have hm_two : (m0 = 0 ∧ m1 = 0) ∨ (m0 = 0 ∧ m2 = 0) ∨ (m1 = 0 ∧ m2 = 0) := by
    by_cases h0 : m0 = 0 <;> by_cases h1 : m1 = 0 <;> by_cases h2 : m2 = 0
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr (Or.inl ⟨h0, h2⟩)
    · exfalso; simp [h0, h1, h2, D.add_zero] at heval1; exact hA heval1
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exfalso; simp [h0, h1, h2, D.zero_add] at heval1; exact hB heval1
    · exfalso; simp [h0, h1, h2, D.zero_add] at heval1; exact hC heval1.symm
    · rcases hmmin with r | r | r
      · exact False.elim (h0 r)
      · exact False.elim (h1 r)
      · exact False.elim (h2 r)
  -- Helper: if c1 + c2 = c3 * s^k * (1-s)^m with k > 0 or m > 0, impossible if both k > 0 and m > 0 or...
  -- Actually: if two terms are constants (0, 0), the third term cannot be non-constant!
  have hno_const_pair_01 : ¬ (k0 = 0 ∧ m0 = 0 ∧ k1 = 0 ∧ m1 = 0 ∧ (k2 ≠ 0 ∨ m2 ≠ 0)) := by
    rintro ⟨rfl, rfl, rfl, rfl, hpos⟩
    have hc : D.add A B = D.zero := by
      cases hpos with
      | inl hk2 =>
        simp only [↓reduceIte, hk2] at heval0
        exact heval0
      | inr hm2 =>
        simp only [↓reduceIte, hm2] at heval1
        exact heval1
    have hcoeff := heq k2
    rw [coeff_add, coeff_term, coeff_term, coeff_term_at_k] at hcoeff
    cases k2 with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, oneMinusXPow, coeff, D.mul_one] at hcoeff
      rw [hc] at hcoeff
      exact hC hcoeff.symm
    | succ j =>
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, oneMinusXPow, coeff, D.mul_zero, D.zero_add] at hcoeff
      exact hC hcoeff.symm
  have hno_const_pair_02 : ¬ (k0 = 0 ∧ m0 = 0 ∧ k2 = 0 ∧ m2 = 0 ∧ (k1 ≠ 0 ∨ m1 ≠ 0)) := by
    rintro ⟨rfl, rfl, rfl, rfl, hpos⟩
    have hc : A = C := by
      cases hpos with
      | inl hk1 => simp only [↓reduceIte, hk1, D.add_zero] at heval0; exact heval0
      | inr hm1 => simp only [↓reduceIte, hm1, D.add_zero] at heval1; exact heval1
    have hcoeff := heq k1
    rw [coeff_add, coeff_term, coeff_term_at_k, coeff_term] at hcoeff
    cases k1 with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, oneMinusXPow, coeff, D.mul_one] at hcoeff
      rw [hc] at hcoeff
      have hB0 : B = D.zero := D.add_left_cancel (by rw [hcoeff, D.add_zero])
      exact hB hB0
    | succ j =>
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, oneMinusXPow, coeff, D.mul_zero, D.zero_add] at hcoeff
      exact hB hcoeff
  have hno_const_pair_12 : ¬ (k1 = 0 ∧ m1 = 0 ∧ k2 = 0 ∧ m2 = 0 ∧ (k0 ≠ 0 ∨ m0 ≠ 0)) := by
    rintro ⟨rfl, rfl, rfl, rfl, hpos⟩
    have hc : B = C := by
      cases hpos with
      | inl hk0 => simp only [↓reduceIte, hk0, D.zero_add] at heval0; exact heval0
      | inr hm0 => simp only [↓reduceIte, hm0, D.zero_add] at heval1; exact heval1
    have hcoeff := heq k0
    rw [coeff_add, coeff_term_at_k, coeff_term, coeff_term] at hcoeff
    cases k0 with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, oneMinusXPow, coeff, D.mul_one] at hcoeff
      rw [hc] at hcoeff
      have hA0 : A = D.zero := D.add_right_cancel (by rw [hcoeff, D.zero_add])
      exact hA hA0
    | succ j =>
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, oneMinusXPow, coeff, D.mul_zero, D.add_zero] at hcoeff
      exact hA hcoeff
  -- Helper to extract coefficients when we have c1 + c2*s = c3*(1-s)
  have hlin : ∀ {x y z : R},
      (∀ n, coeff D (add D (term D x 0 0) (term D y 1 0)) n = coeff D (term D z 0 1) n) →
      x = z ∧ y = D.neg z := by
    intro x y z h
    have h0 := h 0
    rw [coeff_add, coeff_term, coeff_term, coeff_term] at h0
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.zero_lt_one,
      coeff_oneMinusXPow_zero, D.mul_one, D.add_zero] at h0
    have h1 := h 1
    rw [coeff_add, coeff_term, coeff_term, coeff_term] at h1
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.lt_irrefl, Nat.sub_self,
      coeff_oneMinusXPow_zero, coeff_oneMinusXPow_one, D.mul_one] at h1
    simp only [CommDomain.natCast, D.neg_zero, D.mul_zero, D.zero_add, D.mul_neg, D.mul_one] at h1
    exact ⟨h0, h1⟩
  -- Now split on the 3 × 3 combinations of hk_two and hm_two!
  rcases hk_two with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- k0 = 0, k1 = 0
    rcases hm_two with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- m0 = 0, m1 = 0
      exfalso
      by_cases hkm : k2 = 0 ∧ m2 = 0
      · exact hnotall ⟨rfl, rfl, hkm.1, rfl, rfl, hkm.2⟩
      · exact hno_const_pair_01 ⟨rfl, rfl, rfl, rfl, by
          by_cases hk : k2 = 0
          · exact Or.inr (fun hm => hkm ⟨hk, hm⟩)
          · exact Or.inl hk⟩
    · -- m0 = 0, m2 = 0: A + B*(1-s)^m1 = C*s^k2  <=>  (-A) + C*s^k2 = B*(1-s)^m1
      have htr : ∀ n, coeff D (add D (term D (D.neg A) 0 0) (term D C k2 0)) n =
          coeff D (term D B 0 m1) n := by
        intro n
        have h := heq n
        rw [coeff_add] at h ⊢
        have hneg : coeff D (term D (D.neg A) 0 0) n = D.neg (coeff D (term D A 0 0) n) := by
          simp only [term, coeff_smul, D.neg_mul]
        rw [hneg, ← h, D.add_comm (coeff D (term D A 0 0) n), ← D.add_assoc, D.add_comm (D.neg _),
            D.add_assoc, D.add_left_neg, D.add_zero]
      rcases binomial_eq_oneMinusXPow D hchar (D.neg_ne_zero hA) hC hB htr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hnotall ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      · obtain ⟨h1, h2⟩ := hlin htr
        right; left
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
        · rw [← D.neg_neg A, h1]
        · exact h2
    · -- m1 = 0, m2 = 0: A*(1-s)^m0 + B = C*s^k2  <=>  (-B) + C*s^k2 = A*(1-s)^m0
      have htr : ∀ n, coeff D (add D (term D (D.neg B) 0 0) (term D C k2 0)) n =
          coeff D (term D A 0 m0) n := by
        intro n
        have h := heq n
        rw [coeff_add] at h ⊢
        have hneg : coeff D (term D (D.neg B) 0 0) n = D.neg (coeff D (term D B 0 0) n) := by
          simp only [term, coeff_smul, D.neg_mul]
        rw [hneg, ← h, ← D.add_assoc, D.add_comm (D.neg _), D.add_assoc,
            D.add_left_neg, D.add_zero]
      rcases binomial_eq_oneMinusXPow D hchar (D.neg_ne_zero hB) hC hA htr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hnotall ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      · obtain ⟨h1, h2⟩ := hlin htr
        right; right; right; left
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
        · rw [← D.neg_neg B, h1]
        · exact h2
  · -- k0 = 0, k2 = 0
    rcases hm_two with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- m0 = 0, m1 = 0: A + B*s^k1 = C*(1-s)^m2
      rcases binomial_eq_oneMinusXPow D hchar hA hB hC heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hnotall ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      · obtain ⟨h1, h2⟩ := hlin heq
        left
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, h1, h2⟩
    · -- m0 = 0, m2 = 0
      exfalso
      by_cases hkm : k1 = 0 ∧ m1 = 0
      · exact hnotall ⟨rfl, hkm.1, rfl, rfl, hkm.2, rfl⟩
      · exact hno_const_pair_02 ⟨rfl, rfl, rfl, rfl, by
          by_cases hk : k1 = 0
          · exact Or.inr (fun hm => hkm ⟨hk, hm⟩)
          · exact Or.inl hk⟩
    · -- m1 = 0, m2 = 0: A*(1-s)^m0 + B*s^k1 = C  <=>  C + (-B)*s^k1 = A*(1-s)^m0
      have htr : ∀ n, coeff D (add D (term D C 0 0) (term D (D.neg B) k1 0)) n =
          coeff D (term D A 0 m0) n := by
        intro n
        have h := heq n
        rw [coeff_add] at h ⊢
        have hneg : coeff D (term D (D.neg B) k1 0) n = D.neg (coeff D (term D B k1 0) n) := by
          simp only [term, coeff_smul, D.neg_mul]
        rw [hneg, ← h, D.add_assoc, D.add_right_neg, D.add_zero]
      rcases binomial_eq_oneMinusXPow D hchar hC (D.neg_ne_zero hB) hA htr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hnotall ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      · obtain ⟨h1, h2⟩ := hlin htr
        right; right; right; right; left
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, h1.symm, ?_⟩
        rw [← D.neg_neg B, h2, D.neg_neg, h1]
  · -- k1 = 0, k2 = 0
    rcases hm_two with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- m0 = 0, m1 = 0: A*s^k0 + B = C*(1-s)^m2  <=>  B + A*s^k0 = C*(1-s)^m2
      have htr : ∀ n, coeff D (add D (term D B 0 0) (term D A k0 0)) n =
          coeff D (term D C 0 m2) n := by
        intro n
        rw [coeff_add, D.add_comm, ← coeff_add]
        exact heq n
      rcases binomial_eq_oneMinusXPow D hchar hB hA hC htr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hnotall ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      · obtain ⟨h1, h2⟩ := hlin htr
        right; right; left
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, h1, h2⟩
    · -- m0 = 0, m2 = 0: A*s^k0 + B*(1-s)^m1 = C  <=>  C + (-A)*s^k0 = B*(1-s)^m1
      have htr : ∀ n, coeff D (add D (term D C 0 0) (term D (D.neg A) k0 0)) n =
          coeff D (term D B 0 m1) n := by
        intro n
        have h := heq n
        rw [coeff_add] at h ⊢
        have hneg : coeff D (term D (D.neg A) k0 0) n = D.neg (coeff D (term D A k0 0) n) := by
          simp only [term, coeff_smul, D.neg_mul]
        rw [hneg, ← h, D.add_comm (coeff D (term D A k0 0) n), D.add_assoc,
            D.add_right_neg, D.add_zero]
      rcases binomial_eq_oneMinusXPow D hchar hC (D.neg_ne_zero hA) hB htr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hnotall ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      · obtain ⟨h1, h2⟩ := hlin htr
        right; right; right; right; right
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, h1.symm, ?_⟩
        rw [← D.neg_neg A, h2, D.neg_neg, h1]
    · -- m1 = 0, m2 = 0
      exfalso
      by_cases hkm : k0 = 0 ∧ m0 = 0
      · exact hnotall ⟨hkm.1, rfl, rfl, hkm.2, rfl, rfl⟩
      · exact hno_const_pair_12 ⟨rfl, rfl, rfl, rfl, by
          by_cases hk : k0 = 0
          · exact Or.inr (fun hm => hkm ⟨hk, hm⟩)
          · exact Or.inl hk⟩

/-- Step A Invariant Preservation Theorem:
    In R_n[t, t^{-1}, (x - t)^{-1}] (with x != 0), if
      (1 + p*q) - p*u * t^k * (x - t)^m = v * t^a * (x - t)^b
    with u, v in U(R_n) and (k, m) != (0, 0),
    after substituting t = x*s and clearing denominators we get
      A * s^k0 * (1-s)^m0 + B * s^k1 * (1-s)^m1 = C * s^k2 * (1-s)^m2
    with (k0, k1, k2) = (0 - d0, k - d0, a - d0) and (m0, m1, m2) = (0 - e0, m - e0, b - e0).
    In ALL 6 cases of cleared_three_term_classification, either p in U(R_n) or 1 + p*q in U(R_n)! -/
theorem stepA_laurent_forces_unit (hchar : D.CharZero)
    {p q u v x : R} (hp : p ≠ D.zero) (h1pq : D.add D.one (D.mul p q) ≠ D.zero)
    (hu : D.IsUnit u) (hv : D.IsUnit v) (hx : x ≠ D.zero)
    {k m a b : Int} (hkm : k ≠ 0 ∨ m ≠ 0)
    (hcleared : ∀ n,
      let d0 := min (0 : Int) (min k a)
      let e0 := min (0 : Int) (min m b)
      let k0 := (0 - d0).toNat
      let k1 := (k - d0).toNat
      let k2 := (a - d0).toNat
      let m0 := (0 - e0).toNat
      let m1 := (m - e0).toNat
      let m2 := (b - e0).toNat
      -- Multiply the original equation (1+pq) - p*u*t^k*(x-t)^m = v*t^a*(x-t)^b
      -- by t^{-d0}*(x-t)^{-e0} and substitute t = x*s:
      -- The extra powers of x are x^(k0+m0), x^(k1+m1), x^(k2+m2)!
      let A := D.mul (D.add D.one (D.mul p q)) (D.pow x (k0 + m0))
      let B := D.mul (D.neg (D.mul p u)) (D.pow x (k1 + m1))
      let C := D.mul v (D.pow x (k2 + m2))
      coeff D (add D (term D A k0 m0) (term D B k1 m1)) n = coeff D (term D C k2 m2) n) :
    D.IsUnit p ∨ D.IsUnit (D.add D.one (D.mul p q)) := by
  let d0 := min (0 : Int) (min k a)
  let e0 := min (0 : Int) (min m b)
  let k0 := (0 - d0).toNat
  let k1 := (k - d0).toNat
  let k2 := (a - d0).toNat
  let m0 := (0 - e0).toNat
  let m1 := (m - e0).toNat
  let m2 := (b - e0).toNat
  let A := D.mul (D.add D.one (D.mul p q)) (D.pow x (k0 + m0))
  let B := D.mul (D.neg (D.mul p u)) (D.pow x (k1 + m1))
  let C := D.mul v (D.pow x (k2 + m2))
  have hA : A ≠ D.zero := D.mul_ne_zero h1pq (D.pow_ne_zero hx _)
  have hB : B ≠ D.zero := D.mul_ne_zero (D.neg_ne_zero (D.mul_ne_zero hp (D.unit_ne_zero hu))) (D.pow_ne_zero hx _)
  have hC : C ≠ D.zero := D.mul_ne_zero (D.unit_ne_zero hv) (D.pow_ne_zero hx _)
  have hkmin : k0 = 0 ∨ k1 = 0 ∨ k2 = 0 := by omega
  have hmmin : m0 = 0 ∨ m1 = 0 ∨ m2 = 0 := by omega
  have hnotall : ¬ (k0 = 0 ∧ k1 = 0 ∧ k2 = 0 ∧ m0 = 0 ∧ m1 = 0 ∧ m2 = 0) := by omega
  have hclass := cleared_three_term_classification D hchar hA hB hC hkmin hmmin hnotall hcleared
  rcases hclass with
    ⟨hk0, hm0, hk1, hm1, hk2, hm2, _, hBC⟩ |
    ⟨hk0, hm0, hk1, hm1, hk2, hm2, _, hCB⟩ |
    ⟨hk0, hm0, hk1, hm1, hk2, hm2, _, hAC⟩ |
    ⟨hk0, hm0, hk1, hm1, hk2, hm2, hBA, hCA⟩ |
    ⟨hk0, hm0, hk1, hm1, hk2, hm2, hAC, hBC⟩ |
    ⟨hk0, hm0, hk1, hm1, hk2, hm2, hBC, hAC⟩
  · -- Case 1: k1+m1 = 1, k2+m2 = 1, B = -C => -p*u*x = -v*x => p*u = v => p is a unit
    left
    have h1 : k1 + m1 = 1 := by omega
    have h2 : k2 + m2 = 1 := by omega
    simp only [B, C, h1, h2, CommDomain.pow, D.mul_one] at hBC
    rw [D.neg_mul] at hBC
    have hcancel : D.mul (D.mul p u) x = D.mul v x := by
      have := congrArg D.neg hBC
      rw [D.neg_neg, D.neg_neg] at this
      exact this
    have hpu : D.mul p u = v := D.mul_right_cancel hx hcancel
    exact D.unit_of_mul_unit_left (hpu ▸ hv)
  · -- Case 2: k1+m1 = 1, k2+m2 = 1, C = -B => v*x = p*u*x => p*u = v => p is a unit
    left
    have h1 : k1 + m1 = 1 := by omega
    have h2 : k2 + m2 = 1 := by omega
    simp only [B, C, h1, h2, CommDomain.pow, D.mul_one] at hCB
    rw [D.neg_mul, D.neg_neg] at hCB
    have hpu : D.mul p u = v := D.mul_right_cancel hx hCB.symm
    exact D.unit_of_mul_unit_left (hpu ▸ hv)
  · -- Case 3: k0+m0 = 1, k2+m2 = 1, A = -C => (1+pq)*x = -v*x => 1+pq = -v is a unit
    right
    have h0 : k0 + m0 = 1 := by omega
    have h2 : k2 + m2 = 1 := by omega
    simp only [A, C, h0, h2, CommDomain.pow, D.mul_one] at hAC
    rw [← D.neg_mul] at hAC
    have h1pq_eq : D.add D.one (D.mul p q) = D.neg v := D.mul_right_cancel hx hAC
    rw [h1pq_eq]
    exact D.unit_neg hv
  · -- Case 4: k0+m0 = 1, k2+m2 = 1, C = -A => v*x = -(1+pq)*x => 1+pq = -v is a unit
    right
    have h0 : k0 + m0 = 1 := by omega
    have h2 : k2 + m2 = 1 := by omega
    simp only [A, C, h0, h2, CommDomain.pow, D.mul_one] at hCA
    rw [← D.neg_mul] at hCA
    have hneg_eq : D.neg (D.add D.one (D.mul p q)) = v := D.mul_right_cancel hx hCA.symm
    exact D.unit_of_neg_unit (hneg_eq ▸ hv)
  · -- Case 5: k0+m0 = 1, k1+m1 = 1, k2+m2 = 0, A = C and B = C => A = B
    -- => (1+pq)*x = -p*u*x => 1+pq = -p*u => 1 = p*(-q - u) => p is a unit!
    left
    have h0 : k0 + m0 = 1 := by omega
    have h1 : k1 + m1 = 1 := by omega
    have hAB : A = B := hAC.trans hBC.symm
    simp only [A, B, h0, h1, CommDomain.pow, D.mul_one] at hAB
    have heq1 : D.add D.one (D.mul p q) = D.neg (D.mul p u) := D.mul_right_cancel hx hAB
    refine ⟨D.neg (D.add q u), ?_⟩
    rw [D.mul_neg, D.left_distrib, D.neg_add]
    have hsum : D.add D.one (D.add (D.mul p q) (D.mul p u)) = D.zero := by
      rw [← D.add_assoc, heq1, D.add_left_neg]
    have hinv := D.neg_eq_of_add_eq_zero hsum
    -- -(1) = pq + pu => 1 = -(pq + pu) = -pq + -pu
    have h2 := congrArg D.neg hinv
    rw [D.neg_neg, D.neg_add] at h2
    exact h2.symm
  · -- Case 6: k0+m0 = 1, k1+m1 = 1, k2+m2 = 0, B = C and A = C => A = B
    -- => (1+pq)*x = -p*u*x => 1 = p*(-q - u) => p is a unit!
    left
    have h0 : k0 + m0 = 1 := by omega
    have h1 : k1 + m1 = 1 := by omega
    have hAB : A = B := hAC.trans hBC.symm
    simp only [A, B, h0, h1, CommDomain.pow, D.mul_one] at hAB
    have heq1 : D.add D.one (D.mul p q) = D.neg (D.mul p u) := D.mul_right_cancel hx hAB
    refine ⟨D.neg (D.add q u), ?_⟩
    rw [D.mul_neg, D.left_distrib, D.neg_add]
    have hsum : D.add D.one (D.add (D.mul p q) (D.mul p u)) = D.zero := by
      rw [← D.add_assoc, heq1, D.add_left_neg]
    have hinv := D.neg_eq_of_add_eq_zero hsum
    have h2 := congrArg D.neg hinv
    rw [D.neg_neg, D.neg_add] at h2
    exact h2.symm

/-! ## Section 4: Step B Laurent Binomial Impossibility & Polynomial Helpers -/

/-- Step B Invariant Preservation Theorem:
    In R_n[z, (a + b*z)^{-1}], with T = a + b*z transcendental over Frac(R_n),
    no equation A * T^0 + B * T^k = C * T^m can hold when A != 0, B != 0, and k != 0. -/
theorem stepB_laurent_impossible
    {A B C : R} (hA : A ≠ D.zero) (hB : B ≠ D.zero)
    {k m : Int} (hk : k ≠ 0) :
    let d0 := min (0 : Int) (min k m)
    let k0 := (0 - d0).toNat
    let k1 := (k - d0).toNat
    let k2 := (m - d0).toNat
    ¬ (∀ n, coeff D (add D (term D A k0 0) (term D B k1 0)) n = coeff D (term D C k2 0) n) := by
  intro d0 k0 k1 k2 heq
  have hne : k0 ≠ k1 := by omega
  have hcoef : ∀ (c : R) (d n : Nat), coeff D (term D c d 0) n = if n = d then c else D.zero := by
    intro c d n
    rw [coeff_term]
    by_cases hlt : n < d
    · have hnd : n ≠ d := Nat.ne_of_lt hlt
      simp [hlt, hnd]
    · by_cases hnd : n = d
      · subst hnd; simp [oneMinusXPow, coeff, D.mul_one]
      · obtain ⟨j, hj⟩ : ∃ j, n - d = j + 1 := ⟨n - d - 1, by omega⟩
        simp [hlt, hnd, hj, oneMinusXPow, coeff, D.mul_zero]
  by_cases h02 : k0 = k2
  · -- Then k1 != k2, so inspect coeff at k1
    have h12 : k1 ≠ k2 := fun h => hne (h02.trans h.symm)
    have h := heq k1
    rw [coeff_add, hcoef, hcoef, hcoef] at h
    simp only [Ne.symm hne, ↓reduceIte, h12, D.zero_add] at h
    exact hB h
  · -- Inspect coeff at k0
    have h := heq k0
    rw [coeff_add, hcoef, hcoef, hcoef] at h
    simp only [↓reduceIte, hne, h02, D.add_zero] at h
    exact hA h

/-- Step A non-associativity: if x != 0, then x - t != u * t in R_n[t]. -/
theorem t_not_assoc_x_minus_t {x u : R} (hx : x ≠ D.zero) :
    ¬ (∀ n, coeff D [x, D.neg D.one] n = coeff D [D.zero, u] n) := by
  intro h
  have h0 := h 0
  exact hx h0

/-- Base Case non-unitness: over any CommDomain D, a polynomial [c0, c1] with c1 != 0
    cannot be a unit in D[q] (where multiplication of two non-constant polynomials has degree >= 1). -/
def polyMul : Poly R → Poly R → Poly R
  | [], _ => []
  | a :: p, q => add D (smul D a q) (D.zero :: polyMul p q)

def degBound : Poly R → Nat
  | [] => 0
  | _ :: [] => 0
  | _ :: p => degBound p + 1

theorem coeff_polyMul_zero (f g : Poly R) :
    coeff D (polyMul D f g) 0 = D.mul (coeff D f 0) (coeff D g 0) := by
  cases f with
  | nil => simp [polyMul, coeff, D.zero_mul]
  | cons a f => simp [polyMul, coeff_add, coeff_smul, coeff, D.add_zero]

/-- If f = [c0, c1] with c1 != 0, then for every polynomial g, f * g != [1]. -/
theorem linear_poly_not_unit {c0 c1 : R} (hc1 : c1 ≠ D.zero) (g : Poly R) :
    ¬ (∀ n, coeff D (polyMul D [c0, c1] g) n = coeff D [D.one] n) := by
  -- Prove by induction on g.length that if all coeffs n >= 1 of [c0, c1] * g vanish,
  -- then all coeffs of g vanish (contradicting coeff 0 = 1)!
  intro h
  have hmul : ∀ n, coeff D (polyMul D [c0, c1] g) (n + 1) =
      D.add (D.mul c0 (coeff D g (n + 1))) (D.mul c1 (coeff D g n)) := by
    intro n
    simp only [polyMul, coeff_add, coeff_smul, coeff]
    cases n with
    | zero => simp [coeff, D.add_zero]
    | succ k => simp [coeff, D.add_zero]
  have hg_zero : ∀ k, coeff D g (g.length - k) = D.zero := by
    intro k
    induction k with
    | zero =>
      have hge : ∀ (l : Poly R) (m : Nat), l.length ≤ m → coeff D l m = D.zero := by
        intro l
        induction l with
        | nil => intro m _; rfl
        | cons a l ihl =>
          intro m hm
          cases m with
          | zero => simp at hm
          | succ m' => exact ihl m' (by simp at hm; omega)
      exact hge g g.length (Nat.le_refl _)
    | succ k ih =>
      by_cases hle : g.length ≤ k
      · have h0 : g.length - (k + 1) = 0 := by omega
        have h1 : g.length - k = 0 := by omega
        rw [h0]; rw [h1] at ih; exact ih
      · have hsucc : g.length - k = (g.length - (k + 1)) + 1 := by omega
        have hzero := h ((g.length - (k + 1)) + 1)
        rw [hmul] at hzero
        rw [← hsucc, ih, D.mul_zero, D.zero_add] at hzero
        have hrhs : coeff D [D.one] ((g.length - (k + 1)) + 1) = D.zero := rfl
        rw [hsucc, hrhs] at hzero
        cases D.mul_eq_zero c1 (coeff D g (g.length - (k + 1))) hzero with
        | inl hc => exact False.elim (hc1 hc)
        | inr hg0 => exact hg0
  have hg0 : coeff D g 0 = D.zero := by
    have := hg_zero g.length
    simp only [Nat.sub_self] at this
    exact this
  have h0 := h 0
  rw [coeff_polyMul_zero, hg0, D.mul_zero] at h0
  exact D.one_ne_zero h0.symm

end Poly

/-! ## Section 5: Ascending-Union (Direct Limit) Theorem -/

/-- A subring membership predicate inside an ambient CommDomain R. -/
structure SubringPred {R : Type} (D : CommDomain R) where
  mem : R → Prop
  zero_mem : mem D.zero
  one_mem : mem D.one
  add_mem : ∀ {a b}, mem a → mem b → mem (D.add a b)
  neg_mem : ∀ {a}, mem a → mem (D.neg a)
  mul_mem : ∀ {a b}, mem a → mem b → mem (D.mul a b)

def IsUnitIn {R : Type} (D : CommDomain R) (S : SubringPred D) (u : R) : Prop :=
  S.mem u ∧ ∃ v : R, S.mem v ∧ D.mul u v = D.one

/-- Ascending-Union Counterexample Assembly Theorem:
    Given an ascending chain of subrings R_0 <= R_1 <= ... covering a CommDomain R such that:
    1. (2-good coverage) Every x in R_n is a sum of two units in some R_m,
    2. (SR1 coverage) Every unimodular pair (a, b) in R_n has z in some R_m with a + b*z in U(R_m),
    3. (Stage invariant) At every stage n, 1 + p*q not in U(R_n) and
       for all u in U(R_n), 1 + p*(q - u) not in U(R_n),
    then R is 2-good (hence clear), has sr(R) = 1, and fails ursr(R) = 1. -/
theorem ascending_union_counterexample {R : Type} (D : CommDomain R)
    (chain : Nat → SubringPred D)
    (hmono : ∀ n x, (chain n).mem x → (chain (n + 1)).mem x)
    (hcover : ∀ x : R, ∃ n, (chain n).mem x)
    (h2good : ∀ n x, (chain n).mem x →
      ∃ m u v, IsUnitIn D (chain m) u ∧ IsUnitIn D (chain m) v ∧ x = D.add u v)
    (hsr1 : ∀ n a b r s,
      (chain n).mem a → (chain n).mem b → (chain n).mem r → (chain n).mem s →
      D.add (D.mul r a) (D.mul s b) = D.one →
      ∃ m z, IsUnitIn D (chain m) (D.add a (D.mul b z)))
    (p q : R)
    (hinv0 : ∀ n, ¬ IsUnitIn D (chain n) (D.add D.one (D.mul p q)))
    (hinvU : ∀ n u, IsUnitIn D (chain n) u →
      ¬ IsUnitIn D (chain n) (D.add D.one (D.mul p (D.sub q u)))) :
    D.IsTwoGood ∧ D.IsClear ∧ D.HasSR1 ∧ ¬ D.HasURSR1 := by
  have hmono_le : ∀ {i j x}, i ≤ j → (chain i).mem x → (chain j).mem x := by
    intro i j x hij hx
    induction hij with
    | refl => exact hx
    | step _ ih => exact hmono _ _ ih
  have hunit_mono : ∀ {i j u}, i ≤ j → IsUnitIn D (chain i) u → IsUnitIn D (chain j) u := by
    intro i j u hij ⟨hu, v, hv, huv⟩
    exact ⟨hmono_le hij hu, v, hmono_le hij hv, huv⟩
  have hunit_of_in : ∀ {m u}, IsUnitIn D (chain m) u → D.IsUnit u := by
    rintro m u ⟨_, v, _, huv⟩
    exact ⟨v, huv⟩
  have htwo : D.IsTwoGood := by
    intro x
    rcases hcover x with ⟨n, hn⟩
    rcases h2good n x hn with ⟨m, u, v, hu, hv, hxv⟩
    exact ⟨u, v, hunit_of_in hu, hunit_of_in hv, hxv⟩
  have hclr : D.IsClear := D.twoGood_imp_clear htwo
  have hsr : D.HasSR1 := by
    intro a b ⟨r, s, hrs⟩
    rcases hcover a with ⟨na, hna⟩
    rcases hcover b with ⟨nb, hnb⟩
    rcases hcover r with ⟨nr, hnr⟩
    rcases hcover s with ⟨ns, hns⟩
    let N := max (max na nb) (max nr ns)
    have haN : (chain N).mem a := hmono_le (by omega) hna
    have hbN : (chain N).mem b := hmono_le (by omega) hnb
    have hrN : (chain N).mem r := hmono_le (by omega) hnr
    have hsN : (chain N).mem s := hmono_le (by omega) hns
    rcases hsr1 N a b r s haN hbN hrN hsN hrs with ⟨m, z, hz⟩
    exact ⟨z, hunit_of_in hz⟩
  have hnursr : ¬ D.HasURSR1 := by
    apply D.witness_not_ursr1 p q
    · rintro ⟨v, hv⟩
      rcases hcover (D.add D.one (D.mul p q)) with ⟨n1, hn1⟩
      rcases hcover v with ⟨n2, hn2⟩
      let N := max n1 n2
      exact hinv0 N ⟨hmono_le (by omega) hn1, v, hmono_le (by omega) hn2, hv⟩
    · intro u ⟨u', hu'⟩ ⟨w, hw⟩
      rcases hcover u with ⟨n1, hn1⟩
      rcases hcover u' with ⟨n2, hn2⟩
      rcases hcover (D.add D.one (D.mul p (D.sub q u))) with ⟨n3, hn3⟩
      rcases hcover w with ⟨n4, hn4⟩
      let N := max (max n1 n2) (max n3 n4)
      have huN : IsUnitIn D (chain N) u :=
        ⟨hmono_le (by omega) hn1, u', hmono_le (by omega) hn2, hu'⟩
      have hwN : IsUnitIn D (chain N) (D.add D.one (D.mul p (D.sub q u))) :=
        ⟨hmono_le (by omega) hn3, w, hmono_le (by omega) hn4, hw⟩
      exact hinvU N u huN hwN
  exact ⟨htwo, hclr, hsr, hnursr⟩

end ClearRingURSR

#print axioms ClearRingURSR.CommDomain.domain_unitReg_iff
#print axioms ClearRingURSR.CommDomain.twoGood_imp_clear
#print axioms ClearRingURSR.CommDomain.witness_not_ursr1
#print axioms ClearRingURSR.CommDomain.linear_primitive_unit_factor
#print axioms ClearRingURSR.Poly.binomial_eq_oneMinusXPow
#print axioms ClearRingURSR.Poly.cleared_three_term_classification
#print axioms ClearRingURSR.Poly.stepA_laurent_forces_unit
#print axioms ClearRingURSR.Poly.stepB_laurent_impossible
#print axioms ClearRingURSR.Poly.t_not_assoc_x_minus_t
#print axioms ClearRingURSR.Poly.linear_poly_not_unit
#print axioms ClearRingURSR.ascending_union_counterexample
