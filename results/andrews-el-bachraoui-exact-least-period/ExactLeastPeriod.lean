/-
  Exact Least Period of the Two-Color Partition Function G_k(q)
  (Complete Unconditional Resolution of Remark 1 of Andrews and El Bachraoui,
   arXiv:2612.08279v1, December 2026)

  Pure Lean 4 core formalization (zero Mathlib, zero sorry, strictly standard axioms).
-/

set_option linter.unusedVariables false

namespace ExactLeastPeriod

/-! ### Part 1: Abstract Fields, Characteristic Zero, and Exact Rationals Q -/

class KField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc_raw : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm_raw : ∀ a b : K, add a b = add b a
  zero_add_raw : ∀ a : K, add zero a = a
  add_left_neg_raw : ∀ a : K, add (neg a) a = zero
  mul_assoc_raw : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm_raw : ∀ a b : K, mul a b = mul b a
  one_mul_raw : ∀ a : K, mul one a = a
  left_distrib_raw : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero_raw : one ≠ zero
  mul_inv_cancel_raw : ∀ a : K, a ≠ zero → mul a (inv a) = one
  inv_zero_raw : inv zero = zero

instance {K : Type} [KField K] : Zero K := ⟨KField.zero⟩
instance {K : Type} [KField K] : One K := ⟨KField.one⟩
instance {K : Type} [KField K] : Add K := ⟨KField.add⟩
instance {K : Type} [KField K] : Neg K := ⟨KField.neg⟩
instance {K : Type} [KField K] : Sub K := ⟨fun a b => KField.add a (KField.neg b)⟩
instance {K : Type} [KField K] : Mul K := ⟨KField.mul⟩
instance {K : Type} [KField K] : Div K := ⟨fun a b => KField.mul a (KField.inv b)⟩

namespace KField

variable {K : Type} [KField K]

theorem add_assoc (a b c : K) : (a + b) + c = a + (b + c) := KField.add_assoc_raw a b c
theorem add_comm (a b : K) : a + b = b + a := KField.add_comm_raw a b
theorem zero_add (a : K) : 0 + a = a := KField.zero_add_raw a
theorem add_left_neg (a : K) : (-a) + a = 0 := KField.add_left_neg_raw a
theorem mul_assoc (a b c : K) : (a * b) * c = a * (b * c) := KField.mul_assoc_raw a b c
theorem mul_comm (a b : K) : a * b = b * a := KField.mul_comm_raw a b
theorem one_mul (a : K) : 1 * a = a := KField.one_mul_raw a
theorem left_distrib (a b c : K) : a * (b + c) = a * b + a * c := KField.left_distrib_raw a b c
theorem one_ne_zero : (1 : K) ≠ 0 := KField.one_ne_zero_raw
theorem mul_inv_cancel {a : K} (ha : a ≠ 0) : a * KField.inv a = 1 := KField.mul_inv_cancel_raw a ha
theorem inv_zero : KField.inv (0 : K) = 0 := KField.inv_zero_raw

def ofNat : Nat → K
  | 0 => 0
  | n + 1 => ofNat n + 1

def ofInt : Int → K
  | Int.ofNat n => ofNat n
  | Int.negSucc n => -(ofNat (n + 1))

def npow (a : K) : Nat → K
  | 0 => 1
  | n + 1 => npow a n * a

instance : Pow K Nat := ⟨npow⟩

theorem add_zero (a : K) : a + 0 = a := by rw [add_comm, zero_add]
theorem add_right_neg (a : K) : a + (-a) = 0 := by rw [add_comm, add_left_neg]
theorem sub_self (a : K) : a - a = 0 := add_right_neg a
theorem mul_one (a : K) : a * 1 = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg ((-a) + ·) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  apply add_left_cancel (a := a)
  rw [add_right_neg, h]

theorem neg_zero : -(0 : K) = 0 := neg_eq_of_add_eq_zero (zero_add 0)
theorem neg_neg (a : K) : -(-a) = a := neg_eq_of_add_eq_zero (add_left_neg a)

theorem neg_add (a b : K) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
      = (a + (-a)) + (b + (-b)) := by
          rw [add_assoc, ← add_assoc b, add_comm b (-a), add_assoc (-a), ← add_assoc]
    _ = 0 + 0 := by rw [add_right_neg, add_right_neg]
    _ = 0 := zero_add 0

theorem mul_zero (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  symm; apply neg_eq_of_add_eq_zero; rw [← left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by rw [mul_comm, mul_neg, mul_comm]
theorem neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by rw [neg_mul, mul_neg, neg_neg]
theorem sub_eq_add_neg (a b : K) : a - b = a + (-b) := rfl
theorem sub_zero (a : K) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero, add_zero]
theorem zero_sub (a : K) : 0 - a = -a := by rw [sub_eq_add_neg, zero_add]

theorem sub_eq_zero {a b : K} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : a - b + b = 0 + b := congrArg (· + b) h
    rw [sub_eq_add_neg, add_assoc, add_left_neg, add_zero, zero_add] at h1
    exact h1
  · intro h; rw [h, sub_self]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem inv_mul_cancel {a : K} (ha : a ≠ 0) : KField.inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

theorem mul_eq_zero {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    calc b = 1 * b := (one_mul b).symm
      _ = (KField.inv a * a) * b := by rw [inv_mul_cancel ha]
      _ = KField.inv a * (a * b) := mul_assoc _ _ _
      _ = KField.inv a * 0 := by rw [h]
      _ = 0 := mul_zero _

theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h; cases mul_eq_zero h with | inl h1 => exact ha h1 | inr h2 => exact hb h2

theorem inv_ne_zero {a : K} (ha : a ≠ 0) : KField.inv a ≠ 0 := by
  intro h; have h1 := mul_inv_cancel ha; rw [h, mul_zero] at h1; exact one_ne_zero h1.symm

theorem div_def (a b : K) : a / b = a * KField.inv b := rfl

theorem div_mul_cancel {a b : K} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_def, mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : K} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [div_def, mul_assoc, mul_inv_cancel hb, mul_one]

theorem div_self {a : K} (ha : a ≠ 0) : a / a = 1 := mul_inv_cancel ha

theorem div_one (a : K) : a / 1 = a := by
  rw [div_def]
  have h : KField.inv (1 : K) = 1 := by
    have h1 := mul_inv_cancel (one_ne_zero (K := K)); rw [one_mul] at h1; exact h1
  rw [h, mul_one]

theorem zero_div (a : K) : (0 : K) / a = 0 := zero_mul _
theorem div_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 :=
  mul_ne_zero ha (inv_ne_zero hb)

theorem div_eq_iff {a b c : K} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  constructor
  · intro h; rw [← h, div_mul_cancel hb]
  · intro h; rw [h, mul_div_cancel hb]

theorem mul_div_mul {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  symm; rw [div_eq_iff (mul_ne_zero hb hd)]; symm
  calc ((a / b) * (c / d)) * (b * d)
      = ((a / b) * b) * ((c / d) * d) := by
          rw [mul_assoc, ← mul_assoc (c / d), mul_comm (c / d) b, mul_assoc b, ← mul_assoc]
    _ = a * c := by rw [div_mul_cancel hb, div_mul_cancel hd]

theorem add_div (a b c : K) : (a + b) / c = a / c + b / c := right_distrib a b (KField.inv c)
theorem mul_div_assoc (a b c : K) : a * (b / c) = (a * b) / c := (mul_assoc a b (KField.inv c)).symm
theorem neg_div (a b : K) : (-a) / b = -(a / b) := neg_mul a (KField.inv b)

theorem pow_zero (a : K) : a ^ 0 = 1 := rfl
theorem pow_succ (a : K) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl
theorem pow_one (a : K) : a ^ 1 = a := one_mul a

theorem pow_add (a : K) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, pow_succ, ih, pow_succ, mul_assoc]

theorem pow_mul (a : K) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ n ih => rw [Nat.mul_succ, pow_add, ih, pow_succ]

theorem mul_pow (a b : K) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
  | succ n ih =>
      rw [pow_succ, ih, pow_succ, pow_succ]
      rw [mul_assoc, ← mul_assoc (b ^ n), mul_comm (b ^ n) a, mul_assoc a, ← mul_assoc]

theorem one_pow (n : Nat) : (1 : K) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, mul_one]

theorem pow_ne_zero {a : K} (ha : a ≠ 0) (n : Nat) : a ^ n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih => exact mul_ne_zero ih ha

theorem ofNat_zero : (ofNat 0 : K) = 0 := rfl
theorem ofNat_one : (ofNat 1 : K) = 1 := zero_add 1

theorem ofNat_add (m n : Nat) : (ofNat (m + n) : K) = ofNat m + ofNat n := by
  induction n with
  | zero => rw [Nat.add_zero]; exact (add_zero _).symm
  | succ n ih => rw [Nat.add_succ, ofNat, ih, ofNat, add_assoc]

theorem ofNat_mul (m n : Nat) : (ofNat (m * n) : K) = ofNat m * ofNat n := by
  induction n with
  | zero => rw [Nat.mul_zero]; exact (mul_zero _).symm
  | succ n ih => rw [Nat.mul_succ, ofNat_add, ih, ofNat, left_distrib, mul_one]

theorem ofInt_zero : (ofInt 0 : K) = 0 := rfl
theorem ofInt_one : (ofInt 1 : K) = 1 := zero_add 1

theorem ofInt_add (a b : Int) : (ofInt (a + b) : K) = ofInt a + ofInt b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_add m n
    | negSucc n =>
      show ofInt (Int.subNatNat m (n + 1)) = ofNat m + -(ofNat (n + 1))
      by_cases h : n + 1 ≤ m
      · have hsub : Int.subNatNat m (n + 1) = Int.ofNat (m - (n + 1)) := by
          unfold Int.subNatNat
          have : (n + 1) - m = 0 := Nat.sub_eq_zero_of_le h
          rw [this]
        rw [hsub]
        show (ofNat (m - (n + 1)) : K) = ofNat m + -(ofNat (n + 1))
        apply add_right_cancel (c := ofNat (n + 1))
        rw [← ofNat_add, Nat.sub_add_cancel h, add_assoc, add_left_neg, add_zero]
      · have hsub : Int.subNatNat m (n + 1) = Int.negSucc (n - m) := by
          unfold Int.subNatNat
          have hpos : (n + 1) - m = (n - m) + 1 := by omega
          rw [hpos]
        rw [hsub]
        show -(ofNat ((n - m) + 1) : K) = ofNat m + -(ofNat (n + 1))
        apply add_right_cancel (c := ofNat (n + 1))
        rw [add_assoc, add_left_neg, add_zero]
        apply add_left_cancel (a := ofNat ((n - m) + 1))
        rw [← add_assoc, add_right_neg, zero_add, ← ofNat_add]
        have : (n - m) + 1 + m = n + 1 := by omega
        rw [this]
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [Int.add_comm, add_comm]
      show ofInt (Int.subNatNat n (m + 1)) = ofNat n + -(ofNat (m + 1))
      by_cases h : m + 1 ≤ n
      · have hsub : Int.subNatNat n (m + 1) = Int.ofNat (n - (m + 1)) := by
          unfold Int.subNatNat
          have : (m + 1) - n = 0 := Nat.sub_eq_zero_of_le h
          rw [this]
        rw [hsub]
        show (ofNat (n - (m + 1)) : K) = ofNat n + -(ofNat (m + 1))
        apply add_right_cancel (c := ofNat (m + 1))
        rw [← ofNat_add, Nat.sub_add_cancel h, add_assoc, add_left_neg, add_zero]
      · have hsub : Int.subNatNat n (m + 1) = Int.negSucc (m - n) := by
          unfold Int.subNatNat
          have hpos : (m + 1) - n = (m - n) + 1 := by omega
          rw [hpos]
        rw [hsub]
        show -(ofNat ((m - n) + 1) : K) = ofNat n + -(ofNat (m + 1))
        apply add_right_cancel (c := ofNat (m + 1))
        rw [add_assoc, add_left_neg, add_zero]
        apply add_left_cancel (a := ofNat ((m - n) + 1))
        rw [← add_assoc, add_right_neg, zero_add, ← ofNat_add]
        have : (m - n) + 1 + n = m + 1 := by omega
        rw [this]
    | negSucc n =>
      show -(ofNat ((m + n + 1) + 1) : K) = -(ofNat (m + 1)) + -(ofNat (n + 1))
      rw [← neg_add, ← ofNat_add]
      have : (m + n + 1) + 1 = (m + 1) + (n + 1) := by omega
      rw [this]

theorem ofInt_neg (a : Int) : (ofInt (-a) : K) = -(ofInt a) := by
  symm; apply neg_eq_of_add_eq_zero; rw [← ofInt_add, Int.add_right_neg]; rfl

theorem ofInt_mul (a b : Int) : (ofInt (a * b) : K) = ofInt a * ofInt b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_mul m n
    | negSucc n =>
      have h : (Int.ofNat m) * (Int.negSucc n) = -(Int.ofNat (m * (n + 1))) := by
        change (m : Int) * -((n + 1 : Nat) : Int) = -((m * (n + 1) : Nat) : Int)
        rw [Int.mul_neg, Int.natCast_mul]
      rw [h, ofInt_neg]
      show -(ofNat (m * (n + 1)) : K) = ofNat m * -(ofNat (n + 1))
      rw [ofNat_mul, mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : (Int.negSucc m) * (Int.ofNat n) = -(Int.ofNat ((m + 1) * n)) := by
        change -((m + 1 : Nat) : Int) * (n : Int) = -(((m + 1) * n : Nat) : Int)
        rw [Int.neg_mul, Int.natCast_mul]
      rw [h, ofInt_neg]
      show -(ofNat ((m + 1) * n) : K) = -(ofNat (m + 1)) * ofNat n
      rw [ofNat_mul, neg_mul]
    | negSucc n =>
      have h : (Int.negSucc m) * (Int.negSucc n) = Int.ofNat ((m + 1) * (n + 1)) := by
        change -((m + 1 : Nat) : Int) * -((n + 1 : Nat) : Int) = (((m + 1) * (n + 1) : Nat) : Int)
        rw [Int.neg_mul_neg, Int.natCast_mul]
      rw [h]
      show (ofNat ((m + 1) * (n + 1)) : K) = -(ofNat (m + 1)) * -(ofNat (n + 1))
      rw [ofNat_mul, neg_mul_neg]

end KField

class CharZeroField (K : Type) extends KField K where
  ofNat_ne_zero : ∀ n : Nat, n ≠ 0 → (KField.ofNat n : K) ≠ 0

theorem CharZeroField.ofInt_ne_zero {K : Type} [CharZeroField K] {z : Int} (hz : z ≠ 0) :
    (KField.ofInt z : K) ≠ 0 := by
  cases z with
  | ofNat n =>
    have hn : n ≠ 0 := by intro h; subst h; exact hz rfl
    exact CharZeroField.ofNat_ne_zero n hn
  | negSucc n =>
    intro h
    change -(KField.ofNat (n + 1) : K) = 0 at h
    have h1 : (KField.ofNat (n + 1) : K) = 0 := by
      have := congrArg (- ·) h
      rw [KField.neg_neg, KField.neg_zero] at this
      exact this
    exact CharZeroField.ofNat_ne_zero (n + 1) (Nat.succ_ne_zero n) h1

/-! ### Exact Rational Numbers Q (Quotient Construction) -/

structure QRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

def QRaw.equiv (a b : QRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem QRaw.equiv_refl (a : QRaw) : QRaw.equiv a a := rfl
theorem QRaw.equiv_symm {a b : QRaw} (h : QRaw.equiv a b) : QRaw.equiv b a := h.symm

theorem QRaw.equiv_trans {a b c : QRaw} (h1 : QRaw.equiv a b) (h2 : QRaw.equiv b c) :
    QRaw.equiv a c := by
  unfold QRaw.equiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have h3 : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb h3

instance QSetoid : Setoid QRaw where
  r := QRaw.equiv
  iseqv := ⟨QRaw.equiv_refl, QRaw.equiv_symm, QRaw.equiv_trans⟩

def Q : Type := Quotient QSetoid

namespace Q

def mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk QSetoid ⟨n, d, hd⟩
def ofInt (z : Int) : Q := mk z 1 (Nat.zero_lt_one)
def ofNat (n : Nat) : Q := ofInt (Int.ofNat n)

def addRaw (a b : QRaw) : QRaw :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def negRaw (a : QRaw) : QRaw := ⟨-a.num, a.den, a.den_pos⟩

def mulRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def invRaw (a : QRaw) : QRaw :=
  if h : a.num = 0 then ⟨0, 1, Nat.zero_lt_one⟩
  else if a.num > 0 then ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩

theorem addRaw_equiv {a1 a2 b1 b2 : QRaw} (ha : QRaw.equiv a1 a2) (hb : QRaw.equiv b1 b2) :
    QRaw.equiv (addRaw a1 b1) (addRaw a2 b2) := by
  unfold QRaw.equiv addRaw at *
  simp only [Int.natCast_mul]
  have h1 : a1.num * ↑b1.den * (↑a2.den * ↑b2.den) = a2.num * ↑b2.den * (↑a1.den * ↑b1.den) := by
    calc a1.num * ↑b1.den * (↑a2.den * ↑b2.den)
        = (a1.num * ↑a2.den) * (↑b1.den * ↑b2.den) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (↑b1.den), Int.mul_comm (↑b1.den) (↑a2.den),
                Int.mul_assoc (↑a2.den), ← Int.mul_assoc]
      _ = (a2.num * ↑a1.den) * (↑b1.den * ↑b2.den) := by rw [ha]
      _ = a2.num * ↑b2.den * (↑a1.den * ↑b1.den) := by
            rw [Int.mul_assoc, Int.mul_comm (↑a1.den) (↑b1.den * ↑b2.den),
                Int.mul_comm (↑b1.den) (↑b2.den), Int.mul_assoc (↑b2.den),
                Int.mul_comm (↑b1.den) (↑a1.den), ← Int.mul_assoc]
  have h2 : b1.num * ↑a1.den * (↑a2.den * ↑b2.den) = b2.num * ↑a2.den * (↑a1.den * ↑b1.den) := by
    calc b1.num * ↑a1.den * (↑a2.den * ↑b2.den)
        = (b1.num * ↑b2.den) * (↑a1.den * ↑a2.den) := by
            rw [Int.mul_assoc, Int.mul_comm (↑a2.den) (↑b2.den), ← Int.mul_assoc (↑a1.den),
                Int.mul_comm (↑a1.den) (↑b2.den), Int.mul_assoc (↑b2.den), ← Int.mul_assoc]
      _ = (b2.num * ↑b1.den) * (↑a1.den * ↑a2.den) := by rw [hb]
      _ = b2.num * ↑a2.den * (↑a1.den * ↑b1.den) := by
            rw [Int.mul_assoc, Int.mul_comm (↑a1.den) (↑a2.den), ← Int.mul_assoc (↑b1.den),
                Int.mul_comm (↑b1.den) (↑a2.den), Int.mul_assoc (↑a2.den),
                Int.mul_comm (↑b1.den) (↑a1.den), ← Int.mul_assoc]
  rw [Int.add_mul, Int.add_mul, h1, h2]

theorem negRaw_equiv {a1 a2 : QRaw} (ha : QRaw.equiv a1 a2) :
    QRaw.equiv (negRaw a1) (negRaw a2) := by
  unfold QRaw.equiv negRaw at *; rw [Int.neg_mul, Int.neg_mul, ha]

theorem mulRaw_equiv {a1 a2 b1 b2 : QRaw} (ha : QRaw.equiv a1 a2) (hb : QRaw.equiv b1 b2) :
    QRaw.equiv (mulRaw a1 b1) (mulRaw a2 b2) := by
  unfold QRaw.equiv mulRaw at *
  simp only [Int.natCast_mul]
  calc a1.num * b1.num * (↑a2.den * ↑b2.den)
      = (a1.num * ↑a2.den) * (b1.num * ↑b2.den) := by
          rw [Int.mul_assoc, ← Int.mul_assoc b1.num, Int.mul_comm b1.num (↑a2.den),
              Int.mul_assoc (↑a2.den), ← Int.mul_assoc]
    _ = (a2.num * ↑a1.den) * (b2.num * ↑b1.den) := by rw [ha, hb]
    _ = a2.num * b2.num * (↑a1.den * ↑b1.den) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (↑a1.den), Int.mul_comm (↑a1.den) b2.num,
              Int.mul_assoc b2.num, ← Int.mul_assoc]

theorem invRaw_mul_self {a : QRaw} (ha : a.num ≠ 0) :
    QRaw.equiv (mulRaw a (invRaw a)) ⟨1, 1, Nat.zero_lt_one⟩ := by
  unfold invRaw
  simp only [ha, dite_false]
  split
  · rename_i hpos
    unfold QRaw.equiv mulRaw
    have habs : (a.num.natAbs : Int) = a.num := by omega
    simp [habs, Int.mul_comm]
  · rename_i hneg
    unfold QRaw.equiv mulRaw
    have habs : (a.num.natAbs : Int) = -a.num := by omega
    simp [habs, Int.mul_neg, Int.mul_comm]

theorem invRaw_equiv {a1 a2 : QRaw} (ha : QRaw.equiv a1 a2) :
    QRaw.equiv (invRaw a1) (invRaw a2) := by
  by_cases h1 : a1.num = 0
  · have h2 : a2.num = 0 := by
      unfold QRaw.equiv at ha; rw [h1, Int.zero_mul] at ha
      have hd1 : (a1.den : Int) ≠ 0 := by have := a1.den_pos; omega
      exact (Int.mul_eq_zero.mp ha.symm).resolve_right hd1
    unfold invRaw; simp [h1, h2]; exact QRaw.equiv_refl _
  · have h2 : a2.num ≠ 0 := by
      intro hz; unfold QRaw.equiv at ha; rw [hz, Int.zero_mul] at ha
      have hd2 : (a2.den : Int) ≠ 0 := by have := a2.den_pos; omega
      exact h1 ((Int.mul_eq_zero.mp ha).resolve_right hd2)
    have hm1 := invRaw_mul_self h1
    have hm2 := invRaw_mul_self h2
    have hmul : QRaw.equiv (mulRaw a1 (invRaw a1)) (mulRaw a1 (invRaw a2)) :=
      QRaw.equiv_trans hm1 (QRaw.equiv_symm (QRaw.equiv_trans (mulRaw_equiv ha (QRaw.equiv_refl _)) hm2))
    unfold QRaw.equiv mulRaw at hmul
    simp only [Int.natCast_mul] at hmul
    unfold QRaw.equiv
    have hd1 : (a1.den : Int) ≠ 0 := by have := a1.den_pos; omega
    have hmul' : (a1.num * ↑a1.den) * ((invRaw a1).num * ↑(invRaw a2).den) =
                 (a1.num * ↑a1.den) * ((invRaw a2).num * ↑(invRaw a1).den) := by
      calc (a1.num * ↑a1.den) * ((invRaw a1).num * ↑(invRaw a2).den)
          = a1.num * (invRaw a1).num * (↑a1.den * ↑(invRaw a2).den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc (↑a1.den), Int.mul_comm (↑a1.den) (invRaw a1).num,
                  Int.mul_assoc (invRaw a1).num, ← Int.mul_assoc]
        _ = a1.num * (invRaw a2).num * (↑a1.den * ↑(invRaw a1).den) := hmul
        _ = (a1.num * ↑a1.den) * ((invRaw a2).num * ↑(invRaw a1).den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc (invRaw a2).num, Int.mul_comm (invRaw a2).num (↑a1.den),
                  Int.mul_assoc (↑a1.den), ← Int.mul_assoc]
    have hne : a1.num * (a1.den : Int) ≠ 0 := by
      intro hz; cases Int.mul_eq_zero.mp hz with | inl hh => exact h1 hh | inr hh => exact hd1 hh
    exact Int.eq_of_mul_eq_mul_left hne hmul'

def add : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk QSetoid (addRaw a b))
  (fun _ _ _ _ ha hb => Quotient.sound (addRaw_equiv ha hb))

def neg : Q → Q := Quotient.lift (fun a => Quotient.mk QSetoid (negRaw a))
  (fun _ _ ha => Quotient.sound (negRaw_equiv ha))

def mul : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk QSetoid (mulRaw a b))
  (fun _ _ _ _ ha hb => Quotient.sound (mulRaw_equiv ha hb))

def inv : Q → Q := Quotient.lift (fun a => Quotient.mk QSetoid (invRaw a))
  (fun _ _ ha => Quotient.sound (invRaw_equiv ha))

instance : KField Q where
  zero := ofInt 0
  one := ofInt 1
  add := add
  neg := neg
  mul := mul
  inv := inv
  add_assoc_raw := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
    change QRaw.equiv (addRaw (addRaw x y) z) (addRaw x (addRaw y z))
    unfold QRaw.equiv addRaw
    simp only [Int.natCast_mul, Int.add_mul]
    have h1 : x.num * ↑y.den * ↑z.den * (↑x.den * (↑y.den * ↑z.den)) =
              x.num * (↑y.den * ↑z.den) * (↑x.den * ↑y.den * ↑z.den) := by
      rw [Int.mul_assoc x.num, Int.mul_assoc (↑x.den)]
    have h2 : y.num * ↑x.den * ↑z.den * (↑x.den * (↑y.den * ↑z.den)) =
              y.num * ↑z.den * ↑x.den * (↑x.den * ↑y.den * ↑z.den) := by
      rw [Int.mul_assoc y.num, Int.mul_comm (↑x.den) (↑z.den), ← Int.mul_assoc y.num, Int.mul_assoc (↑x.den)]
    have h3 : z.num * (↑x.den * ↑y.den) * (↑x.den * (↑y.den * ↑z.den)) =
              z.num * ↑y.den * ↑x.den * (↑x.den * ↑y.den * ↑z.den) := by
      rw [Int.mul_comm (↑x.den) (↑y.den), ← Int.mul_assoc z.num]
      congr 1
      rw [← Int.mul_assoc, Int.mul_comm (↑x.den) (↑y.den)]
    rw [h1, h2, h3, Int.add_assoc]
  add_comm_raw := by
    intro a b
    refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
    change QRaw.equiv (addRaw x y) (addRaw y x)
    unfold QRaw.equiv addRaw
    simp only [Int.natCast_mul]
    rw [Int.add_comm (x.num * ↑y.den), Int.mul_comm (↑x.den) (↑y.den)]
  zero_add_raw := by
    intro a
    refine Quotient.inductionOn a fun x => Quotient.sound ?_
    change QRaw.equiv (addRaw ⟨0, 1, Nat.zero_lt_one⟩ x) x
    unfold QRaw.equiv addRaw
    simp
  add_left_neg_raw := by
    intro a
    refine Quotient.inductionOn a fun x => Quotient.sound ?_
    change QRaw.equiv (addRaw (negRaw x) x) ⟨0, 1, Nat.zero_lt_one⟩
    unfold QRaw.equiv addRaw negRaw
    simp [Int.neg_mul, Int.add_left_neg]
  mul_assoc_raw := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
    change QRaw.equiv (mulRaw (mulRaw x y) z) (mulRaw x (mulRaw y z))
    unfold QRaw.equiv mulRaw
    simp only [Int.natCast_mul, Int.mul_assoc]
  mul_comm_raw := by
    intro a b
    refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
    change QRaw.equiv (mulRaw x y) (mulRaw y x)
    unfold QRaw.equiv mulRaw
    simp only [Int.natCast_mul]
    rw [Int.mul_comm x.num y.num, Int.mul_comm (↑x.den) (↑y.den)]
  one_mul_raw := by
    intro a
    refine Quotient.inductionOn a fun x => Quotient.sound ?_
    change QRaw.equiv (mulRaw ⟨1, 1, Nat.zero_lt_one⟩ x) x
    unfold QRaw.equiv mulRaw
    simp
  left_distrib_raw := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
    change QRaw.equiv (mulRaw x (addRaw y z)) (addRaw (mulRaw x y) (mulRaw x z))
    unfold QRaw.equiv addRaw mulRaw
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    have h1 : x.num * (y.num * ↑z.den) * (↑x.den * ↑y.den * (↑x.den * ↑z.den)) =
              x.num * y.num * (↑x.den * ↑z.den) * (↑x.den * (↑y.den * ↑z.den)) := by
      have : ∀ p q r s t u : Int, p * (q * r) * (s * t * (s * u)) = p * q * (s * u) * (s * (t * r)) := by
        intro p q r s t u
        calc p * (q * r) * (s * t * (s * u))
            = p * q * (r * (s * t * (s * u))) := by rw [← Int.mul_assoc p, Int.mul_assoc (p * q)]
          _ = p * q * ((s * u) * (r * (s * t))) := by
              congr 1; rw [← Int.mul_assoc r, Int.mul_comm (r * (s * t)) (s * u)]
          _ = p * q * (s * u) * (s * (t * r)) := by
              rw [← Int.mul_assoc, Int.mul_comm r (s * t), Int.mul_assoc s t r]
      exact this x.num y.num (↑z.den) (↑x.den) (↑y.den) (↑z.den)
    have h2 : x.num * (z.num * ↑y.den) * (↑x.den * ↑y.den * (↑x.den * ↑z.den)) =
              x.num * z.num * (↑x.den * ↑y.den) * (↑x.den * (↑y.den * ↑z.den)) := by
      have : ∀ p q r s t u : Int, p * (q * t) * (s * t * (s * u)) = p * q * (s * t) * (s * (t * u)) := by
        intro p q r s t u
        calc p * (q * t) * (s * t * (s * u))
            = p * q * (t * (s * t * (s * u))) := by rw [← Int.mul_assoc p, Int.mul_assoc (p * q)]
          _ = p * q * ((s * t) * (s * (t * u))) := by
              congr 1
              calc t * (s * t * (s * u))
                  = (s * t) * (t * (s * u)) := by
                      rw [← Int.mul_assoc t, Int.mul_comm t (s * t), Int.mul_assoc (s * t)]
                _ = (s * t) * (s * (t * u)) := by
                      congr 1; rw [← Int.mul_assoc, Int.mul_comm t s, Int.mul_assoc]
          _ = p * q * (s * t) * (s * (t * u)) := by rw [← Int.mul_assoc]
      exact this x.num z.num (↑z.den) (↑x.den) (↑y.den) (↑z.den)
    rw [h1, h2]
  one_ne_zero_raw := by
    intro h
    have h1 : QRaw.equiv ⟨1, 1, Nat.zero_lt_one⟩ ⟨0, 1, Nat.zero_lt_one⟩ := Quotient.exact h
    unfold QRaw.equiv at h1
    simp at h1
  mul_inv_cancel_raw := by
    intro a ha
    refine Quotient.inductionOn a (fun x hx => Quotient.sound ?_) ha
    have hne : x.num ≠ 0 := by
      intro hz; apply hx; apply Quotient.sound
      change QRaw.equiv x ⟨0, 1, Nat.zero_lt_one⟩
      unfold QRaw.equiv; simp [hz]
    exact invRaw_mul_self hne
  inv_zero_raw := by
    apply Quotient.sound
    change QRaw.equiv (invRaw ⟨0, 1, Nat.zero_lt_one⟩) ⟨0, 1, Nat.zero_lt_one⟩
    unfold invRaw; simp; exact QRaw.equiv_refl _

theorem ofNat_eq (n : Nat) : (KField.ofNat n : Q) = Q.ofNat n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [KField.ofNat, ih]
    apply Quotient.sound
    change QRaw.equiv (addRaw ⟨(n : Int), 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩)
                      ⟨((n + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩
    unfold QRaw.equiv addRaw
    simp

instance : CharZeroField Q where
  ofNat_ne_zero := by
    intro n hn h
    rw [ofNat_eq] at h
    have h1 : QRaw.equiv ⟨(n : Int), 1, Nat.zero_lt_one⟩ ⟨0, 1, Nat.zero_lt_one⟩ := Quotient.exact h
    unfold QRaw.equiv at h1
    simp at h1
    exact hn h1

/-- Strict positivity predicate on Q, used to prove u_a > 0 and rho_k > 0. -/
def isPos : Q → Prop :=
  Quotient.lift (fun a => 0 < a.num) (by
    intro a b h
    change a.num * (b.den : Int) = b.num * (a.den : Int) at h
    have ha : (0 : Int) < a.den := by have := a.den_pos; omega
    have hb : (0 : Int) < b.den := by have := b.den_pos; omega
    apply propext; constructor <;> intro hp
    · have hpos : 0 < b.num * (a.den : Int) := by rw [← h]; exact Int.mul_pos hp hb
      by_cases hlt : 0 < b.num
      · exact hlt
      · have hle : b.num ≤ 0 := by omega
        have : b.num * (a.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
    · have hpos : 0 < a.num * (b.den : Int) := by rw [h]; exact Int.mul_pos hp ha
      by_cases hlt : 0 < a.num
      · exact hlt
      · have hle : a.num ≤ 0 := by omega
        have : a.num * (b.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega)

theorem isPos_one : isPos (1 : Q) := by show (0 : Int) < 1; omega

theorem isPos_ofNat {n : Nat} (hn : 0 < n) : isPos (KField.ofNat n : Q) := by
  rw [ofNat_eq]; show (0 : Int) < (n : Int); omega

theorem isPos_add {a b : Q} (ha : isPos a) (hb : isPos b) : isPos (a + b) := by
  refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_) ha hb
  change 0 < x.num at hx; change 0 < y.num at hy
  show 0 < x.num * (y.den : Int) + y.num * (x.den : Int)
  have h1 : 0 < x.num * (y.den : Int) := Int.mul_pos hx (by have := y.den_pos; omega)
  have h2 : 0 < y.num * (x.den : Int) := Int.mul_pos hy (by have := x.den_pos; omega)
  omega

theorem isPos_mul {a b : Q} (ha : isPos a) (hb : isPos b) : isPos (a * b) := by
  refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_) ha hb
  change 0 < x.num at hx; change 0 < y.num at hy
  show 0 < x.num * y.num
  exact Int.mul_pos hx hy

theorem isPos_inv {a : Q} (ha : isPos a) : isPos (KField.inv a) := by
  refine Quotient.inductionOn a (fun x hx => ?_) ha
  change 0 < x.num at hx
  show 0 < (invRaw x).num
  unfold invRaw
  have hne : x.num ≠ 0 := by omega
  have hgt : x.num > 0 := hx
  simp [hne, hgt]
  have := x.den_pos; omega

theorem isPos_div {a b : Q} (ha : isPos a) (hb : isPos b) : isPos (a / b) :=
  isPos_mul ha (isPos_inv hb)

theorem isPos_ne_zero {a : Q} (ha : isPos a) : a ≠ 0 := by
  refine Quotient.inductionOn a (fun x hx heq => ?_) ha
  change 0 < x.num at hx
  have h1 : QRaw.equiv x ⟨0, 1, Nat.zero_lt_one⟩ := Quotient.exact heq
  unfold QRaw.equiv at h1
  simp at h1
  omega

/-- Canonical embedding of Q into any CharZeroField K. -/
def embed {K : Type} [CharZeroField K] : Q → K :=
  Quotient.lift (fun a => (KField.ofInt a.num : K) / KField.ofNat a.den) (by
    intro a b h
    change a.num * (b.den : Int) = b.num * (a.den : Int) at h
    have hda : (KField.ofNat a.den : K) ≠ 0 := CharZeroField.ofNat_ne_zero a.den (by have := a.den_pos; omega)
    have hdb : (KField.ofNat b.den : K) ≠ 0 := CharZeroField.ofNat_ne_zero b.den (by have := b.den_pos; omega)
    rw [KField.div_eq_iff hda]
    have h2 : (KField.ofInt a.num : K) * KField.ofNat b.den = (KField.ofInt b.num : K) * KField.ofNat a.den := by
      have := congrArg (KField.ofInt (K := K)) h
      rw [KField.ofInt_mul, KField.ofInt_mul] at this
      exact this
    calc (KField.ofInt a.num : K)
        = ((KField.ofInt a.num : K) * KField.ofNat b.den) / KField.ofNat b.den := (KField.mul_div_cancel hdb).symm
      _ = ((KField.ofInt b.num : K) * KField.ofNat a.den) / KField.ofNat b.den := by rw [h2]
      _ = ((KField.ofInt b.num : K) / KField.ofNat b.den) * KField.ofNat a.den := by
          rw [KField.div_def, KField.div_def, KField.mul_assoc, KField.mul_comm (KField.ofNat a.den), ← KField.mul_assoc])

theorem embed_zero {K : Type} [CharZeroField K] : embed (K := K) 0 = 0 := by
  show (KField.ofInt 0 : K) / KField.ofNat 1 = 0
  rw [KField.ofInt_zero, KField.zero_div]

theorem embed_one {K : Type} [CharZeroField K] : embed (K := K) 1 = 1 := by
  show (KField.ofInt 1 : K) / KField.ofNat 1 = 1
  rw [KField.ofInt_one, KField.ofNat_one, KField.div_one]

theorem embed_ofNat {K : Type} [CharZeroField K] (n : Nat) :
    embed (K := K) (KField.ofNat n) = KField.ofNat n := by
  rw [ofNat_eq]
  show (KField.ofNat n : K) / KField.ofNat 1 = KField.ofNat n
  rw [KField.ofNat_one, KField.div_one]

theorem embed_add {K : Type} [CharZeroField K] (a b : Q) :
    embed (K := K) (a + b) = embed a + embed b := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  show (KField.ofInt (x.num * ↑y.den + y.num * ↑x.den) : K) / KField.ofNat (x.den * y.den) =
       (KField.ofInt x.num : K) / KField.ofNat x.den + (KField.ofInt y.num : K) / KField.ofNat y.den
  have hdx : (KField.ofNat x.den : K) ≠ 0 := CharZeroField.ofNat_ne_zero x.den (by have := x.den_pos; omega)
  have hdy : (KField.ofNat y.den : K) ≠ 0 := CharZeroField.ofNat_ne_zero y.den (by have := y.den_pos; omega)
  rw [KField.ofInt_add, KField.ofInt_mul, KField.ofInt_mul, KField.ofNat_mul,
      KField.div_eq_iff (KField.mul_ne_zero hdx hdy), KField.right_distrib]
  have t1 : ((KField.ofInt x.num : K) / KField.ofNat x.den) * (KField.ofNat x.den * KField.ofNat y.den) =
            (KField.ofInt x.num : K) * KField.ofNat y.den := by
    rw [← KField.mul_assoc, KField.div_mul_cancel hdx]
  have t2 : ((KField.ofInt y.num : K) / KField.ofNat y.den) * (KField.ofNat x.den * KField.ofNat y.den) =
            (KField.ofInt y.num : K) * KField.ofNat x.den := by
    rw [KField.mul_comm (KField.ofNat x.den), ← KField.mul_assoc, KField.div_mul_cancel hdy]
  rw [t1, t2]
  rfl

theorem embed_mul {K : Type} [CharZeroField K] (a b : Q) :
    embed (K := K) (a * b) = embed a * embed b := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  show (KField.ofInt (x.num * y.num) : K) / KField.ofNat (x.den * y.den) =
       ((KField.ofInt x.num : K) / KField.ofNat x.den) * ((KField.ofInt y.num : K) / KField.ofNat y.den)
  have hdx : (KField.ofNat x.den : K) ≠ 0 := CharZeroField.ofNat_ne_zero x.den (by have := x.den_pos; omega)
  have hdy : (KField.ofNat y.den : K) ≠ 0 := CharZeroField.ofNat_ne_zero y.den (by have := y.den_pos; omega)
  rw [KField.ofInt_mul, KField.ofNat_mul, KField.mul_div_mul hdx hdy]

theorem embed_ne_zero {K : Type} [CharZeroField K] {a : Q} (ha : a ≠ 0) :
    embed (K := K) a ≠ 0 := by
  refine Quotient.inductionOn a (fun x hx => ?_) ha
  have hnum : x.num ≠ 0 := by
    intro hz; apply hx; apply Quotient.sound
    change QRaw.equiv x ⟨0, 1, Nat.zero_lt_one⟩
    unfold QRaw.equiv; simp [hz]
  have hdx : (KField.ofNat x.den : K) ≠ 0 := CharZeroField.ofNat_ne_zero x.den (by have := x.den_pos; omega)
  exact KField.div_ne_zero (CharZeroField.ofInt_ne_zero hnum) hdx

theorem embed_sub {K : Type} [CharZeroField K] (a b : Q) :
    embed (K := K) (a - b) = embed a - embed b := by
  have hneg : embed (K := K) (-b) = -embed b := by
    symm; apply KField.neg_eq_of_add_eq_zero
    rw [← embed_add, KField.add_right_neg, embed_zero]
  rw [KField.sub_eq_add_neg, embed_add, hneg, ← KField.sub_eq_add_neg]

theorem embed_div {K : Type} [CharZeroField K] (a b : Q) (hb : b ≠ 0) :
    embed (K := K) (a / b) = embed a / embed b := by
  symm; rw [KField.div_eq_iff (embed_ne_zero hb), ← embed_mul, KField.div_mul_cancel hb]

end Q

/-! ### Part 2: Finite Sums, Finite Products, and Polynomials over a Field -/

namespace KField

variable {K : Type} [KField K]

def finSum : Nat → (Nat → K) → K
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

def finProd : Nat → (Nat → K) → K
  | 0, _ => 1
  | n + 1, f => finProd n f * f n

theorem finSum_zero (f : Nat → K) : finSum 0 f = 0 := rfl
theorem finSum_succ (n : Nat) (f : Nat → K) : finSum (n + 1) f = finSum n f + f n := rfl

theorem finSum_congr {n : Nat} {f g : Nat → K} (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum_succ, finSum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem finSum_zero_fn (n : Nat) : finSum n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSum_succ, ih, add_zero]

theorem finSum_add (n : Nat) (f g : Nat → K) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, finSum_zero, add_zero]
  | succ n ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    rw [add_assoc, ← add_assoc (finSum n g), add_comm (finSum n g) (f n), add_assoc (f n), ← add_assoc]

theorem finSum_mul_left (n : Nat) (c : K) (f : Nat → K) :
    c * finSum n f = finSum n (fun i => c * f i) := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, mul_zero]
  | succ n ih => rw [finSum_succ, finSum_succ, left_distrib, ih]

theorem finSum_mul_right (n : Nat) (f : Nat → K) (c : K) :
    finSum n f * c = finSum n (fun i => f i * c) := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, zero_mul]
  | succ n ih => rw [finSum_succ, finSum_succ, right_distrib, ih]

theorem finSum_neg (n : Nat) (f : Nat → K) :
    -(finSum n f) = finSum n (fun i => -(f i)) := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, neg_zero]
  | succ n ih => rw [finSum_succ, finSum_succ, neg_add, ih]

theorem finSum_succ_shift (n : Nat) (f : Nat → K) :
    finSum (n + 1) f = f 0 + finSum n (fun i => f (i + 1)) := by
  induction n with
  | zero => rw [finSum_succ, finSum_zero, finSum_zero, zero_add, add_zero]
  | succ n ih => rw [finSum_succ, ih, finSum_succ, add_assoc]

theorem finSum_add_split (m n : Nat) (f : Nat → K) :
    finSum (m + n) f = finSum m f + finSum n (fun i => f (m + i)) := by
  induction n with
  | zero => rw [Nat.add_zero, finSum_zero, add_zero]
  | succ n ih => rw [Nat.add_succ, finSum_succ, ih, finSum_succ, add_assoc]

theorem finSum_eq_single {n k : Nat} {f : Nat → K} (hk : k < n)
    (h0 : ∀ i, i < n → i ≠ k → f i = 0) : finSum n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [finSum_succ]
    by_cases hkn : k = n
    · subst hkn
      have hzero : finSum k f = 0 := by
        calc finSum k f = finSum k (fun _ => (0 : K)) :=
              finSum_congr (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (by omega))
          _ = 0 := finSum_zero_fn k
      rw [hzero, zero_add]
    · have hk' : k < n := by omega
      rw [ih hk' (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne), h0 n (Nat.lt_succ_self n) (by omega), add_zero]

theorem finSum_swap (m n : Nat) (f : Nat → Nat → K) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [finSum_zero]
    symm
    calc finSum n (fun _ => (0 : K)) = 0 := finSum_zero_fn n
  | succ m ih =>
    rw [finSum_succ, ih, ← finSum_add]
    exact finSum_congr (fun j _ => (finSum_succ m (fun i => f i j)).symm)

theorem finSum_reverse (n : Nat) (f : Nat → K) :
    finSum n (fun i => f (n - 1 - i)) = finSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum_succ_shift, finSum_succ, add_comm]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0]
    congr 1
    calc finSum n (fun i => f (n + 1 - 1 - (i + 1)))
        = finSum n (fun i => f (n - 1 - i)) := finSum_congr (fun i hi => by congr 1; omega)
      _ = finSum n f := ih

theorem finProd_zero (f : Nat → K) : finProd 0 f = 1 := rfl
theorem finProd_succ (n : Nat) (f : Nat → K) : finProd (n + 1) f = finProd n f * f n := rfl

theorem finProd_congr {n : Nat} {f g : Nat → K} (h : ∀ i, i < n → f i = g i) :
    finProd n f = finProd n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finProd_succ, finProd_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem finProd_mul (n : Nat) (f g : Nat → K) :
    finProd n (fun i => f i * g i) = finProd n f * finProd n g := by
  induction n with
  | zero => rw [finProd_zero, finProd_zero, finProd_zero, mul_one]
  | succ n ih =>
    rw [finProd_succ, finProd_succ, finProd_succ, ih]
    rw [mul_assoc, ← mul_assoc (finProd n g), mul_comm (finProd n g) (f n), mul_assoc (f n), ← mul_assoc]

theorem finProd_ne_zero {n : Nat} {f : Nat → K} (h : ∀ i, i < n → f i ≠ 0) :
    finProd n f ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih =>
    rw [finProd_succ]
    exact mul_ne_zero (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem finProd_add_split (m n : Nat) (f : Nat → K) :
    finProd (m + n) f = finProd m f * finProd n (fun i => f (m + i)) := by
  induction n with
  | zero => rw [Nat.add_zero, finProd_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, finProd_succ, ih, finProd_succ, mul_assoc]

theorem finProd_even_odd (m : Nat) (f : Nat → K) :
    finProd (2 * m) f = finProd m (fun i => f (2 * i)) * finProd m (fun i => f (2 * i + 1)) := by
  induction m with
  | zero => rw [Nat.mul_zero, finProd_zero, finProd_zero, finProd_zero, mul_one]
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, finProd_succ, finProd_succ, ih, finProd_succ, finProd_succ]
    calc (finProd m (fun i => f (2 * i)) * finProd m (fun i => f (2 * i + 1))) * f (2 * m) * f (2 * m + 1)
        = (finProd m (fun i => f (2 * i)) * (finProd m (fun i => f (2 * i + 1)) * f (2 * m))) * f (2 * m + 1) := by
          rw [mul_assoc (finProd m (fun i => f (2 * i)))]
      _ = (finProd m (fun i => f (2 * i)) * (f (2 * m) * finProd m (fun i => f (2 * i + 1)))) * f (2 * m + 1) := by
          rw [mul_comm (finProd m (fun i => f (2 * i + 1))) (f (2 * m))]
      _ = (finProd m (fun i => f (2 * i)) * f (2 * m)) * (finProd m (fun i => f (2 * i + 1)) * f (2 * m + 1)) := by
          rw [← mul_assoc (finProd m (fun i => f (2 * i))), mul_assoc]

end KField

/-! ### Polynomials Poly K over any KField K -/

structure Poly (K : Type) [KField K] where
  coeff : Nat → K
  fin_supp : ∃ N, ∀ n, N ≤ n → coeff n = 0

namespace Poly

variable {K : Type} [KField K]

theorem ext {p q : Poly K} (h : ∀ n, p.coeff n = q.coeff n) : p = q := by
  cases p; cases q; simp only [Poly.mk.injEq]; exact funext h

def zero : Poly K := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩

def C (a : K) : Poly K :=
  ⟨fun n => if n = 0 then a else 0, ⟨1, fun n hn => by
    have : n ≠ 0 := by omega
    simp [this]⟩⟩

def one : Poly K := C 1

def X : Poly K :=
  ⟨fun n => if n = 1 then 1 else 0, ⟨2, fun n hn => by
    have : n ≠ 1 := by omega
    simp [this]⟩⟩

def monomial (d : Nat) (a : K) : Poly K :=
  ⟨fun n => if n = d then a else 0, ⟨d + 1, fun n hn => by
    have : n ≠ d := by omega
    simp [this]⟩⟩

def add (p q : Poly K) : Poly K :=
  ⟨fun n => p.coeff n + q.coeff n, by
    rcases p.fin_supp with ⟨Np, hp⟩
    rcases q.fin_supp with ⟨Nq, hq⟩
    refine ⟨max Np Nq, fun n hn => ?_⟩
    rw [hp n (Nat.le_trans (Nat.le_max_left _ _) hn),
        hq n (Nat.le_trans (Nat.le_max_right _ _) hn), KField.add_zero]⟩

def neg (p : Poly K) : Poly K :=
  ⟨fun n => -(p.coeff n), by
    rcases p.fin_supp with ⟨Np, hp⟩
    refine ⟨Np, fun n hn => ?_⟩
    rw [hp n hn, KField.neg_zero]⟩

def mul (p q : Poly K) : Poly K :=
  ⟨fun n => KField.finSum (n + 1) (fun i => p.coeff i * q.coeff (n - i)), by
    rcases p.fin_supp with ⟨Np, hp⟩
    rcases q.fin_supp with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun n hn => ?_⟩
    calc KField.finSum (n + 1) (fun i => p.coeff i * q.coeff (n - i))
        = KField.finSum (n + 1) (fun _ => (0 : K)) := by
          apply KField.finSum_congr
          intro i hi
          by_cases h1 : Np ≤ i
          · rw [hp i h1, KField.zero_mul]
          · have h2 : Nq ≤ n - i := by omega
            rw [hq (n - i) h2, KField.mul_zero]
      _ = 0 := KField.finSum_zero_fn _⟩

instance : Zero (Poly K) := ⟨zero⟩
instance : One (Poly K) := ⟨one⟩
instance : Add (Poly K) := ⟨add⟩
instance : Neg (Poly K) := ⟨neg⟩
instance : Sub (Poly K) := ⟨fun p q => add p (neg q)⟩
instance : Mul (Poly K) := ⟨mul⟩

def npow (p : Poly K) : Nat → Poly K
  | 0 => 1
  | n + 1 => npow p n * p

instance : Pow (Poly K) Nat := ⟨npow⟩

theorem coeff_zero (n : Nat) : (0 : Poly K).coeff n = 0 := rfl
theorem coeff_C (a : K) (n : Nat) : (C a).coeff n = if n = 0 then a else 0 := rfl
theorem coeff_one (n : Nat) : (1 : Poly K).coeff n = if n = 0 then 1 else 0 := rfl
theorem coeff_X (n : Nat) : (X : Poly K).coeff n = if n = 1 then 1 else 0 := rfl
theorem coeff_monomial (d : Nat) (a : K) (n : Nat) :
    (monomial d a).coeff n = if n = d then a else 0 := rfl
theorem coeff_add (p q : Poly K) (n : Nat) : (p + q).coeff n = p.coeff n + q.coeff n := rfl
theorem coeff_neg (p : Poly K) (n : Nat) : (-p).coeff n = -(p.coeff n) := rfl
theorem coeff_sub (p q : Poly K) (n : Nat) : (p - q).coeff n = p.coeff n - q.coeff n := rfl
theorem coeff_mul (p q : Poly K) (n : Nat) :
    (p * q).coeff n = KField.finSum (n + 1) (fun i => p.coeff i * q.coeff (n - i)) := rfl

theorem add_assoc (p q r : Poly K) : (p + q) + r = p + (q + r) := by
  apply ext; intro n; exact KField.add_assoc _ _ _
theorem add_comm (p q : Poly K) : p + q = q + p := by
  apply ext; intro n; exact KField.add_comm _ _
theorem zero_add (p : Poly K) : 0 + p = p := by
  apply ext; intro n; exact KField.zero_add _
theorem add_zero (p : Poly K) : p + 0 = p := by
  apply ext; intro n; exact KField.add_zero _
theorem add_left_neg (p : Poly K) : (-p) + p = 0 := by
  apply ext; intro n; exact KField.add_left_neg _
theorem add_right_neg (p : Poly K) : p + (-p) = 0 := by
  apply ext; intro n; exact KField.add_right_neg _
theorem sub_self (p : Poly K) : p - p = 0 := add_right_neg p
theorem sub_eq_add_neg (p q : Poly K) : p - q = p + (-q) := rfl

theorem mul_comm (p q : Poly K) : p * q = q * p := by
  apply ext; intro n
  rw [coeff_mul, coeff_mul, ← KField.finSum_reverse (n + 1)]
  apply KField.finSum_congr
  intro i hi
  have h1 : n + 1 - 1 - i = n - i := by omega
  have h2 : n - (n - i) = i := by omega
  rw [h1, h2, KField.mul_comm]

theorem one_mul (p : Poly K) : 1 * p = p := by
  apply ext; intro n
  rw [coeff_mul]
  calc KField.finSum (n + 1) (fun i => (1 : Poly K).coeff i * p.coeff (n - i))
      = (1 : Poly K).coeff 0 * p.coeff (n - 0) := by
        apply KField.finSum_eq_single (Nat.zero_lt_succ n)
        intro i _ hi
        rw [coeff_one, if_neg hi, KField.zero_mul]
    _ = p.coeff n := by rw [coeff_one, if_pos rfl, KField.one_mul, Nat.sub_zero]

theorem mul_one (p : Poly K) : p * 1 = p := by rw [mul_comm, one_mul]

theorem zero_mul (p : Poly K) : 0 * p = 0 := by
  apply ext; intro n
  rw [coeff_mul, coeff_zero]
  calc KField.finSum (n + 1) (fun i => (0 : Poly K).coeff i * p.coeff (n - i))
      = KField.finSum (n + 1) (fun _ => (0 : K)) :=
        KField.finSum_congr (fun i _ => KField.zero_mul _)
    _ = 0 := KField.finSum_zero_fn _

theorem mul_zero (p : Poly K) : p * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (p q r : Poly K) : p * (q + r) = p * q + p * r := by
  apply ext; intro n
  rw [coeff_mul, coeff_add, coeff_mul, coeff_mul, ← KField.finSum_add]
  exact KField.finSum_congr (fun i _ => KField.left_distrib _ _ _)

theorem right_distrib (p q r : Poly K) : (p + q) * r = p * r + q * r := by
  rw [mul_comm, left_distrib, mul_comm r p, mul_comm r q]

theorem mul_neg (p q : Poly K) : p * (-q) = -(p * q) := by
  apply ext; intro n
  rw [coeff_mul, coeff_neg, coeff_mul, KField.finSum_neg]
  exact KField.finSum_congr (fun i _ => KField.mul_neg _ _)

theorem neg_mul (p q : Poly K) : (-p) * q = -(p * q) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (p q r : Poly K) : p * (q - r) = p * q - p * r := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (p q r : Poly K) : (p - q) * r = p * r - q * r := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem mul_assoc (p q r : Poly K) : (p * q) * r = p * (q * r) := by
  apply ext; intro n
  rw [coeff_mul, coeff_mul]
  have hL : KField.finSum (n + 1) (fun s => (p * q).coeff s * r.coeff (n - s)) =
            KField.finSum (n + 1) (fun i => KField.finSum (n + 1) (fun j =>
              if i + j ≤ n then p.coeff i * q.coeff j * r.coeff (n - (i + j)) else 0)) := by
    have h1 : KField.finSum (n + 1) (fun s => (p * q).coeff s * r.coeff (n - s)) =
              KField.finSum (n + 1) (fun s => KField.finSum (n + 1) (fun i =>
                if i ≤ s then p.coeff i * q.coeff (s - i) * r.coeff (n - s) else 0)) := by
      apply KField.finSum_congr
      intro s hs
      rw [coeff_mul, KField.finSum_mul_right]
      have hsplit : n + 1 = (s + 1) + (n - s) := by omega
      conv => rhs; rw [hsplit, KField.finSum_add_split]
      have hpart1 : KField.finSum (s + 1) (fun i => if i ≤ s then p.coeff i * q.coeff (s - i) * r.coeff (n - s) else 0) =
                    KField.finSum (s + 1) (fun i => p.coeff i * q.coeff (s - i) * r.coeff (n - s)) :=
        KField.finSum_congr (fun i hi => by rw [if_pos (by omega)])
      have hpart2 : KField.finSum (n - s) (fun i => if s + 1 + i ≤ s then p.coeff (s + 1 + i) * q.coeff (s - (s + 1 + i)) * r.coeff (n - s) else 0) = 0 := by
        calc _ = KField.finSum (n - s) (fun _ => (0 : K)) :=
              KField.finSum_congr (fun i _ => by rw [if_neg (by omega)])
          _ = 0 := KField.finSum_zero_fn _
      rw [hpart1, hpart2, KField.add_zero]
    rw [h1, KField.finSum_swap]
    apply KField.finSum_congr
    intro i hi
    have hsplit1 : n + 1 = i + (n + 1 - i) := by omega
    have hsplit2 : n + 1 = (n + 1 - i) + i := by omega
    conv => lhs; rw [hsplit1, KField.finSum_add_split]
    have z1 : KField.finSum i (fun s => if i ≤ s then p.coeff i * q.coeff (s - i) * r.coeff (n - s) else 0) = 0 := by
      calc _ = KField.finSum i (fun _ => (0 : K)) := KField.finSum_congr (fun s hs => by rw [if_neg (by omega)])
        _ = 0 := KField.finSum_zero_fn _
    rw [z1, KField.zero_add]
    symm
    conv => lhs; rw [hsplit2, KField.finSum_add_split]
    have z2 : KField.finSum i (fun j => if i + (n + 1 - i + j) ≤ n then p.coeff i * q.coeff (n + 1 - i + j) * r.coeff (n - (i + (n + 1 - i + j))) else 0) = 0 := by
      calc _ = KField.finSum i (fun _ => (0 : K)) := KField.finSum_congr (fun j _ => by rw [if_neg (by omega)])
        _ = 0 := KField.finSum_zero_fn _
    rw [z2, KField.add_zero]
    apply KField.finSum_congr
    intro j hj
    rw [if_pos (by omega), if_pos (by omega)]
    have : i + j - i = j := by omega
    rw [this]
  rw [hL]
  apply KField.finSum_congr
  intro i hi
  rw [coeff_mul, KField.finSum_mul_left]
  have hsplit : n + 1 = (n - i + 1) + i := by omega
  conv => lhs; rw [hsplit, KField.finSum_add_split]
  have z : KField.finSum i (fun j => if i + (n - i + 1 + j) ≤ n then p.coeff i * q.coeff (n - i + 1 + j) * r.coeff (n - (i + (n - i + 1 + j))) else 0) = 0 := by
    calc _ = KField.finSum i (fun _ => (0 : K)) := KField.finSum_congr (fun j _ => by rw [if_neg (by omega)])
      _ = 0 := KField.finSum_zero_fn _
  rw [z, KField.add_zero]
  apply KField.finSum_congr
  intro j hj
  rw [if_pos (by omega), KField.mul_assoc]
  have : n - (i + j) = n - i - j := by omega
  rw [this]

theorem C_mul (a : K) (p : Poly K) (n : Nat) : (C a * p).coeff n = a * p.coeff n := by
  rw [coeff_mul]
  calc KField.finSum (n + 1) (fun i => (C a).coeff i * p.coeff (n - i))
      = (C a).coeff 0 * p.coeff (n - 0) := by
        apply KField.finSum_eq_single (Nat.zero_lt_succ n)
        intro i _ hi
        rw [coeff_C, if_neg hi, KField.zero_mul]
    _ = a * p.coeff n := by rw [coeff_C, if_pos rfl, Nat.sub_zero]

theorem C_add (a b : K) : C (a + b) = C a + C b := by
  apply ext; intro n; rw [coeff_add, coeff_C, coeff_C, coeff_C]
  split <;> simp [KField.add_zero]

theorem C_mul_C (a b : K) : C (a * b) = C a * C b := by
  apply ext; intro n; rw [C_mul, coeff_C, coeff_C]
  split <;> simp [KField.mul_zero]

theorem monomial_mul_coeff (d : Nat) (a : K) (p : Poly K) (n : Nat) :
    (monomial d a * p).coeff n = if d ≤ n then a * p.coeff (n - d) else 0 := by
  rw [coeff_mul]
  by_cases h : d ≤ n
  · rw [if_pos h]
    calc KField.finSum (n + 1) (fun i => (monomial d a).coeff i * p.coeff (n - i))
        = (monomial d a).coeff d * p.coeff (n - d) := by
          apply KField.finSum_eq_single (by omega)
          intro i _ hi
          rw [coeff_monomial, if_neg hi, KField.zero_mul]
      _ = a * p.coeff (n - d) := by rw [coeff_monomial, if_pos rfl]
  · rw [if_neg h]
    calc KField.finSum (n + 1) (fun i => (monomial d a).coeff i * p.coeff (n - i))
        = KField.finSum (n + 1) (fun _ => (0 : K)) := by
          apply KField.finSum_congr
          intro i hi
          rw [coeff_monomial, if_neg (by omega), KField.zero_mul]
      _ = 0 := KField.finSum_zero_fn _

theorem X_pow_eq_monomial (d : Nat) : (X : Poly K) ^ d = monomial d 1 := by
  induction d with
  | zero => apply ext; intro n; rfl
  | succ d ih =>
    change ((X : Poly K) ^ d) * X = monomial (d + 1) 1
    rw [ih, mul_comm]
    apply ext; intro n
    have hX : (X : Poly K) = monomial 1 1 := rfl
    rw [hX, monomial_mul_coeff, coeff_monomial, coeff_monomial]
    by_cases h1 : 1 ≤ n
    · rw [if_pos h1, KField.one_mul]
      by_cases h2 : n = d + 1
      · rw [if_pos (by omega), if_pos h2]
      · rw [if_neg (by omega), if_neg h2]
    · rw [if_neg h1, if_neg (by omega)]

/-- Noncomputable degree via classical choice on finite support. -/
noncomputable def maxNonzero (f : Nat → K) : Nat → Nat
  | 0 => 0
  | n + 1 => if (Classical.propDecidable (f n = 0)).decide then maxNonzero f n else n

theorem maxNonzero_le (f : Nat → K) (N : Nat) : maxNonzero f N ≤ N := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ N ih =>
    unfold maxNonzero
    split
    · exact Nat.le_trans ih (Nat.le_succ N)
    · exact Nat.le_succ N

theorem maxNonzero_zero_above (f : Nat → K) (N : Nat) (n : Nat)
    (h1 : maxNonzero f N < n) (h2 : n < N) : f n = 0 := by
  induction N with
  | zero => omega
  | succ N ih =>
    unfold maxNonzero at h1
    by_cases hN : f N = 0
    · have hdec : (Classical.propDecidable (f N = 0)).decide = true := by
        cases hc : (Classical.propDecidable (f N = 0)) with
        | isTrue _ => rfl
        | isFalse hf => exact absurd hN hf
      simp only [hdec, ↓reduceIte] at h1
      by_cases hn : n = N
      · subst hn; exact hN
      · exact ih h1 (by omega)
    · have hdec : (Classical.propDecidable (f N = 0)).decide = false := by
        cases hc : (Classical.propDecidable (f N = 0)) with
        | isTrue ht => exact absurd ht hN
        | isFalse _ => rfl
      simp only [hdec, Bool.false_eq_true, ↓reduceIte] at h1
      omega

theorem maxNonzero_spec (f : Nat → K) (N : Nat) (h : ∃ k, k < N ∧ f k ≠ 0) :
    maxNonzero f N < N ∧ f (maxNonzero f N) ≠ 0 := by
  induction N with
  | zero => rcases h with ⟨k, hk, _⟩; omega
  | succ N ih =>
    unfold maxNonzero
    by_cases hN : f N = 0
    · have hdec : (Classical.propDecidable (f N = 0)).decide = true := by
        cases hc : (Classical.propDecidable (f N = 0)) with
        | isTrue _ => rfl
        | isFalse hf => exact absurd hN hf
      rw [hdec]
      have h' : ∃ k, k < N ∧ f k ≠ 0 := by
        rcases h with ⟨k, hk, hfk⟩
        by_cases hkn : k = N
        · subst hkn; exact absurd hN hfk
        · exact ⟨k, by omega, hfk⟩
      rcases ih h' with ⟨h1, h2⟩
      exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    · have hdec : (Classical.propDecidable (f N = 0)).decide = false := by
        cases hc : (Classical.propDecidable (f N = 0)) with
        | isTrue ht => exact absurd ht hN
        | isFalse _ => rfl
      rw [hdec]
      exact ⟨Nat.lt_succ_self N, hN⟩

noncomputable def deg (p : Poly K) : Nat :=
  maxNonzero p.coeff (Classical.choose p.fin_supp)

theorem coeff_eq_zero_of_deg_lt {p : Poly K} {n : Nat} (h : deg p < n) : p.coeff n = 0 := by
  have hN := Classical.choose_spec p.fin_supp
  by_cases hn : Classical.choose p.fin_supp ≤ n
  · exact hN n hn
  · exact maxNonzero_zero_above p.coeff (Classical.choose p.fin_supp) n h (by omega)

theorem leadCoeff_ne_zero {p : Poly K} (hp : p ≠ 0) : p.coeff (deg p) ≠ 0 := by
  have hN := Classical.choose_spec p.fin_supp
  have hex : ∃ k, k < Classical.choose p.fin_supp ∧ p.coeff k ≠ 0 := by
    apply Classical.byContradiction
    intro hno
    apply hp
    apply ext
    intro n
    rw [coeff_zero]
    by_cases hn : Classical.choose p.fin_supp ≤ n
    · exact hN n hn
    · apply Classical.byContradiction
      intro hne
      exact hno ⟨n, by omega, hne⟩
  exact (maxNonzero_spec p.coeff (Classical.choose p.fin_supp) hex).2

theorem deg_le_iff {p : Poly K} {d : Nat} : deg p ≤ d ↔ ∀ n, d < n → p.coeff n = 0 := by
  constructor
  · intro h n hn; exact coeff_eq_zero_of_deg_lt (by omega)
  · intro h
    by_cases hp : p = 0
    · subst hp
      have h0 : deg (0 : Poly K) = 0 := by
        have : ∀ N, maxNonzero (fun _ => (0 : K)) N = 0 := by
          intro N; induction N with
          | zero => rfl
          | succ N ih =>
            unfold maxNonzero
            have hdec : (Classical.propDecidable ((0 : K) = 0)).decide = true := by
              cases hc : (Classical.propDecidable ((0 : K) = 0)) with
              | isTrue _ => rfl
              | isFalse hf => exact absurd rfl hf
            rw [hdec]; exact ih
        exact this _
      rw [h0]; exact Nat.zero_le d
    · have hlc := leadCoeff_ne_zero hp
      by_cases hle : deg p ≤ d
      · exact hle
      · exact absurd (h (deg p) (by omega)) hlc

theorem deg_eq_of_lead {p : Poly K} {d : Nat} (hd : p.coeff d ≠ 0)
    (h0 : ∀ n, d < n → p.coeff n = 0) : deg p = d := by
  have h1 : deg p ≤ d := deg_le_iff.mpr h0
  have h2 : d ≤ deg p := by
    by_cases hlt : deg p < d
    · exact absurd (coeff_eq_zero_of_deg_lt hlt) hd
    · omega
  omega

theorem deg_zero : deg (0 : Poly K) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact deg_le_iff.mpr (fun _ _ => rfl)

theorem deg_C (a : K) : deg (C a) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact deg_le_iff.mpr (fun n hn => by rw [coeff_C, if_neg (by omega)])

theorem deg_add_le (p q : Poly K) : deg (p + q) ≤ max (deg p) (deg q) := by
  rw [deg_le_iff]
  intro n hn
  rw [coeff_add, coeff_eq_zero_of_deg_lt (by omega), coeff_eq_zero_of_deg_lt (by omega), KField.add_zero]

theorem deg_neg (p : Poly K) : deg (-p) = deg p := by
  by_cases hp : p = 0
  · subst hp
    have : -(0 : Poly K) = 0 := by apply ext; intro n; exact KField.neg_zero
    rw [this]
  · apply deg_eq_of_lead
    · rw [coeff_neg]; intro h
      have := congrArg (- ·) h; rw [KField.neg_neg, KField.neg_zero] at this
      exact leadCoeff_ne_zero hp this
    · intro n hn; rw [coeff_neg, coeff_eq_zero_of_deg_lt hn, KField.neg_zero]

theorem deg_sub_le (p q : Poly K) : deg (p - q) ≤ max (deg p) (deg q) := by
  rw [sub_eq_add_neg, ← deg_neg q]; exact deg_add_le p (-q)

theorem mul_lead_coeff {p q : Poly K} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).coeff (deg p + deg q) = p.coeff (deg p) * q.coeff (deg q) := by
  rw [coeff_mul]
  calc KField.finSum (deg p + deg q + 1) (fun i => p.coeff i * q.coeff (deg p + deg q - i))
      = p.coeff (deg p) * q.coeff (deg p + deg q - deg p) := by
        apply KField.finSum_eq_single (k := deg p) (by omega)
        intro i hi hne
        by_cases hlt : i < deg p
        · have : deg q < deg p + deg q - i := by omega
          rw [coeff_eq_zero_of_deg_lt this, KField.mul_zero]
        · have : deg p < i := by omega
          rw [coeff_eq_zero_of_deg_lt this, KField.zero_mul]
    _ = p.coeff (deg p) * q.coeff (deg q) := by rw [Nat.add_sub_cancel_left]

theorem deg_mul {p q : Poly K} (hp : p ≠ 0) (hq : q ≠ 0) :
    deg (p * q) = deg p + deg q := by
  apply deg_eq_of_lead
  · rw [mul_lead_coeff hp hq]
    exact KField.mul_ne_zero (leadCoeff_ne_zero hp) (leadCoeff_ne_zero hq)
  · intro n hn
    rw [coeff_mul]
    calc KField.finSum (n + 1) (fun i => p.coeff i * q.coeff (n - i))
        = KField.finSum (n + 1) (fun _ => (0 : K)) := by
          apply KField.finSum_congr
          intro i hi
          by_cases h1 : deg p < i
          · rw [coeff_eq_zero_of_deg_lt h1, KField.zero_mul]
          · have h2 : deg q < n - i := by omega
            rw [coeff_eq_zero_of_deg_lt h2, KField.mul_zero]
      _ = 0 := KField.finSum_zero_fn _

theorem mul_ne_zero {p q : Poly K} (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 := by
  intro hz
  have hlc := mul_lead_coeff hp hq
  rw [hz, coeff_zero] at hlc
  exact KField.mul_ne_zero (leadCoeff_ne_zero hp) (leadCoeff_ne_zero hq) hlc.symm

theorem mul_eq_zero {p q : Poly K} (h : p * q = 0) : p = 0 ∨ q = 0 := by
  by_cases hp : p = 0
  · exact Or.inl hp
  · by_cases hq : q = 0
    · exact Or.inr hq
    · exact absurd h (mul_ne_zero hp hq)

theorem mul_left_cancel {p q r : Poly K} (hp : p ≠ 0) (h : p * q = p * r) : q = r := by
  have h1 : p * (q - r) = 0 := by rw [mul_sub, h, sub_self]
  cases mul_eq_zero h1 with
  | inl hp0 => exact absurd hp0 hp
  | inr hqr =>
    apply ext; intro n
    have := congrArg (fun f : Poly K => f.coeff n) hqr
    exact KField.sub_eq_zero.mp this

theorem eq_C_of_deg_zero {p : Poly K} (h : deg p = 0) : p = C (p.coeff 0) := by
  apply ext; intro n
  rw [coeff_C]
  by_cases hn : n = 0
  · subst hn; rw [if_pos rfl]
  · rw [if_neg hn]; exact coeff_eq_zero_of_deg_lt (by omega)

/-- Evaluation of a polynomial at x ∈ K. -/
noncomputable def eval (p : Poly K) (x : K) : K :=
  KField.finSum (deg p + 1) (fun i => p.coeff i * x ^ i)

theorem eval_eq_finSum {p : Poly K} {N : Nat} (hN : deg p < N) (x : K) :
    eval p x = KField.finSum N (fun i => p.coeff i * x ^ i) := by
  unfold eval
  have hsplit : N = (deg p + 1) + (N - (deg p + 1)) := by omega
  conv => rhs; rw [hsplit, KField.finSum_add_split]
  have hz : KField.finSum (N - (deg p + 1)) (fun i => p.coeff (deg p + 1 + i) * x ^ (deg p + 1 + i)) = 0 := by
    calc _ = KField.finSum (N - (deg p + 1)) (fun _ => (0 : K)) :=
          KField.finSum_congr (fun i _ => by rw [coeff_eq_zero_of_deg_lt (by omega), KField.zero_mul])
      _ = 0 := KField.finSum_zero_fn _
  rw [hz, KField.add_zero]

theorem eval_zero (x : K) : eval (0 : Poly K) x = 0 := by
  unfold eval; rw [deg_zero, KField.finSum_succ, KField.finSum_zero, coeff_zero, KField.zero_mul, KField.zero_add]

theorem eval_C (a x : K) : eval (C a) x = a := by
  unfold eval; rw [deg_C, KField.finSum_succ, KField.finSum_zero, KField.zero_add, coeff_C, if_pos rfl, KField.pow_zero, KField.mul_one]

theorem eval_one (x : K) : eval (1 : Poly K) x = 1 := eval_C 1 x

theorem eval_X (x : K) : eval (X : Poly K) x = x := by
  have hd : deg (X : Poly K) = 1 := deg_eq_of_lead (by rw [coeff_X, if_pos rfl]; exact KField.one_ne_zero)
    (fun n hn => by rw [coeff_X, if_neg (by omega)])
  unfold eval; rw [hd, KField.finSum_succ, KField.finSum_succ, KField.finSum_zero, KField.zero_add]
  rw [coeff_X, if_neg (by omega), KField.zero_mul, KField.zero_add, coeff_X, if_pos rfl, KField.one_mul, KField.pow_one]

theorem eval_add (p q : Poly K) (x : K) : eval (p + q) x = eval p x + eval q x := by
  let N := max (deg p) (deg q) + 1
  have h1 : deg (p + q) < N := Nat.lt_succ_of_le (deg_add_le p q)
  have h2 : deg p < N := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have h3 : deg q < N := Nat.lt_succ_of_le (Nat.le_max_right _ _)
  rw [eval_eq_finSum h1, eval_eq_finSum h2, eval_eq_finSum h3, ← KField.finSum_add]
  exact KField.finSum_congr (fun i _ => KField.right_distrib _ _ _)

theorem eval_neg (p : Poly K) (x : K) : eval (-p) x = -(eval p x) := by
  unfold eval; rw [deg_neg, KField.finSum_neg]
  exact KField.finSum_congr (fun i _ => KField.neg_mul _ _)

theorem eval_sub (p q : Poly K) (x : K) : eval (p - q) x = eval p x - eval q x := by
  rw [sub_eq_add_neg, eval_add, eval_neg, ← KField.sub_eq_add_neg]

theorem eval_mul (p q : Poly K) (x : K) : eval (p * q) x = eval p x * eval q x := by
  by_cases hp : p = 0
  · subst hp; rw [zero_mul, eval_zero, KField.zero_mul]
  · by_cases hq : q = 0
    · subst hq; rw [mul_zero, eval_zero, KField.mul_zero]
    · let dp := deg p
      let dq := deg q
      rw [eval_eq_finSum (N := dp + dq + 1) (by rw [deg_mul hp hq]; omega)]
      have hR : eval p x * eval q x =
                KField.finSum (dp + 1) (fun i => KField.finSum (dq + 1) (fun j =>
                  (p.coeff i * q.coeff j) * x ^ (i + j))) := by
        unfold eval
        rw [KField.finSum_mul_right]
        apply KField.finSum_congr; intro i _
        rw [KField.mul_comm, KField.finSum_mul_right]
        apply KField.finSum_congr; intro j _
        rw [KField.pow_add]
        calc (q.coeff j * x ^ j) * (p.coeff i * x ^ i)
            = (p.coeff i * x ^ i) * (q.coeff j * x ^ j) := KField.mul_comm _ _
          _ = (p.coeff i * q.coeff j) * (x ^ i * x ^ j) := by
              rw [KField.mul_assoc, ← KField.mul_assoc (x ^ i), KField.mul_comm (x ^ i) (q.coeff j),
                  KField.mul_assoc (q.coeff j), ← KField.mul_assoc]
      rw [hR]
      have hL1 : KField.finSum (dp + dq + 1) (fun n => (p * q).coeff n * x ^ n) =
                 KField.finSum (dp + dq + 1) (fun n => KField.finSum (dp + 1) (fun i =>
                   if i ≤ n then (p.coeff i * q.coeff (n - i)) * x ^ n else 0)) := by
        apply KField.finSum_congr; intro n hn
        rw [coeff_mul, KField.finSum_mul_right]
        by_cases hle : n ≤ dp
        · have hsp : dp + 1 = (n + 1) + (dp - n) := by omega
          conv => rhs; rw [hsp, KField.finSum_add_split]
          have h1 : KField.finSum (n + 1) (fun i => if i ≤ n then p.coeff i * q.coeff (n - i) * x ^ n else 0) =
                    KField.finSum (n + 1) (fun i => p.coeff i * q.coeff (n - i) * x ^ n) :=
            KField.finSum_congr (fun i hi => by rw [if_pos (by omega)])
          have h2 : KField.finSum (dp - n) (fun i => if n + 1 + i ≤ n then p.coeff (n + 1 + i) * q.coeff (n - (n + 1 + i)) * x ^ n else 0) = 0 := by
            calc _ = KField.finSum (dp - n) (fun _ => (0 : K)) := KField.finSum_congr (fun i _ => by rw [if_neg (by omega)])
              _ = 0 := KField.finSum_zero_fn _
          rw [h1, h2, KField.add_zero]
        · have hsp : n + 1 = (dp + 1) + (n - dp) := by omega
          conv => lhs; rw [hsp, KField.finSum_add_split]
          have h1 : KField.finSum (dp + 1) (fun i => p.coeff i * q.coeff (n - i) * x ^ n) =
                    KField.finSum (dp + 1) (fun i => if i ≤ n then p.coeff i * q.coeff (n - i) * x ^ n else 0) :=
            KField.finSum_congr (fun i hi => by rw [if_pos (by omega)])
          have h2 : KField.finSum (n - dp) (fun i => p.coeff (dp + 1 + i) * q.coeff (n - (dp + 1 + i)) * x ^ n) = 0 := by
            calc _ = KField.finSum (n - dp) (fun _ => (0 : K)) :=
                  KField.finSum_congr (fun i _ => by rw [coeff_eq_zero_of_deg_lt (by omega), KField.zero_mul, KField.zero_mul])
              _ = 0 := KField.finSum_zero_fn _
          rw [h1, h2, KField.add_zero]
      rw [hL1, KField.finSum_swap]
      apply KField.finSum_congr; intro i hi
      have hsp1 : dp + dq + 1 = i + (dp + dq + 1 - i) := by omega
      rw [hsp1, KField.finSum_add_split]
      have hz1 : KField.finSum i (fun n => if i ≤ n then p.coeff i * q.coeff (n - i) * x ^ n else 0) = 0 := by
        calc _ = KField.finSum i (fun _ => (0 : K)) := KField.finSum_congr (fun n hn => by rw [if_neg (by omega)])
          _ = 0 := KField.finSum_zero_fn _
      rw [hz1, KField.zero_add]
      have hsp2 : dp + dq + 1 - i = (dq + 1) + (dp - i) := by omega
      rw [hsp2, KField.finSum_add_split]
      have hz2 : KField.finSum (dp - i) (fun j => if i ≤ i + (dq + 1 + j) then p.coeff i * q.coeff (i + (dq + 1 + j) - i) * x ^ (i + (dq + 1 + j)) else 0) = 0 := by
        calc _ = KField.finSum (dp - i) (fun _ => (0 : K)) := by
              apply KField.finSum_congr; intro j _
              rw [if_pos (by omega)]
              have : dq < i + (dq + 1 + j) - i := by omega
              rw [coeff_eq_zero_of_deg_lt this, KField.mul_zero, KField.zero_mul]
          _ = 0 := KField.finSum_zero_fn _
      rw [hz2, KField.add_zero]
      apply KField.finSum_congr; intro j hj
      rw [if_pos (by omega)]
      have : i + j - i = j := by omega
      rw [this]

theorem eval_pow (p : Poly K) (n : Nat) (x : K) : eval (p ^ n) x = (eval p x) ^ n := by
  induction n with
  | zero => exact eval_one x
  | succ n ih =>
    change eval (p ^ n * p) x = (eval p x) ^ n * eval p x
    rw [eval_mul, ih]

/-- Formal derivative of a polynomial. -/
def deriv (p : Poly K) : Poly K :=
  ⟨fun n => KField.ofNat (n + 1) * p.coeff (n + 1), by
    rcases p.fin_supp with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [hN (n + 1) (by omega), KField.mul_zero]⟩

theorem coeff_deriv (p : Poly K) (n : Nat) :
    (deriv p).coeff n = KField.ofNat (n + 1) * p.coeff (n + 1) := rfl

theorem deriv_add (p q : Poly K) : deriv (p + q) = deriv p + deriv q := by
  apply ext; intro n; rw [coeff_deriv, coeff_add, coeff_add, coeff_deriv, coeff_deriv, KField.left_distrib]

theorem deriv_mul (p q : Poly K) : deriv (p * q) = deriv p * q + p * deriv q := by
  apply ext; intro n
  rw [coeff_deriv, coeff_add, coeff_mul, coeff_mul, coeff_mul, KField.finSum_mul_left]
  have hsplit : KField.finSum (n + 2) (fun i => KField.ofNat (n + 1) * (p.coeff i * q.coeff (n + 1 - i))) =
      KField.finSum (n + 2) (fun i => (KField.ofNat i * p.coeff i) * q.coeff (n + 1 - i)) +
      KField.finSum (n + 2) (fun i => p.coeff i * (KField.ofNat (n + 1 - i) * q.coeff (n + 1 - i))) := by
    rw [← KField.finSum_add]
    apply KField.finSum_congr; intro i hi
    have hadd : (KField.ofNat (n + 1) : K) = KField.ofNat i + KField.ofNat (n + 1 - i) := by
      rw [← KField.ofNat_add]; congr 1; omega
    rw [hadd, KField.right_distrib]
    congr 1
    · exact (KField.mul_assoc _ _ _).symm
    · rw [← KField.mul_assoc, KField.mul_comm (KField.ofNat (n + 1 - i)) (p.coeff i), KField.mul_assoc]
  rw [hsplit]
  congr 1
  · rw [KField.finSum_succ_shift, KField.ofNat_zero, KField.zero_mul, KField.zero_mul, KField.zero_add]
    apply KField.finSum_congr; intro i hi
    rw [coeff_deriv]; congr 2; omega
  · rw [KField.finSum_succ, Nat.sub_self, KField.ofNat_zero, KField.zero_mul, KField.mul_zero, KField.add_zero]
    apply KField.finSum_congr; intro i hi
    rw [coeff_deriv]; congr 1
    have : n + 1 - i = (n - i) + 1 := by omega
    rw [this]

/-- Divisibility in Poly K. -/
def dvd (a b : Poly K) : Prop := ∃ q : Poly K, b = a * q

infixl:50 " ∣ₚ " => dvd

theorem dvd_refl (a : Poly K) : a ∣ₚ a := ⟨1, (mul_one a).symm⟩
theorem dvd_zero (a : Poly K) : a ∣ₚ 0 := ⟨0, (mul_zero a).symm⟩
theorem dvd_trans {a b c : Poly K} (h1 : a ∣ₚ b) (h2 : b ∣ₚ c) : a ∣ₚ c := by
  rcases h1 with ⟨q1, rfl⟩; rcases h2 with ⟨q2, rfl⟩; exact ⟨q1 * q2, mul_assoc _ _ _⟩
theorem dvd_mul_right (a b : Poly K) : a ∣ₚ a * b := ⟨b, rfl⟩
theorem dvd_mul_left (a b : Poly K) : b ∣ₚ a * b := ⟨a, mul_comm a b⟩
theorem dvd_add {a b c : Poly K} (h1 : a ∣ₚ b) (h2 : a ∣ₚ c) : a ∣ₚ (b + c) := by
  rcases h1 with ⟨q1, rfl⟩; rcases h2 with ⟨q2, rfl⟩; exact ⟨q1 + q2, (left_distrib _ _ _).symm⟩
theorem dvd_sub {a b c : Poly K} (h1 : a ∣ₚ b) (h2 : a ∣ₚ c) : a ∣ₚ (b - c) := by
  rcases h1 with ⟨q1, rfl⟩; rcases h2 with ⟨q2, rfl⟩; exact ⟨q1 - q2, (mul_sub _ _ _).symm⟩
theorem dvd_mul_of_dvd_left {a b c : Poly K} (h : a ∣ₚ b) : a ∣ₚ (b * c) := by
  rcases h with ⟨q, rfl⟩; exact ⟨q * c, mul_assoc _ _ _⟩
theorem dvd_mul_of_dvd_right {a b c : Poly K} (h : a ∣ₚ c) : a ∣ₚ (b * c) := by
  rw [mul_comm]; exact dvd_mul_of_dvd_left h

theorem C_dvd {a : K} (ha : a ≠ 0) (p : Poly K) : C a ∣ₚ p := by
  refine ⟨C (KField.inv a) * p, ?_⟩
  rw [← mul_assoc, ← C_mul_C, KField.mul_inv_cancel ha]
  exact (one_mul p).symm

/-- Euclidean division in Poly K. -/
theorem exists_divMod (a b : Poly K) (hb : b ≠ 0) :
    ∃ q r : Poly K, a = b * q + r ∧ (r = 0 ∨ deg r < deg b) := by
  suffices ∀ n (a : Poly K), deg a ≤ n → ∃ q r : Poly K, a = b * q + r ∧ (r = 0 ∨ deg r < deg b) from
    this (deg a) a (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro a ha
    by_cases hdb : deg b = 0
    · have hbC := eq_C_of_deg_zero hdb
      have hbc : b.coeff 0 ≠ 0 := by rw [← hdb]; exact leadCoeff_ne_zero hb
      have hda : deg a = 0 := Nat.eq_zero_of_le_zero ha
      have haC := eq_C_of_deg_zero hda
      refine ⟨C (a.coeff 0 / b.coeff 0), 0, ?_, Or.inl rfl⟩
      rw [add_zero]
      conv => rhs; lhs; rw [hbC]
      rw [← C_mul_C, KField.mul_comm, KField.div_mul_cancel hbc, ← haC]
    · by_cases ha0 : a = 0
      · exact ⟨0, 0, by rw [ha0, mul_zero, add_zero], Or.inl rfl⟩
      · exact ⟨0, a, by rw [mul_zero, zero_add], Or.inr (by omega)⟩
  | succ n ih =>
    intro a ha
    by_cases hlt : deg a < deg b
    · exact ⟨0, a, by rw [mul_zero, zero_add], Or.inr hlt⟩
    · by_cases ha0 : a = 0
      · exact ⟨0, 0, by rw [ha0, mul_zero, add_zero], Or.inl rfl⟩
      · by_cases hle : deg a ≤ n
        · exact ih a hle
        · have hdeg : deg a = n + 1 := by omega
          let k := deg a - deg b
          let c := a.coeff (deg a) / b.coeff (deg b)
          let term := monomial k c
          let a' := a - b * term
          have ha' : deg a' ≤ n := by
            rw [deg_le_iff]
            intro m hm
            rw [coeff_sub, mul_comm, monomial_mul_coeff]
            by_cases hmn : m = n + 1
            · subst hmn
              have hkm : k ≤ n + 1 := by omega
              rw [if_pos hkm]
              have hsub : n + 1 - k = deg b := by omega
              rw [hsub, ← hdeg, KField.div_mul_cancel (leadCoeff_ne_zero hb), KField.sub_self]
            · have hgt : deg a < m := by omega
              rw [coeff_eq_zero_of_deg_lt hgt]
              by_cases hkm : k ≤ m
              · rw [if_pos hkm]
                have hgtb : deg b < m - k := by omega
                rw [coeff_eq_zero_of_deg_lt hgtb, KField.mul_zero, KField.sub_zero]
              · rw [if_neg hkm, KField.sub_zero]
          rcases ih a' ha' with ⟨q, r, heq, hrem⟩
          refine ⟨term + q, r, ?_, hrem⟩
          rw [left_distrib, add_assoc, ← heq]
          apply ext; intro m
          rw [coeff_add, coeff_sub, KField.add_comm ((b * term).coeff m), KField.sub_eq_add_neg,
              KField.add_assoc, KField.add_left_neg, KField.add_zero]

/-- Root factor theorem: eval p x = 0 ↔ (X - C x) ∣ₚ p. -/
theorem root_iff_dvd (p : Poly K) (x : K) : eval p x = 0 ↔ (X - C x) ∣ₚ p := by
  have hlin_ne : (X - C x : Poly K) ≠ 0 := by
    intro h
    have := congrArg (fun f : Poly K => f.coeff 1) h
    rw [coeff_sub, coeff_X, if_pos rfl, coeff_C, if_neg (by omega), KField.sub_zero, coeff_zero] at this
    exact KField.one_ne_zero this
  have hlin_deg : deg (X - C x : Poly K) = 1 := by
    apply deg_eq_of_lead
    · rw [coeff_sub, coeff_X, if_pos rfl, coeff_C, if_neg (by omega), KField.sub_zero]; exact KField.one_ne_zero
    · intro n hn; rw [coeff_sub, coeff_X, if_neg (by omega), coeff_C, if_neg (by omega), KField.sub_zero]
  constructor
  · intro hev
    rcases exists_divMod p (X - C x) hlin_ne with ⟨q, r, hEq, hrem⟩
    have hr0 : r = 0 := by
      cases hrem with
      | inl h => exact h
      | inr hlt =>
        have hd0 : deg r = 0 := by omega
        have hrC := eq_C_of_deg_zero hd0
        have hval : eval p x = r.coeff 0 := by
          rw [hEq, eval_add, eval_mul, eval_sub, eval_X, eval_C, KField.sub_self, KField.zero_mul,
              KField.zero_add]
          conv => lhs; rw [hrC]
          rw [eval_C]
        rw [hev] at hval
        rw [hrC, ← hval]; apply ext; intro n; rw [coeff_C, coeff_zero]; split <;> rfl
    rw [hr0, add_zero] at hEq
    exact ⟨q, hEq⟩
  · rintro ⟨q, rfl⟩
    rw [eval_mul, eval_sub, eval_X, eval_C, KField.sub_self, KField.zero_mul]

/-- Bézout's identity in Poly K. -/
theorem exists_bezout (a b : Poly K) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ g u v : Poly K, g ≠ 0 ∧ g ∣ₚ a ∧ g ∣ₚ b ∧ g = u * a + v * b := by
  have hex : ∃ n, ∃ g u v : Poly K, g ≠ 0 ∧ deg g = n ∧ g = u * a + v * b := by
    cases h with
    | inl ha => exact ⟨deg a, a, 1, 0, ha, rfl, by rw [one_mul, zero_mul, add_zero]⟩
    | inr hb => exact ⟨deg b, b, 0, 1, hb, rfl, by rw [zero_mul, one_mul, zero_add]⟩
  have hmin : ∀ N, (∃ g u v : Poly K, g ≠ 0 ∧ deg g ≤ N ∧ g = u * a + v * b) →
      ∃ n, (∃ g u v : Poly K, g ≠ 0 ∧ deg g = n ∧ g = u * a + v * b) ∧
           (∀ m, m < n → ¬ ∃ g u v : Poly K, g ≠ 0 ∧ deg g = m ∧ g = u * a + v * b) := by
    intro N
    induction N with
    | zero =>
      rintro ⟨g, u, v, hg, hdg, hcomb⟩
      exact ⟨0, ⟨g, u, v, hg, Nat.eq_zero_of_le_zero hdg, hcomb⟩, fun m hm => by omega⟩
    | succ N ih =>
      intro hle
      by_cases hprev : ∃ g u v : Poly K, g ≠ 0 ∧ deg g ≤ N ∧ g = u * a + v * b
      · exact ih hprev
      · rcases hle with ⟨g, u, v, hg, hdg, hcomb⟩
        have hdeq : deg g = N + 1 := by
          by_cases h1 : deg g ≤ N
          · exact absurd ⟨g, u, v, hg, h1, hcomb⟩ hprev
          · omega
        refine ⟨N + 1, ⟨g, u, v, hg, hdeq, hcomb⟩, fun m hm ⟨g', u', v', hg', hdg', hcomb'⟩ => ?_⟩
        exact hprev ⟨g', u', v', hg', by omega, hcomb'⟩
  rcases hex with ⟨N, g0, u0, v0, hg0, hdg0, hcomb0⟩
  rcases hmin N ⟨g0, u0, v0, hg0, Nat.le_of_eq hdg0, hcomb0⟩ with ⟨n, ⟨g, u, v, hg, hdg, hcomb⟩, hminimal⟩
  refine ⟨g, u, v, hg, ?_, ?_, hcomb⟩
  · rcases exists_divMod a g hg with ⟨q, r, heq, hrem⟩
    cases hrem with
    | inl hr0 => rw [hr0, add_zero] at heq; exact ⟨q, heq⟩
    | inr hlt =>
      by_cases hr0 : r = 0
      · rw [hr0, add_zero] at heq; exact ⟨q, heq⟩
      · exfalso
        apply hminimal (deg r) (by omega)
        refine ⟨r, 1 - q * u, -(q * v), hr0, rfl, ?_⟩
        have h1 : r = a - g * q := by
          rw [heq]; apply ext; intro k
          rw [coeff_sub, coeff_add, KField.add_comm ((g * q).coeff k), KField.sub_eq_add_neg,
              KField.add_assoc, KField.add_right_neg, KField.add_zero]
        rw [h1, hcomb, mul_comm, left_distrib, ← mul_assoc, ← mul_assoc]
        rw [sub_mul, one_mul, neg_mul]
        apply ext; intro k
        rw [coeff_sub, coeff_add, coeff_add, coeff_sub, coeff_neg, KField.sub_eq_add_neg,
            KField.sub_eq_add_neg, KField.neg_add, KField.add_assoc]
  · rcases exists_divMod b g hg with ⟨q, r, heq, hrem⟩
    cases hrem with
    | inl hr0 => rw [hr0, add_zero] at heq; exact ⟨q, heq⟩
    | inr hlt =>
      by_cases hr0 : r = 0
      · rw [hr0, add_zero] at heq; exact ⟨q, heq⟩
      · exfalso
        apply hminimal (deg r) (by omega)
        refine ⟨r, -(q * u), 1 - q * v, hr0, rfl, ?_⟩
        have h1 : r = b - g * q := by
          rw [heq]; apply ext; intro k
          rw [coeff_sub, coeff_add, KField.add_comm ((g * q).coeff k), KField.sub_eq_add_neg,
              KField.add_assoc, KField.add_right_neg, KField.add_zero]
        rw [h1, hcomb, mul_comm, left_distrib, ← mul_assoc, ← mul_assoc]
        rw [sub_mul, one_mul, neg_mul]
        apply ext; intro k
        rw [coeff_sub, coeff_add, coeff_add, coeff_sub, coeff_neg, KField.sub_eq_add_neg,
            KField.sub_eq_add_neg, KField.neg_add, KField.add_comm (-(q * u * a).coeff k),
            KField.add_comm (b.coeff k), KField.add_assoc, KField.add_comm (-(q * v * b).coeff k),
            KField.add_assoc]

/-- Irreducibility in Poly K. -/
def Irreducible (f : Poly K) : Prop :=
  1 ≤ deg f ∧ ∀ a b : Poly K, f = a * b → deg a = 0 ∨ deg b = 0

theorem Irreducible.ne_zero {f : Poly K} (hf : Irreducible f) : f ≠ 0 := by
  intro h; have h1 := hf.1; rw [h, deg_zero] at h1; exact Nat.not_succ_le_zero 0 h1

theorem exists_irreducible_factor (p : Poly K) (hp : 1 ≤ deg p) :
    ∃ f : Poly K, Irreducible f ∧ f ∣ₚ p := by
  suffices ∀ n (p : Poly K), deg p ≤ n → 1 ≤ deg p → ∃ f : Poly K, Irreducible f ∧ f ∣ₚ p from
    this (deg p) p (Nat.le_refl _) hp
  intro n
  induction n with
  | zero => intro p hle hge; omega
  | succ n ih =>
    intro p hle hge
    by_cases hirr : Irreducible p
    · exact ⟨p, hirr, dvd_refl p⟩
    · have hfac : ∃ a b : Poly K, p = a * b ∧ 1 ≤ deg a ∧ 1 ≤ deg b := by
        apply Classical.byContradiction
        intro hno
        apply hirr
        refine ⟨hge, fun a b hab => ?_⟩
        by_cases ha : deg a = 0
        · exact Or.inl ha
        · by_cases hb : deg b = 0
          · exact Or.inr hb
          · exact absurd ⟨a, b, hab, by omega, by omega⟩ hno
      rcases hfac with ⟨a, b, hab, hda, hdb⟩
      have ha0 : a ≠ 0 := by intro h; rw [h, deg_zero] at hda; omega
      have hb0 : b ≠ 0 := by intro h; rw [h, deg_zero] at hdb; omega
      have hdm : deg p = deg a + deg b := by rw [hab, deg_mul ha0 hb0]
      rcases ih a (by omega) hda with ⟨f, hf, hfa⟩
      exact ⟨f, hf, dvd_trans hfa ⟨b, hab⟩⟩

theorem Irreducible.bezout_one {f a : Poly K} (hf : Irreducible f) (hndvd : ¬ (f ∣ₚ a)) :
    ∃ u v : Poly K, u * f + v * a = 1 := by
  rcases exists_bezout f a (Or.inl hf.ne_zero) with ⟨g, u, v, hg, hgf, hga, hcomb⟩
  rcases hgf with ⟨q, hfq⟩
  have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hfq; exact hf.ne_zero hfq
  cases hf.2 g q hfq with
  | inl hdg0 =>
    have hgC := eq_C_of_deg_zero hdg0
    have hgc : g.coeff 0 ≠ 0 := by rw [← hdg0]; exact leadCoeff_ne_zero hg
    refine ⟨C (KField.inv (g.coeff 0)) * u, C (KField.inv (g.coeff 0)) * v, ?_⟩
    rw [mul_assoc, mul_assoc, ← left_distrib, ← hcomb]
    conv => lhs; rhs; rw [hgC]
    rw [← C_mul_C, KField.inv_mul_cancel hgc]
    rfl
  | inr hdq0 =>
    exfalso
    apply hndvd
    have hqC := eq_C_of_deg_zero hdq0
    have hqc : q.coeff 0 ≠ 0 := by rw [← hdq0]; exact leadCoeff_ne_zero hq0
    have hfg : f ∣ₚ g := by
      refine ⟨C (KField.inv (q.coeff 0)), ?_⟩
      rw [hfq, mul_assoc]
      conv => rhs; rhs; lhs; rw [hqC]
      rw [← C_mul_C, KField.mul_inv_cancel hqc]
      exact (mul_one g).symm
    exact dvd_trans hfg hga

theorem Irreducible.dvd_mul {f a b : Poly K} (hf : Irreducible f) (h : f ∣ₚ a * b) :
    f ∣ₚ a ∨ f ∣ₚ b := by
  by_cases ha : f ∣ₚ a
  · exact Or.inl ha
  · right
    rcases hf.bezout_one ha with ⟨u, v, huv⟩
    have h1 : (u * f + v * a) * b = b := by rw [huv, one_mul]
    rw [right_distrib, mul_assoc, mul_assoc] at h1
    rw [← h1]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right f b)) (dvd_mul_of_dvd_right h)

theorem Irreducible.dvd_pow {f a : Poly K} (hf : Irreducible f) {n : Nat} (h : f ∣ₚ a ^ n) :
    f ∣ₚ a := by
  induction n with
  | zero =>
    change f ∣ₚ (1 : Poly K) at h
    rcases h with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hq
      have := congrArg (fun p : Poly K => p.coeff 0) hq
      rw [coeff_one, if_pos rfl, coeff_zero] at this
      exact KField.one_ne_zero this
    have h1 : deg (1 : Poly K) = deg f + deg q := by rw [hq, deg_mul hf.ne_zero hq0]
    have hd1 : deg (1 : Poly K) = 0 := deg_C 1
    have := hf.1
    omega
  | succ n ih =>
    cases hf.dvd_mul h with
    | inl h1 => exact ih h1
    | inr h2 => exact h2

theorem pow_zero (p : Poly K) : p ^ 0 = 1 := rfl
theorem pow_succ (p : Poly K) (n : Nat) : p ^ (n + 1) = p ^ n * p := rfl
theorem pow_one (p : Poly K) : p ^ 1 = p := one_mul p

theorem pow_add (p : Poly K) (m n : Nat) : p ^ (m + n) = p ^ m * p ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, pow_succ, ih, pow_succ, mul_assoc]

theorem pow_ne_zero {p : Poly K} (hp : p ≠ 0) (n : Nat) : p ^ n ≠ 0 := by
  induction n with
  | zero =>
    intro h
    have := congrArg (fun q : Poly K => q.coeff 0) h
    rw [pow_zero, coeff_one, if_pos rfl, coeff_zero] at this
    exact KField.one_ne_zero this
  | succ n ih => exact mul_ne_zero ih hp

theorem deg_pow {p : Poly K} (hp : p ≠ 0) (n : Nat) : deg (p ^ n) = n * deg p := by
  induction n with
  | zero => rw [pow_zero, Nat.zero_mul]; exact deg_C 1
  | succ n ih =>
    rw [pow_succ, deg_mul (pow_ne_zero hp n) hp, ih, Nat.succ_mul]

theorem linear_ne_zero (x : K) : (X - C x : Poly K) ≠ 0 := by
  intro h
  have := congrArg (fun f : Poly K => f.coeff 1) h
  rw [coeff_sub, coeff_X, if_pos rfl, coeff_C, if_neg (by omega), KField.sub_zero, coeff_zero] at this
  exact KField.one_ne_zero this

theorem linear_deg (x : K) : deg (X - C x : Poly K) = 1 := by
  apply deg_eq_of_lead
  · rw [coeff_sub, coeff_X, if_pos rfl, coeff_C, if_neg (by omega), KField.sub_zero]
    exact KField.one_ne_zero
  · intro n hn
    rw [coeff_sub, coeff_X, if_neg (by omega), coeff_C, if_neg (by omega), KField.sub_zero]

theorem linear_irred (x : K) : Irreducible (X - C x : Poly K) := by
  refine ⟨by rw [linear_deg]; omega, fun a b hab => ?_⟩
  have ha : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; exact linear_ne_zero x hab
  have hb : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact linear_ne_zero x hab
  have hd : 1 = deg a + deg b := by rw [← linear_deg x, hab, deg_mul ha hb]
  omega

theorem Irreducible.pow_dvd_mul_cancel {f g h : Poly K} (hf : Irreducible f)
    (hndvd : ¬ (f ∣ₚ g)) {e : Nat} (hdvd : (f ^ e) ∣ₚ g * h) : (f ^ e) ∣ₚ h := by
  induction e generalizing h with
  | zero => exact ⟨h, (one_mul h).symm⟩
  | succ e ih =>
    have hf1 : f ∣ₚ g * h := dvd_trans ⟨f ^ e, by rw [pow_succ, mul_comm]⟩ hdvd
    have hfh : f ∣ₚ h := (hf.dvd_mul hf1).resolve_left hndvd
    rcases hfh with ⟨h', rfl⟩
    rcases hdvd with ⟨q, hq⟩
    have hq' : g * h' = f ^ e * q := by
      apply mul_left_cancel hf.ne_zero
      calc f * (g * h') = g * (f * h') := by rw [← mul_assoc, mul_comm f g, mul_assoc]
        _ = (f ^ e * f) * q := hq
        _ = f * (f ^ e * q) := by rw [mul_comm (f ^ e) f, mul_assoc]
    rcases ih ⟨q, hq'⟩ with ⟨q', hq''⟩
    exact ⟨q', by rw [hq'', pow_succ, mul_comm (f ^ e) f, mul_assoc]⟩

theorem dvd_of_all_irred_pow_dvd {a b : Poly K} (hb : b ≠ 0)
    (h : ∀ f : Poly K, Irreducible f → ∀ e : Nat, (f ^ e) ∣ₚ b → (f ^ e) ∣ₚ a) : b ∣ₚ a := by
  suffices ∀ n (a b : Poly K), deg b ≤ n → b ≠ 0 →
      (∀ f : Poly K, Irreducible f → ∀ e : Nat, (f ^ e) ∣ₚ b → (f ^ e) ∣ₚ a) → b ∣ₚ a from
    this (deg b) a b (Nat.le_refl _) hb h
  intro n
  induction n with
  | zero =>
    intro a b hdb hb0 _
    have hd0 : deg b = 0 := Nat.eq_zero_of_le_zero hdb
    have hbc : b.coeff 0 ≠ 0 := by rw [← hd0]; exact leadCoeff_ne_zero hb0
    rw [eq_C_of_deg_zero hd0]
    exact C_dvd hbc a
  | succ n ih =>
    intro a b hdb hb0 hall
    by_cases hd0 : deg b = 0
    · have hbc : b.coeff 0 ≠ 0 := by rw [← hd0]; exact leadCoeff_ne_zero hb0
      rw [eq_C_of_deg_zero hd0]
      exact C_dvd hbc a
    · rcases exists_irreducible_factor b (by omega) with ⟨f, hf, ⟨b', hb'⟩⟩
      have hb'0 : b' ≠ 0 := by intro hz; rw [hz, mul_zero] at hb'; exact hb0 hb'
      have hdegb' : deg b' ≤ n := by
        have hdm : deg b = deg f + deg b' := by rw [hb', deg_mul hf.ne_zero hb'0]
        have := hf.1; omega
      have hfa : f ∣ₚ a := by
        have h1 := hall f hf 1 (by rw [pow_one]; exact ⟨b', hb'⟩)
        rw [pow_one] at h1; exact h1
      rcases hfa with ⟨a', ha'⟩
      have hb'a' : b' ∣ₚ a' := by
        apply ih a' b' hdegb' hb'0
        intro g hg e hgb'
        by_cases hgf : g ∣ₚ f
        · rcases hgf with ⟨c, hc⟩
          have hc0 : c ≠ 0 := by intro hz; rw [hz, mul_zero] at hc; exact hf.ne_zero hc
          have hdc : deg c = 0 := by
            cases hf.2 g c hc with
            | inl hdg0 => have := hg.1; omega
            | inr hdc0 => exact hdc0
          have hcc : c.coeff 0 ≠ 0 := by rw [← hdc]; exact leadCoeff_ne_zero hc0
          have hge1b : (g ^ (e + 1)) ∣ₚ b := by
            rcases hgb' with ⟨q, hq⟩
            refine ⟨c * q, ?_⟩
            rw [hb', hc, hq, pow_succ]
            rw [mul_assoc, ← mul_assoc c, mul_comm c (g ^ e), mul_assoc (g ^ e), ← mul_assoc,
                mul_comm g (g ^ e), mul_assoc]
          rcases hall g hg (e + 1) hge1b with ⟨q, hq⟩
          rw [ha', hc, pow_succ] at hq
          have hcancel : c * a' = g ^ e * q := by
            apply mul_left_cancel hg.ne_zero
            calc g * (c * a') = g * c * a' := (mul_assoc _ _ _).symm
              _ = g ^ e * g * q := hq
              _ = g * (g ^ e * q) := by rw [mul_comm (g ^ e) g, mul_assoc]
          have hinv : C (KField.inv (c.coeff 0)) * c = 1 := by
            conv => lhs; rhs; rw [eq_C_of_deg_zero hdc]
            rw [← C_mul_C, KField.inv_mul_cancel hcc]; rfl
          refine ⟨C (KField.inv (c.coeff 0)) * q, ?_⟩
          calc a' = 1 * a' := (one_mul _).symm
            _ = C (KField.inv (c.coeff 0)) * c * a' := by rw [hinv]
            _ = C (KField.inv (c.coeff 0)) * (c * a') := mul_assoc _ _ _
            _ = C (KField.inv (c.coeff 0)) * (g ^ e * q) := by rw [hcancel]
            _ = g ^ e * (C (KField.inv (c.coeff 0)) * q) := by
                rw [← mul_assoc, mul_comm (C _) (g ^ e), mul_assoc]
        · have hgeb : (g ^ e) ∣ₚ b := by rw [hb']; exact dvd_mul_of_dvd_right hgb'
          have hgea : (g ^ e) ∣ₚ f * a' := by rw [← ha']; exact hall g hg e hgeb
          exact hg.pow_dvd_mul_cancel hgf hgea
      rcases hb'a' with ⟨q, hq⟩
      exact ⟨q, by rw [ha', hb', hq, mul_assoc]⟩

end Poly

/-! ### Part 3A: Quotient Fields Q[x]/(f), mapPoly, Separability, and Valuation Bridge -/

structure IrredPoly where
  p : Poly Q
  irred : Poly.Irreducible p

def modEquiv (f : Poly Q) (a b : Poly Q) : Prop := f ∣ₚ (a - b)

theorem modEquiv_refl (f a : Poly Q) : modEquiv f a a := by
  unfold modEquiv; rw [Poly.sub_self]; exact Poly.dvd_zero f

theorem modEquiv_symm {f a b : Poly Q} (h : modEquiv f a b) : modEquiv f b a := by
  rcases h with ⟨q, hq⟩
  refine ⟨-q, ?_⟩
  rw [Poly.mul_neg, ← hq]
  apply Poly.ext; intro n
  rw [Poly.coeff_sub, Poly.coeff_neg, Poly.coeff_sub, KField.sub_eq_add_neg, KField.sub_eq_add_neg,
      KField.neg_add, KField.neg_neg, KField.add_comm]

theorem modEquiv_trans {f a b c : Poly Q} (h1 : modEquiv f a b) (h2 : modEquiv f b c) :
    modEquiv f a c := by
  have hsum : f ∣ₚ ((a - b) + (b - c)) := Poly.dvd_add h1 h2
  have heq : (a - b) + (b - c) = a - c := by
    apply Poly.ext; intro n
    rw [Poly.coeff_add, Poly.coeff_sub, Poly.coeff_sub, Poly.coeff_sub,
        KField.sub_eq_add_neg, KField.sub_eq_add_neg, KField.sub_eq_add_neg,
        KField.add_assoc, ← KField.add_assoc (-b.coeff n), KField.add_left_neg, KField.zero_add]
  rw [heq] at hsum; exact hsum

def modSetoid (f : Poly Q) : Setoid (Poly Q) where
  r := modEquiv f
  iseqv := ⟨modEquiv_refl f, modEquiv_symm, modEquiv_trans⟩

def QuotField (F : IrredPoly) : Type := Quotient (modSetoid F.p)

namespace QuotField

def bar (F : IrredPoly) (p : Poly Q) : QuotField F := Quotient.mk (modSetoid F.p) p

theorem bar_eq_iff (F : IrredPoly) {a b : Poly Q} : bar F a = bar F b ↔ F.p ∣ₚ (a - b) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem bar_eq_zero_iff (F : IrredPoly) {a : Poly Q} : bar F a = bar F 0 ↔ F.p ∣ₚ a := by
  rw [bar_eq_iff]
  have hsub : a - 0 = a := by apply Poly.ext; intro n; exact KField.sub_zero _
  rw [hsub]

def add (F : IrredPoly) : QuotField F → QuotField F → QuotField F :=
  Quotient.lift₂ (fun a b => bar F (a + b)) (by
    intro a1 b1 a2 b2 ha hb
    apply Quotient.sound
    have heq : (a1 + b1) - (a2 + b2) = (a1 - a2) + (b1 - b2) := by
      apply Poly.ext; intro n
      rw [Poly.coeff_sub, Poly.coeff_add, Poly.coeff_add, Poly.coeff_add, Poly.coeff_sub, Poly.coeff_sub,
          KField.sub_eq_add_neg, KField.sub_eq_add_neg, KField.sub_eq_add_neg, KField.neg_add]
      rw [KField.add_assoc, ← KField.add_assoc (b1.coeff n), KField.add_comm (b1.coeff n) (-a2.coeff n),
          KField.add_assoc (-a2.coeff n), ← KField.add_assoc]
    change F.p ∣ₚ ((a1 + b1) - (a2 + b2))
    rw [heq]; exact Poly.dvd_add ha hb)

def neg (F : IrredPoly) : QuotField F → QuotField F :=
  Quotient.lift (fun a => bar F (-a)) (by
    intro a1 a2 ha
    apply Quotient.sound
    have heq : (-a1) - (-a2) = -(a1 - a2) := by
      apply Poly.ext; intro n
      rw [Poly.coeff_sub, Poly.coeff_neg, Poly.coeff_neg, Poly.coeff_neg, Poly.coeff_sub,
          KField.sub_eq_add_neg, KField.sub_eq_add_neg, KField.neg_add]
    change F.p ∣ₚ ((-a1) - (-a2))
    rw [heq]
    rcases ha with ⟨q, hq⟩
    exact ⟨-q, by rw [Poly.mul_neg, hq]⟩)

def mul (F : IrredPoly) : QuotField F → QuotField F → QuotField F :=
  Quotient.lift₂ (fun a b => bar F (a * b)) (by
    intro a1 b1 a2 b2 ha hb
    apply Quotient.sound
    have heq : a1 * b1 - a2 * b2 = (a1 - a2) * b1 + a2 * (b1 - b2) := by
      rw [Poly.sub_mul, Poly.mul_sub]
      apply Poly.ext; intro n
      rw [Poly.coeff_add, Poly.coeff_sub, Poly.coeff_sub, Poly.coeff_sub,
          KField.sub_eq_add_neg, KField.sub_eq_add_neg, KField.sub_eq_add_neg,
          KField.add_assoc, ← KField.add_assoc (-(a2 * b1).coeff n), KField.add_left_neg, KField.zero_add]
    change F.p ∣ₚ (a1 * b1 - a2 * b2)
    rw [heq]; exact Poly.dvd_add (Poly.dvd_mul_of_dvd_left ha) (Poly.dvd_mul_of_dvd_right hb))

noncomputable def invRaw (F : IrredPoly) (a : Poly Q) : Poly Q :=
  letI := Classical.propDecidable (F.p ∣ₚ a)
  if h : F.p ∣ₚ a then 0
  else Classical.choose (Classical.choose_spec (F.irred.bezout_one h))

theorem invRaw_spec (F : IrredPoly) {a : Poly Q} (h : ¬ (F.p ∣ₚ a)) :
    F.p ∣ₚ (a * invRaw F a - 1) := by
  unfold invRaw
  simp only [h, dite_false]
  let u := Classical.choose (F.irred.bezout_one h)
  let v := Classical.choose (Classical.choose_spec (F.irred.bezout_one h))
  have huv : u * F.p + v * a = 1 := Classical.choose_spec (Classical.choose_spec (F.irred.bezout_one h))
  refine ⟨-u, ?_⟩
  rw [Poly.mul_neg, Poly.mul_comm a v]
  have h1 : v * a - 1 = -(u * F.p) := by
    rw [← huv]
    apply Poly.ext; intro n
    rw [Poly.coeff_sub, Poly.coeff_add, Poly.coeff_neg, KField.sub_eq_add_neg, KField.neg_add,
        KField.add_comm (-(u * F.p).coeff n), ← KField.add_assoc, KField.add_right_neg, KField.zero_add]
  rw [h1, Poly.mul_comm]

noncomputable def inv (F : IrredPoly) : QuotField F → QuotField F :=
  Quotient.lift (fun a => bar F (invRaw F a)) (by
    intro a1 a2 ha
    apply Quotient.sound
    change F.p ∣ₚ (invRaw F a1 - invRaw F a2)
    by_cases h1 : F.p ∣ₚ a1
    · have h2 : F.p ∣ₚ a2 := by
        have hsub : a2 = a1 - (a1 - a2) := by
          apply Poly.ext; intro n
          rw [Poly.coeff_sub, Poly.coeff_sub, KField.sub_eq_add_neg, KField.sub_eq_add_neg,
              KField.neg_add, KField.neg_neg, KField.add_comm (-(a1.coeff n)), ← KField.add_assoc,
              KField.add_comm (a1.coeff n) (a2.coeff n), KField.add_assoc, KField.add_right_neg, KField.add_zero]
        rw [hsub]; exact Poly.dvd_sub h1 ha
      unfold invRaw; simp only [h1, h2, dite_true, Poly.sub_self]; exact Poly.dvd_zero F.p
    · have h2 : ¬ (F.p ∣ₚ a2) := by
        intro hd2; apply h1
        have hadd : a1 = (a1 - a2) + a2 := by
          apply Poly.ext; intro n
          rw [Poly.coeff_add, Poly.coeff_sub, KField.sub_eq_add_neg, KField.add_assoc,
              KField.add_left_neg, KField.add_zero]
        rw [hadd]; exact Poly.dvd_add ha hd2
      have hm1 := invRaw_spec F h1
      have hm2 := invRaw_spec F h2
      have hmul : F.p ∣ₚ (a1 * (invRaw F a1 - invRaw F a2)) := by
        have heq : a1 * (invRaw F a1 - invRaw F a2) =
                   (a1 * invRaw F a1 - 1) - (a2 * invRaw F a2 - 1) - (a1 - a2) * invRaw F a2 := by
          rw [Poly.mul_sub, Poly.sub_mul]
          apply Poly.ext; intro n
          simp only [Poly.coeff_sub, KField.sub_eq_add_neg, KField.neg_add, KField.neg_neg]
          have hcancel : ∀ x y z w : Q,
              ((x + -w) + (-y + w)) + (-z + y) = x + -z := by
            intro x y z w
            calc ((x + -w) + (-y + w)) + (-z + y)
                = (x + (-y + (-w + w))) + (-z + y) := by
                    rw [KField.add_assoc x, ← KField.add_assoc (-w), KField.add_comm (-w) (-y),
                        KField.add_assoc (-y)]
              _ = (x + -y) + (y + -z) := by rw [KField.add_left_neg, KField.add_zero, KField.add_comm (-z) y]
              _ = x + ((-y + y) + -z) := by rw [KField.add_assoc, ← KField.add_assoc (-y)]
              _ = x + -z := by rw [KField.add_left_neg, KField.zero_add]
          exact (hcancel _ _ _ _).symm
        rw [heq]
        exact Poly.dvd_sub (Poly.dvd_sub hm1 hm2) (Poly.dvd_mul_of_dvd_left ha)
      exact (F.irred.dvd_mul hmul).resolve_left h1)

noncomputable instance (F : IrredPoly) : KField (QuotField F) where
  zero := bar F 0
  one := bar F 1
  add := add F
  neg := neg F
  mul := mul F
  inv := inv F
  add_assoc_raw := fun a b c => Quotient.inductionOn₃ a b c fun x y z =>
    congrArg (bar F) (Poly.add_assoc x y z)
  add_comm_raw := fun a b => Quotient.inductionOn₂ a b fun x y =>
    congrArg (bar F) (Poly.add_comm x y)
  zero_add_raw := fun a => Quotient.inductionOn a fun x =>
    congrArg (bar F) (Poly.zero_add x)
  add_left_neg_raw := fun a => Quotient.inductionOn a fun x =>
    congrArg (bar F) (Poly.add_left_neg x)
  mul_assoc_raw := fun a b c => Quotient.inductionOn₃ a b c fun x y z =>
    congrArg (bar F) (Poly.mul_assoc x y z)
  mul_comm_raw := fun a b => Quotient.inductionOn₂ a b fun x y =>
    congrArg (bar F) (Poly.mul_comm x y)
  one_mul_raw := fun a => Quotient.inductionOn a fun x =>
    congrArg (bar F) (Poly.one_mul x)
  left_distrib_raw := fun a b c => Quotient.inductionOn₃ a b c fun x y z =>
    congrArg (bar F) (Poly.left_distrib x y z)
  one_ne_zero_raw := by
    intro h
    have hd : F.p ∣ₚ (1 : Poly Q) := (bar_eq_zero_iff F).mp h
    rcases hd with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by
      intro hz; rw [hz, Poly.mul_zero] at hq
      have := congrArg (fun p : Poly Q => p.coeff 0) hq
      rw [Poly.coeff_one, if_pos rfl, Poly.coeff_zero] at this
      exact KField.one_ne_zero this
    have hdm : Poly.deg (1 : Poly Q) = Poly.deg F.p + Poly.deg q := by
      rw [hq, Poly.deg_mul F.irred.ne_zero hq0]
    have hd1 : Poly.deg (1 : Poly Q) = 0 := Poly.deg_C 1
    have := F.irred.1; omega
  mul_inv_cancel_raw := by
    intro a ha
    refine Quotient.inductionOn a (fun x hx => ?_) ha
    have hnd : ¬ (F.p ∣ₚ x) := fun hd => hx ((bar_eq_zero_iff F).mpr hd)
    exact Quotient.sound (invRaw_spec F hnd)
  inv_zero_raw := by
    show bar F (invRaw F 0) = bar F 0
    unfold invRaw
    have h0 : F.p ∣ₚ (0 : Poly Q) := Poly.dvd_zero F.p
    simp only [h0, dite_true]

theorem bar_zero (F : IrredPoly) : bar F 0 = 0 := rfl
theorem bar_one (F : IrredPoly) : bar F 1 = 1 := rfl
theorem bar_add (F : IrredPoly) (a b : Poly Q) : bar F (a + b) = bar F a + bar F b := rfl
theorem bar_neg (F : IrredPoly) (a : Poly Q) : bar F (-a) = -(bar F a) := rfl
theorem bar_sub (F : IrredPoly) (a b : Poly Q) : bar F (a - b) = bar F a - bar F b := rfl
theorem bar_mul (F : IrredPoly) (a b : Poly Q) : bar F (a * b) = bar F a * bar F b := rfl

theorem bar_pow (F : IrredPoly) (a : Poly Q) (n : Nat) : bar F (a ^ n) = (bar F a) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Poly.pow_succ, bar_mul, ih]; rfl

theorem bar_ofNat (F : IrredPoly) (n : Nat) :
    (KField.ofNat n : QuotField F) = bar F (Poly.C (KField.ofNat n)) := by
  induction n with
  | zero =>
    show bar F 0 = bar F (Poly.C 0)
    congr 1; apply Poly.ext; intro k; rw [Poly.coeff_zero, Poly.coeff_C]; split <;> rfl
  | succ n ih =>
    rw [KField.ofNat, ih]
    show bar F (Poly.C (KField.ofNat n) + Poly.C 1) = bar F (Poly.C (KField.ofNat n + 1))
    rw [← Poly.C_add]

noncomputable instance (F : IrredPoly) : CharZeroField (QuotField F) where
  ofNat_ne_zero := by
    intro n hn h
    rw [bar_ofNat] at h
    have hd : F.p ∣ₚ Poly.C (KField.ofNat n) := (bar_eq_zero_iff F).mp h
    rcases hd with ⟨q, hq⟩
    have hne : (KField.ofNat n : Q) ≠ 0 := CharZeroField.ofNat_ne_zero n hn
    have hq0 : q ≠ 0 := by
      intro hz; rw [hz, Poly.mul_zero] at hq
      have := congrArg (fun p : Poly Q => p.coeff 0) hq
      rw [Poly.coeff_C, if_pos rfl, Poly.coeff_zero] at this
      exact hne this
    have hdm : Poly.deg (Poly.C (KField.ofNat n : Q)) = Poly.deg F.p + Poly.deg q := by
      rw [hq, Poly.deg_mul F.irred.ne_zero hq0]
    rw [Poly.deg_C] at hdm
    have := F.irred.1; omega

theorem bar_C_eq_embed (F : IrredPoly) (a : Q) : bar F (Poly.C a) = Q.embed a := by
  refine Quotient.inductionOn a fun x => ?_
  let qx : Q := Quotient.mk QSetoid x
  show bar F (Poly.C qx) = (KField.ofInt x.num : QuotField F) / KField.ofNat x.den
  have hdx : (KField.ofNat x.den : QuotField F) ≠ 0 :=
    CharZeroField.ofNat_ne_zero x.den (by have := x.den_pos; omega)
  symm; rw [KField.div_eq_iff hdx]
  have hofInt : ∀ z : Int, (KField.ofInt z : QuotField F) = bar F (Poly.C (KField.ofInt z)) := by
    intro z; cases z with
    | ofNat m => exact bar_ofNat F m
    | negSucc m =>
      show -(KField.ofNat (m + 1) : QuotField F) = bar F (Poly.C (-(KField.ofNat (m + 1) : Q)))
      rw [bar_ofNat, ← bar_neg]
      congr 1; apply Poly.ext; intro n
      rw [Poly.coeff_neg, Poly.coeff_C, Poly.coeff_C]; split <;> simp [KField.neg_zero]
  rw [hofInt, bar_ofNat, ← bar_mul, ← Poly.C_mul_C]
  congr 2
  have hnum : (KField.ofInt x.num : Q) = Q.ofInt x.num := by
    cases x.num with
    | ofNat m => exact Q.ofNat_eq m
    | negSucc m =>
      show -(KField.ofNat (m + 1) : Q) = Q.ofInt (Int.negSucc m)
      rw [Q.ofNat_eq]
      apply Quotient.sound
      change QRaw.equiv (Q.negRaw ⟨((m + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩)
                        ⟨Int.negSucc m, 1, Nat.zero_lt_one⟩
      unfold QRaw.equiv Q.negRaw; simp; omega
  rw [hnum, Q.ofNat_eq]
  apply Quotient.sound
  change QRaw.equiv ⟨x.num, 1, Nat.zero_lt_one⟩ (Q.mulRaw x ⟨(x.den : Int), 1, Nat.zero_lt_one⟩)
  unfold QRaw.equiv Q.mulRaw; simp [Int.mul_comm]

end QuotField

/-- Map a polynomial over Q to a polynomial over any CharZeroField K. -/
def mapPoly {K : Type} [CharZeroField K] (p : Poly Q) : Poly K :=
  ⟨fun n => Q.embed (p.coeff n), by
    rcases p.fin_supp with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [hN n hn, Q.embed_zero]⟩

namespace mapPoly

variable {K : Type} [CharZeroField K]

theorem coeff (p : Poly Q) (n : Nat) : (mapPoly (K := K) p).coeff n = Q.embed (p.coeff n) := rfl

theorem zero : mapPoly (K := K) 0 = 0 := by
  apply Poly.ext; intro n; exact Q.embed_zero

theorem one : mapPoly (K := K) 1 = 1 := by
  apply Poly.ext; intro n
  rw [coeff, Poly.coeff_one, Poly.coeff_one]
  split
  · exact Q.embed_one
  · exact Q.embed_zero

theorem C (a : Q) : mapPoly (K := K) (Poly.C a) = Poly.C (Q.embed a) := by
  apply Poly.ext; intro n
  rw [coeff, Poly.coeff_C, Poly.coeff_C]
  split
  · rfl
  · exact Q.embed_zero

theorem X : mapPoly (K := K) Poly.X = Poly.X := by
  apply Poly.ext; intro n
  rw [coeff, Poly.coeff_X, Poly.coeff_X]
  split
  · exact Q.embed_one
  · exact Q.embed_zero

theorem add (p q : Poly Q) : mapPoly (K := K) (p + q) = mapPoly p + mapPoly q := by
  apply Poly.ext; intro n; exact Q.embed_add _ _

theorem sub (p q : Poly Q) : mapPoly (K := K) (p - q) = mapPoly p - mapPoly q := by
  apply Poly.ext; intro n; exact Q.embed_sub _ _

theorem mul (p q : Poly Q) : mapPoly (K := K) (p * q) = mapPoly p * mapPoly q := by
  apply Poly.ext; intro n
  rw [coeff, Poly.coeff_mul, Poly.coeff_mul]
  have hsum : ∀ m (f : Nat → Q), Q.embed (K := K) (KField.finSum m f) = KField.finSum m (fun i => Q.embed (f i)) := by
    intro m f; induction m with
    | zero => exact Q.embed_zero
    | succ m ih => rw [KField.finSum_succ, Q.embed_add, ih, KField.finSum_succ]
  rw [hsum]
  exact KField.finSum_congr (fun i _ => Q.embed_mul _ _)

theorem pow (p : Poly Q) (n : Nat) : mapPoly (K := K) (p ^ n) = (mapPoly p) ^ n := by
  induction n with
  | zero => exact one
  | succ n ih => rw [Poly.pow_succ, mul, ih, Poly.pow_succ]

theorem deriv (p : Poly Q) : mapPoly (K := K) (Poly.deriv p) = Poly.deriv (mapPoly p) := by
  apply Poly.ext; intro n
  rw [coeff, Poly.coeff_deriv, Poly.coeff_deriv, coeff, Q.embed_mul, Q.embed_ofNat]

theorem dvd_of_dvd {a b : Poly Q} (h : a ∣ₚ b) : mapPoly (K := K) a ∣ₚ mapPoly (K := K) b := by
  rcases h with ⟨q, rfl⟩; exact ⟨mapPoly q, mul a q⟩

theorem eval_barX (F : IrredPoly) (p : Poly Q) :
    Poly.eval (mapPoly (K := QuotField F) p) (QuotField.bar F Poly.X) = QuotField.bar F p := by
  have hpoly : ∀ N (p : Poly Q), (∀ n, N ≤ n → p.coeff n = 0) →
      QuotField.bar F p = KField.finSum N (fun i => Q.embed (p.coeff i) * (QuotField.bar F Poly.X) ^ i) := by
    intro N
    induction N with
    | zero =>
      intro p h0
      have hp0 : p = 0 := by apply Poly.ext; intro n; exact h0 n (Nat.zero_le n)
      rw [hp0]; rfl
    | succ N ih =>
      intro p hN
      let p' : Poly Q := p - Poly.C (p.coeff N) * Poly.X ^ N
      have hp' : ∀ n, N ≤ n → p'.coeff n = 0 := by
        intro n hn
        rw [Poly.coeff_sub, Poly.C_mul, Poly.X_pow_eq_monomial, Poly.coeff_monomial]
        by_cases hne : n = N
        · subst hne; rw [if_pos rfl, KField.mul_one, KField.sub_self]
        · rw [if_neg hne, KField.mul_zero, KField.sub_zero]; exact hN n (by omega)
      have hdecomp : p = p' + Poly.C (p.coeff N) * Poly.X ^ N := by
        apply Poly.ext; intro n
        rw [Poly.coeff_add, Poly.coeff_sub, KField.sub_eq_add_neg, KField.add_assoc,
            KField.add_left_neg, KField.add_zero]
      have hcoeff_lt : ∀ i, i < N → p'.coeff i = p.coeff i := by
        intro i hi
        rw [Poly.coeff_sub, Poly.C_mul, Poly.X_pow_eq_monomial, Poly.coeff_monomial,
            if_neg (by omega), KField.mul_zero, KField.sub_zero]
      conv => lhs; rw [hdecomp]
      rw [QuotField.bar_add, QuotField.bar_mul, QuotField.bar_C_eq_embed, QuotField.bar_pow,
          ih p' hp', KField.finSum_succ]
      congr 1
      exact KField.finSum_congr (fun i hi => by rw [hcoeff_lt i hi])
  have hdeg : Poly.deg (mapPoly (K := QuotField F) p) < Poly.deg p + 1 := by
    have hle : Poly.deg (mapPoly (K := QuotField F) p) ≤ Poly.deg p := by
      rw [Poly.deg_le_iff]; intro n hn
      rw [coeff, Poly.coeff_eq_zero_of_deg_lt hn, Q.embed_zero]
    omega
  rw [Poly.eval_eq_finSum hdeg]
  exact (hpoly (Poly.deg p + 1) p (fun n hn => Poly.coeff_eq_zero_of_deg_lt (by omega))).symm

theorem eval_barX_eq_zero_iff (F : IrredPoly) (p : Poly Q) :
    Poly.eval (mapPoly (K := QuotField F) p) (QuotField.bar F Poly.X) = 0 ↔ F.p ∣ₚ p := by
  rw [eval_barX]; exact QuotField.bar_eq_zero_iff F

/-- Separability of irreducible polynomials over Q (char 0). -/
theorem eval_deriv_barX_ne_zero (F : IrredPoly) :
    Poly.eval (Poly.deriv (mapPoly (K := QuotField F) F.p)) (QuotField.bar F Poly.X) ≠ 0 := by
  intro hdvd
  rw [← deriv, eval_barX_eq_zero_iff] at hdvd
  rcases hdvd with ⟨q, hq⟩
  have hd_ne : Poly.deriv F.p ≠ 0 := by
    intro hz
    have hd1 : 1 ≤ Poly.deg F.p := F.irred.1
    have hcoeff := congrArg (fun p : Poly Q => p.coeff (Poly.deg F.p - 1)) hz
    rw [Poly.coeff_deriv, Poly.coeff_zero] at hcoeff
    have hsub : Poly.deg F.p - 1 + 1 = Poly.deg F.p := by omega
    rw [hsub] at hcoeff
    have hne1 : (KField.ofNat (Poly.deg F.p) : Q) ≠ 0 := CharZeroField.ofNat_ne_zero _ (by omega)
    have hne2 : F.p.coeff (Poly.deg F.p) ≠ 0 := Poly.leadCoeff_ne_zero F.irred.ne_zero
    exact KField.mul_ne_zero hne1 hne2 hcoeff
  have hq0 : q ≠ 0 := by intro hz; rw [hz, Poly.mul_zero] at hq; exact hd_ne hq
  have hdeg_deriv : Poly.deg (Poly.deriv F.p) < Poly.deg F.p := by
    have hd1 : 1 ≤ Poly.deg F.p := F.irred.1
    have hle : Poly.deg (Poly.deriv F.p) ≤ Poly.deg F.p - 1 := by
      rw [Poly.deg_le_iff]; intro n hn
      rw [Poly.coeff_deriv, Poly.coeff_eq_zero_of_deg_lt (by omega), KField.mul_zero]
    omega
  have hdm : Poly.deg (Poly.deriv F.p) = Poly.deg F.p + Poly.deg q := by
    rw [hq, Poly.deg_mul F.irred.ne_zero hq0]
  omega

/-- Valuation bridge: F^e ∣ₚ p in Poly Q iff (X - ζ)^e ∣ₚ mapPoly p in Poly (QuotField F). -/
theorem pow_dvd_iff_linear_pow_dvd (F : IrredPoly) (p : Poly Q) (e : Nat) :
    (F.p ^ e) ∣ₚ p ↔ ((Poly.X - Poly.C (QuotField.bar F Poly.X)) ^ e) ∣ₚ mapPoly (K := QuotField F) p := by
  let ζ : QuotField F := QuotField.bar F Poly.X
  have hF_root : (Poly.X - Poly.C ζ) ∣ₚ mapPoly (K := QuotField F) F.p := by
    rw [← Poly.root_iff_dvd, eval_barX_eq_zero_iff]; exact Poly.dvd_refl F.p
  rcases hF_root with ⟨g, hg⟩
  have hg_ndvd : ¬ ((Poly.X - Poly.C ζ) ∣ₚ g) := by
    rw [← Poly.root_iff_dvd]
    intro hgz
    have hd := congrArg Poly.deriv hg
    rw [Poly.deriv_mul] at hd
    have hlin_deriv : Poly.deriv (Poly.X - Poly.C ζ) = 1 := by
      apply Poly.ext; intro n
      rw [Poly.coeff_deriv, Poly.coeff_sub, Poly.coeff_X, Poly.coeff_C, Poly.coeff_one]
      by_cases hn : n = 0
      · subst hn; rw [if_pos rfl, if_neg (by omega), if_pos rfl, KField.sub_zero, KField.ofNat_one, KField.mul_one]
      · rw [if_neg (by omega), if_neg (by omega), if_neg hn, KField.sub_zero, KField.mul_zero]
    rw [hlin_deriv, Poly.one_mul] at hd
    have hev := congrArg (fun r => Poly.eval r ζ) hd
    rw [Poly.eval_add, Poly.eval_mul, Poly.eval_sub, Poly.eval_X, Poly.eval_C,
        KField.sub_self, KField.zero_mul, KField.add_zero, hgz] at hev
    exact eval_deriv_barX_ne_zero F hev
  constructor
  · intro hdvd
    have h1 := dvd_of_dvd (K := QuotField F) hdvd
    rw [pow] at h1
    have hpow : ∀ (m : Nat), ((Poly.X - Poly.C ζ) ^ m) ∣ₚ (mapPoly (K := QuotField F) F.p) ^ m := by
      intro m; induction m with
      | zero => exact Poly.dvd_refl 1
      | succ m ih =>
        rcases ih with ⟨q, hq⟩
        refine ⟨q * g, ?_⟩
        rw [Poly.pow_succ, Poly.pow_succ, hq, hg]
        rw [Poly.mul_assoc, ← Poly.mul_assoc q, Poly.mul_comm q (Poly.X - Poly.C ζ),
            Poly.mul_assoc (Poly.X - Poly.C ζ), ← Poly.mul_assoc]
    exact Poly.dvd_trans (hpow e) h1
  · revert p
    induction e with
    | zero => intro p _; exact ⟨p, (Poly.one_mul p).symm⟩
    | succ e ih =>
      intro p hdvd
      have h1 : (Poly.X - Poly.C ζ) ∣ₚ mapPoly (K := QuotField F) p :=
        Poly.dvd_trans ⟨(Poly.X - Poly.C ζ) ^ e, by rw [Poly.pow_succ, Poly.mul_comm]⟩ hdvd
      have hFp : F.p ∣ₚ p := by
        rw [← eval_barX_eq_zero_iff, Poly.root_iff_dvd]; exact h1
      rcases hFp with ⟨q, rfl⟩
      rw [mul, hg, Poly.mul_assoc] at hdvd
      rcases hdvd with ⟨r, hr⟩
      have hcancel : g * mapPoly (K := QuotField F) q = (Poly.X - Poly.C ζ) ^ e * r := by
        apply Poly.mul_left_cancel (Poly.linear_ne_zero ζ)
        calc (Poly.X - Poly.C ζ) * (g * mapPoly q) = ((Poly.X - Poly.C ζ) ^ e * (Poly.X - Poly.C ζ)) * r := hr
          _ = (Poly.X - Poly.C ζ) * ((Poly.X - Poly.C ζ) ^ e * r) := by
              rw [Poly.mul_comm ((Poly.X - Poly.C ζ) ^ e), Poly.mul_assoc]
      have hqe : ((Poly.X - Poly.C ζ) ^ e) ∣ₚ mapPoly (K := QuotField F) q :=
        (Poly.linear_irred ζ).pow_dvd_mul_cancel hg_ndvd ⟨r, hcancel⟩
      rcases ih q hqe with ⟨s, hs⟩
      exact ⟨s, by rw [hs, Poly.pow_succ, Poly.mul_comm (F.p ^ e) F.p, Poly.mul_assoc]⟩

end mapPoly

/-! ### Part 3B: Primitive Roots of Unity and Existence of Cyclotomic Fields -/

def IsPrimRoot {K : Type} [KField K] (ζ : K) (d : Nat) : Prop :=
  0 < d ∧ ζ ^ d = 1 ∧ ∀ j, 0 < j → j < d → ζ ^ j ≠ 1

theorem IsPrimRoot.ne_zero {K : Type} [KField K] {ζ : K} {d : Nat} (h : IsPrimRoot ζ d) : ζ ≠ 0 := by
  intro hz
  have h1 := h.2.1
  rcases h with ⟨hd, hzd, _⟩
  cases d with
  | zero => omega
  | succ d =>
    rw [KField.pow_succ, hz, KField.mul_zero] at hzd
    exact KField.one_ne_zero hzd.symm

theorem IsPrimRoot.pow_eq_one_iff {K : Type} [KField K] {ζ : K} {d : Nat} (h : IsPrimRoot ζ d)
    (n : Nat) : ζ ^ n = 1 ↔ d ∣ n := by
  constructor
  · intro hzn
    have hmod : ζ ^ (n % d) = 1 := by
      have hdiv : d * (n / d) + n % d = n := Nat.div_add_mod n d
      have h1 : ζ ^ (d * (n / d)) * ζ ^ (n % d) = 1 := by
        rw [← KField.pow_add, hdiv, hzn]
      rw [KField.pow_mul, h.2.1, KField.one_pow, KField.one_mul] at h1
      exact h1
    by_cases hr : n % d = 0
    · exact Nat.dvd_of_mod_eq_zero hr
    · exfalso
      exact h.2.2 (n % d) (by omega) (Nat.mod_lt n h.1) hmod
  · rintro ⟨q, rfl⟩
    rw [KField.pow_mul, h.2.1, KField.one_pow]

theorem IsPrimRoot.unique {K : Type} [KField K] {ζ : K} {d1 d2 : Nat}
    (h1 : IsPrimRoot ζ d1) (h2 : IsPrimRoot ζ d2) : d1 = d2 := by
  have hd1 : d1 ∣ d2 := (h1.pow_eq_one_iff d2).mp h2.2.1
  have hd2 : d2 ∣ d1 := (h2.pow_eq_one_iff d1).mp h1.2.1
  exact Nat.dvd_antisymm hd1 hd2

theorem exists_primRoot_order {K : Type} [KField K] {ζ : K} {m : Nat} (hm : 0 < m)
    (hzm : ζ ^ m = 1) : ∃ d, d ∣ m ∧ IsPrimRoot ζ d := by
  have hmin : ∀ N, (∃ k, 0 < k ∧ k ≤ N ∧ ζ ^ k = 1) →
      ∃ d, 0 < d ∧ ζ ^ d = 1 ∧ ∀ j, 0 < j → j < d → ζ ^ j ≠ 1 := by
    intro N
    induction N with
    | zero => rintro ⟨k, hk1, hk2, _⟩; omega
    | succ N ih =>
      intro hex
      by_cases hprev : ∃ k, 0 < k ∧ k ≤ N ∧ ζ ^ k = 1
      · exact ih hprev
      · rcases hex with ⟨k, hk1, hk2, hzk⟩
        have hkeq : k = N + 1 := by
          by_cases hle : k ≤ N
          · exact absurd ⟨k, hk1, hle, hzk⟩ hprev
          · omega
        subst hkeq
        refine ⟨N + 1, by omega, hzk, fun j hj1 hj2 hzj => ?_⟩
        exact hprev ⟨j, hj1, by omega, hzj⟩
  rcases hmin m ⟨m, hm, Nat.le_refl m, hzm⟩ with ⟨d, hd1, hzd, hleast⟩
  have hprim : IsPrimRoot ζ d := ⟨hd1, hzd, hleast⟩
  exact ⟨d, (hprim.pow_eq_one_iff m).mp hzm, hprim⟩

/-- Squarefreeness of X^d - 1 over any CharZeroField K. -/
theorem X_pow_sub_one_ne_zero {K : Type} [KField K] {d : Nat} (hd : 1 ≤ d) :
    (Poly.X ^ d - 1 : Poly K) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : Poly K => p.coeff d) h
  rw [Poly.coeff_sub, Poly.X_pow_eq_monomial, Poly.coeff_monomial, if_pos rfl,
      Poly.coeff_one, if_neg (by omega), KField.sub_zero, Poly.coeff_zero] at hc
  exact KField.one_ne_zero hc

theorem X_pow_sub_one_deg {K : Type} [KField K] {d : Nat} (hd : 1 ≤ d) :
    Poly.deg (Poly.X ^ d - 1 : Poly K) = d := by
  apply Poly.deg_eq_of_lead
  · rw [Poly.coeff_sub, Poly.X_pow_eq_monomial, Poly.coeff_monomial, if_pos rfl,
        Poly.coeff_one, if_neg (by omega), KField.sub_zero]
    exact KField.one_ne_zero
  · intro n hn
    rw [Poly.coeff_sub, Poly.X_pow_eq_monomial, Poly.coeff_monomial, if_neg (by omega),
        Poly.coeff_one, if_neg (by omega), KField.sub_zero]

theorem X_pow_sub_one_squarefree {K : Type} [CharZeroField K] {d : Nat} (hd : 1 ≤ d)
    {f : Poly K} (hf : Poly.Irreducible f) : ¬ ((f ^ 2) ∣ₚ (Poly.X ^ d - 1 : Poly K)) := by
  intro h2
  rcases h2 with ⟨q, hq⟩
  have hderiv := congrArg Poly.deriv hq
  have hpow2 : f ^ 2 = f * f := by rw [Poly.pow_succ, Poly.pow_one]
  rw [hpow2, Poly.deriv_mul, Poly.deriv_mul] at hderiv
  have hfd : f ∣ₚ Poly.deriv (Poly.X ^ d - 1 : Poly K) := by
    rw [hderiv]
    exact Poly.dvd_add
      (Poly.dvd_mul_of_dvd_left (Poly.dvd_add (Poly.dvd_mul_left _ _) (Poly.dvd_mul_right _ _)))
      (Poly.dvd_mul_of_dvd_left (Poly.dvd_mul_right _ _))
  have hder : Poly.deriv (Poly.X ^ d - 1 : Poly K) = Poly.C (KField.ofNat d) * Poly.X ^ (d - 1) := by
    apply Poly.ext; intro n
    have h0 : n + 1 ≠ 0 := Nat.succ_ne_zero n
    rw [Poly.coeff_deriv, Poly.coeff_sub, Poly.X_pow_eq_monomial, Poly.coeff_monomial,
        Poly.coeff_one, if_neg h0, KField.sub_zero, Poly.C_mul,
        Poly.X_pow_eq_monomial, Poly.coeff_monomial]
    by_cases hn : n = d - 1
    · subst hn
      have h1 : d - 1 + 1 = d := by omega
      rw [h1, if_pos rfl, if_pos rfl, KField.mul_one]
    · rw [if_neg (by omega), if_neg hn, KField.mul_zero, KField.mul_zero]
  rw [hder] at hfd
  have hndC : ¬ (f ∣ₚ Poly.C (KField.ofNat d : K)) := by
    intro ⟨r, hr⟩
    have hne : (KField.ofNat d : K) ≠ 0 := CharZeroField.ofNat_ne_zero d (by omega)
    have hr0 : r ≠ 0 := by
      intro hz; rw [hz, Poly.mul_zero] at hr
      have := congrArg (fun p : Poly K => p.coeff 0) hr
      rw [Poly.coeff_C, if_pos rfl, Poly.coeff_zero] at this
      exact hne this
    have hdm : Poly.deg (Poly.C (KField.ofNat d : K)) = Poly.deg f + Poly.deg r := by
      rw [hr, Poly.deg_mul hf.ne_zero hr0]
    rw [Poly.deg_C] at hdm
    have := hf.1; omega
  have hfxpow : f ∣ₚ (Poly.X : Poly K) ^ (d - 1) := (hf.dvd_mul hfd).resolve_left hndC
  have hfx : f ∣ₚ (Poly.X : Poly K) := hf.dvd_pow hfxpow
  have hfxd : f ∣ₚ (Poly.X : Poly K) ^ d := by
    cases d with
    | zero => omega
    | succ d' => rw [Poly.pow_succ]; exact Poly.dvd_mul_of_dvd_right hfx
  have hfxd1 : f ∣ₚ (Poly.X ^ d - 1 : Poly K) :=
    Poly.dvd_trans ⟨f, by rw [Poly.pow_succ, Poly.pow_one]⟩ ⟨q, hq⟩
  have hf1 : f ∣ₚ (1 : Poly K) := by
    have heq : (1 : Poly K) = Poly.X ^ d - (Poly.X ^ d - 1) := by
      apply Poly.ext; intro n
      rw [Poly.coeff_sub, Poly.coeff_sub, KField.sub_eq_add_neg, KField.sub_eq_add_neg,
          KField.neg_add, KField.neg_neg, KField.add_comm (-(Poly.X ^ d : Poly K).coeff n),
          ← KField.add_assoc, KField.add_comm ((Poly.X ^ d : Poly K).coeff n), KField.add_assoc,
          KField.add_right_neg, KField.add_zero]
    rw [heq]; exact Poly.dvd_sub hfxd hfxd1
  rcases hf1 with ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    intro hz; rw [hz, Poly.mul_zero] at hr
    have := congrArg (fun p : Poly K => p.coeff 0) hr
    rw [Poly.coeff_one, if_pos rfl, Poly.coeff_zero] at this
    exact KField.one_ne_zero this
  have hdm : Poly.deg (1 : Poly K) = Poly.deg f + Poly.deg r := by
    rw [hr, Poly.deg_mul hf.ne_zero hr0]
  have hd1 : Poly.deg (1 : Poly K) = 0 := Poly.deg_C 1
  have := hf.1; omega

/-- Natural number finite sums and Euler's totient φ(n). -/
def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

theorem natSum_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    natSum n f = natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natSum, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem natSum_zero_fn (n : Nat) : natSum n (fun _ => 0) = 0 := by
  induction n with | zero => rfl | succ n ih => simp [natSum, ih]

theorem natSum_const_one (n : Nat) : natSum n (fun _ => 1) = n := by
  induction n with | zero => rfl | succ n ih => simp [natSum, ih]

theorem natSum_add (n : Nat) (f g : Nat → Nat) :
    natSum n (fun i => f i + g i) = natSum n f + natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natSum, ih]; omega

theorem natSum_swap (m n : Nat) (f : Nat → Nat → Nat) :
    natSum m (fun i => natSum n (fun j => f i j)) =
    natSum n (fun j => natSum m (fun i => f i j)) := by
  induction m with
  | zero => simp [natSum, natSum_zero_fn]
  | succ m ih =>
    simp only [natSum, ih, ← natSum_add]

theorem natSum_eq_single {n k : Nat} {f : Nat → Nat} (hk : k < n)
    (h0 : ∀ i, i < n → i ≠ k → f i = 0) : natSum n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [natSum]
    by_cases hkn : k = n
    · subst hkn
      have hz : natSum k f = 0 := by
        rw [natSum_congr (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (by omega)), natSum_zero_fn]
      omega
    · rw [ih (by omega) (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne),
          h0 n (Nat.lt_succ_self n) (by omega)]
      omega

theorem natSum_bijection {m n : Nat} (P : Nat → Prop) (Q : Nat → Prop)
    [DecidablePred P] [DecidablePred Q]
    (toFun : Nat → Nat) (invFun : Nat → Nat)
    (hmap : ∀ i, i < m → P i → toFun i < n ∧ Q (toFun i) ∧ invFun (toFun i) = i)
    (hinv : ∀ j, j < n → Q j → invFun j < m ∧ P (invFun j) ∧ toFun (invFun j) = j) :
    natSum m (fun i => if P i then 1 else 0) = natSum n (fun j => if Q j then 1 else 0) := by
  have hL : natSum m (fun i => if P i then 1 else 0) =
            natSum m (fun i => natSum n (fun j => if P i ∧ toFun i = j then 1 else 0)) := by
    apply natSum_congr; intro i hi
    by_cases hP : P i
    · rw [if_pos hP]
      rcases hmap i hi hP with ⟨hlt, _, _⟩
      rw [natSum_eq_single hlt (fun j _ hne => by rw [if_neg (by intro h; exact hne h.2.symm)])]
      rw [if_pos ⟨hP, rfl⟩]
    · rw [if_neg hP]
      symm
      rw [natSum_congr (fun j _ => by rw [if_neg (by intro h; exact hP h.1)]), natSum_zero_fn]
  have hR : natSum n (fun j => if Q j then 1 else 0) =
            natSum n (fun j => natSum m (fun i => if P i ∧ toFun i = j then 1 else 0)) := by
    apply natSum_congr; intro j hj
    by_cases hQ : Q j
    · rw [if_pos hQ]
      rcases hinv j hj hQ with ⟨hlt, hP, hto⟩
      rw [natSum_eq_single hlt (fun i hi hne => by
        rw [if_neg]; intro ⟨hPi, heq⟩
        have := (hmap i hi hPi).2.2
        rw [heq] at this
        exact hne this.symm)]
      rw [if_pos ⟨hP, hto⟩]
    · rw [if_neg hQ]
      symm
      rw [natSum_congr (fun i hi => by
        rw [if_neg]; intro ⟨hPi, heq⟩
        have := (hmap i hi hPi).2.1
        rw [heq] at this; exact hQ this), natSum_zero_fn]
  rw [hL, hR, natSum_swap]

def phi (n : Nat) : Nat := natSum n (fun a => if Nat.gcd (a + 1) n = 1 then 1 else 0)

theorem phi_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ phi n := by
  unfold phi
  cases n with
  | zero => omega
  | succ n =>
    have hge : ∀ m, (∃ i, i < m ∧ Nat.gcd (i + 1) (n + 1) = 1) →
        1 ≤ natSum m (fun a => if Nat.gcd (a + 1) (n + 1) = 1 then 1 else 0) := by
      intro m; induction m with
      | zero => rintro ⟨i, hi, _⟩; omega
      | succ m ih =>
        rintro ⟨i, hi, hg⟩
        simp only [natSum]
        by_cases him : i = m
        · subst him; rw [if_pos hg]; omega
        · have := ih ⟨i, by omega, hg⟩; omega
    exact hge (n + 1) ⟨0, by omega, Nat.gcd_one_left (n + 1)⟩

theorem phi_eq_count_gcd {d k : Nat} (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hkd : k ∣ d) :
    phi k = natSum d (fun a => if d / Nat.gcd (a + 1) d = k then 1 else 0) := by
  rcases hkd with ⟨g, hdg⟩
  have hg1 : 1 ≤ g := by
    by_cases hg0 : g = 0
    · subst hg0; rw [Nat.mul_zero] at hdg; omega
    · omega
  unfold phi
  apply natSum_bijection
    (P := fun b => Nat.gcd (b + 1) k = 1)
    (Q := fun a => d / Nat.gcd (a + 1) d = k)
    (toFun := fun b => (b + 1) * g - 1)
    (invFun := fun a => (a + 1) / g - 1)
  · intro b hb hcop
    have hpos : 1 ≤ (b + 1) * g := Nat.mul_pos (by omega) hg1
    have hlt : (b + 1) * g - 1 < d := by
      have : (b + 1) * g ≤ k * g := Nat.mul_le_mul_right g (by omega)
      omega
    have hadd : (b + 1) * g - 1 + 1 = (b + 1) * g := by omega
    have hgcd : Nat.gcd ((b + 1) * g) d = g := by
      rw [hdg, Nat.gcd_mul_right, hcop, Nat.one_mul]
    have hdiv : d / Nat.gcd ((b + 1) * g - 1 + 1) d = k := by
      rw [hadd, hgcd, hdg, Nat.mul_div_cancel k hg1]
    have hinv_eq : ((b + 1) * g - 1 + 1) / g - 1 = b := by
      rw [hadd, Nat.mul_div_cancel (b + 1) hg1]; omega
    exact ⟨hlt, hdiv, hinv_eq⟩
  · intro a ha hdiv
    have hgcd_dvd_d : Nat.gcd (a + 1) d ∣ d := Nat.gcd_dvd_right (a + 1) d
    have hgcd_pos : 0 < Nat.gcd (a + 1) d := Nat.gcd_pos_of_pos_right (a + 1) hd
    have hgcd_eq : Nat.gcd (a + 1) d = g := by
      have h1 : k * Nat.gcd (a + 1) d = d := by
        rw [← hdiv, Nat.div_mul_cancel hgcd_dvd_d]
      have h2 : k * Nat.gcd (a + 1) d = k * g := by rw [h1, hdg]
      exact Nat.eq_of_mul_eq_mul_left hk1 h2
    have hg_dvd_a1 : g ∣ (a + 1) := by rw [← hgcd_eq]; exact Nat.gcd_dvd_left (a + 1) d
    have hq_pos : 1 ≤ (a + 1) / g := by
      rcases hg_dvd_a1 with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by
        by_cases hq0 : q = 0
        · subst hq0; rw [Nat.mul_zero] at hq; omega
        · omega
      rw [hq, Nat.mul_div_cancel_left q hg1]; exact hq1
    have hmul_back : ((a + 1) / g - 1 + 1) * g = a + 1 := by
      have : (a + 1) / g - 1 + 1 = (a + 1) / g := by omega
      rw [this, Nat.div_mul_cancel hg_dvd_a1]
    have hlt : (a + 1) / g - 1 < k := by
      have h1 : ((a + 1) / g) * g = a + 1 := Nat.div_mul_cancel hg_dvd_a1
      have h2 : (a + 1) / g ≤ k := by
        by_cases hle : (a + 1) / g ≤ k
        · exact hle
        · have : k * g < ((a + 1) / g) * g := Nat.mul_lt_mul_of_pos_right (by omega) hg1
          omega
      omega
    have hcop : Nat.gcd ((a + 1) / g - 1 + 1) k = 1 := by
      have h1 : Nat.gcd ((a + 1) / g - 1 + 1) k * g = 1 * g := by
        rw [← Nat.gcd_mul_right, hmul_back, ← hdg, hgcd_eq, Nat.one_mul]
      exact Nat.eq_of_mul_eq_mul_right hg1 h1
    have hto : ((a + 1) / g - 1 + 1) * g - 1 = a := by rw [hmul_back]; omega
    exact ⟨hlt, hcop, hto⟩

theorem sum_divisors_phi (d : Nat) (hd : 1 ≤ d) :
    natSum (d + 1) (fun k => if 1 ≤ k ∧ k ∣ d then phi k else 0) = d := by
  have h1 : natSum (d + 1) (fun k => if 1 ≤ k ∧ k ∣ d then phi k else 0) =
            natSum (d + 1) (fun k => natSum d (fun a => if 1 ≤ k ∧ k ∣ d ∧ d / Nat.gcd (a + 1) d = k then 1 else 0)) := by
    apply natSum_congr; intro k _
    by_cases hk : 1 ≤ k ∧ k ∣ d
    · rw [if_pos hk, phi_eq_count_gcd hd hk.1 hk.2]
      apply natSum_congr; intro a _
      by_cases heq : d / Nat.gcd (a + 1) d = k
      · rw [if_pos heq, if_pos ⟨hk.1, hk.2, heq⟩]
      · rw [if_neg heq, if_neg (by intro h; exact heq h.2.2)]
    · rw [if_neg hk]
      symm
      rw [natSum_congr (fun a _ => by rw [if_neg (by intro h; exact hk ⟨h.1, h.2.1⟩)]), natSum_zero_fn]
  rw [h1, natSum_swap]
  have h2 : natSum d (fun a => natSum (d + 1) (fun k => if 1 ≤ k ∧ k ∣ d ∧ d / Nat.gcd (a + 1) d = k then 1 else 0)) =
            natSum d (fun _ => 1) := by
    apply natSum_congr; intro a ha
    let k0 := d / Nat.gcd (a + 1) d
    have hg_pos : 0 < Nat.gcd (a + 1) d := Nat.gcd_pos_of_pos_right (a + 1) hd
    have hg_dvd : Nat.gcd (a + 1) d ∣ d := Nat.gcd_dvd_right (a + 1) d
    have hk0_mul : k0 * Nat.gcd (a + 1) d = d := Nat.div_mul_cancel hg_dvd
    have hk0_pos : 1 ≤ k0 := by
      have hne : k0 ≠ 0 := by intro h0; rw [h0, Nat.zero_mul] at hk0_mul; omega
      exact Nat.pos_of_ne_zero hne
    have hk0_le : k0 < d + 1 := by
      have : k0 ≤ k0 * Nat.gcd (a + 1) d := Nat.le_mul_of_pos_right k0 hg_pos
      rw [hk0_mul] at this; omega
    have hk0_dvd : k0 ∣ d := ⟨Nat.gcd (a + 1) d, hk0_mul.symm⟩
    rw [natSum_eq_single hk0_le (fun k _ hne => by rw [if_neg (by intro h; exact hne h.2.2.symm)])]
    rw [if_pos ⟨hk0_pos, hk0_dvd, rfl⟩]
  rw [h2, natSum_const_one]

/-- Finite product of polynomials in Poly Q. -/
def polyProd : Nat → (Nat → Poly Q) → Poly Q
  | 0, _ => 1
  | n + 1, f => polyProd n f * f n

theorem polyProd_ne_zero {n : Nat} {f : Nat → Poly Q} (h : ∀ i, i < n → f i ≠ 0) :
    polyProd n f ≠ 0 := by
  induction n with
  | zero =>
    intro hz
    have := congrArg (fun p : Poly Q => p.coeff 0) hz
    rw [polyProd, Poly.coeff_one, if_pos rfl, Poly.coeff_zero] at this
    exact KField.one_ne_zero this
  | succ n ih =>
    exact Poly.mul_ne_zero (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem polyProd_deg {n : Nat} {f : Nat → Poly Q} (h : ∀ i, i < n → f i ≠ 0) :
    Poly.deg (polyProd n f) = natSum n (fun i => Poly.deg (f i)) := by
  induction n with
  | zero => exact Poly.deg_C 1
  | succ n ih =>
    rw [polyProd, Poly.deg_mul (polyProd_ne_zero (fun i hi => h i (Nat.lt_succ_of_lt hi)))
        (h n (Nat.lt_succ_self n)), ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), natSum]

theorem irred_dvd_polyProd_iff {n : Nat} {f : Nat → Poly Q} {g : Poly Q} (hg : Poly.Irreducible g) :
    g ∣ₚ polyProd n f ↔ ∃ i, i < n ∧ g ∣ₚ f i := by
  induction n with
  | zero =>
    constructor
    · intro hdvd
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q ≠ 0 := by
        intro hz; rw [hz, Poly.mul_zero] at hq
        have := congrArg (fun p : Poly Q => p.coeff 0) hq
        rw [polyProd, Poly.coeff_one, if_pos rfl, Poly.coeff_zero] at this
        exact KField.one_ne_zero this
      have hdm : Poly.deg (1 : Poly Q) = Poly.deg g + Poly.deg q := by
        rw [polyProd] at hq
        rw [hq, Poly.deg_mul hg.ne_zero hq0]
      have hd1 : Poly.deg (1 : Poly Q) = 0 := Poly.deg_C 1
      have := hg.1; omega
    · rintro ⟨i, hi, _⟩; omega
  | succ n ih =>
    constructor
    · intro hdvd
      cases hg.dvd_mul hdvd with
      | inl h1 =>
        rcases ih.mp h1 with ⟨i, hi, hgi⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, hgi⟩
      | inr h2 => exact ⟨n, Nat.lt_succ_self n, h2⟩
    · rintro ⟨i, hi, hgi⟩
      by_cases hin : i = n
      · subst hin; exact Poly.dvd_mul_of_dvd_right hgi
      · exact Poly.dvd_mul_of_dvd_left (ih.mpr ⟨i, by omega, hgi⟩)

theorem polyProd_squarefree {n : Nat} {f : Nat → Poly Q}
    (hsq : ∀ i, i < n → ∀ g : Poly Q, Poly.Irreducible g → ¬ ((g ^ 2) ∣ₚ f i))
    (hcop : ∀ i j, i < n → j < n → i ≠ j → ∀ g : Poly Q, Poly.Irreducible g → ¬ (g ∣ₚ f i ∧ g ∣ₚ f j))
    (g : Poly Q) (hg : Poly.Irreducible g) : ¬ ((g ^ 2) ∣ₚ polyProd n f) := by
  induction n with
  | zero =>
    intro h2
    have h1 : g ∣ₚ polyProd 0 f := Poly.dvd_trans ⟨g, by rw [Poly.pow_succ, Poly.pow_one]⟩ h2
    rcases (irred_dvd_polyProd_iff hg).mp h1 with ⟨i, hi, _⟩; omega
  | succ n ih =>
    intro h2
    by_cases hgn : g ∣ₚ f n
    · have hnd : ¬ (g ∣ₚ polyProd n f) := by
        intro hgp
        rcases (irred_dvd_polyProd_iff hg).mp hgp with ⟨i, hi, hgi⟩
        exact hcop i n (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self n) (by omega) g hg ⟨hgi, hgn⟩
      exact hsq n (Nat.lt_succ_self n) g hg (hg.pow_dvd_mul_cancel hnd h2)
    · have h2' : (g ^ 2) ∣ₚ f n * polyProd n f := by rw [Poly.mul_comm]; exact h2
      have h2p : (g ^ 2) ∣ₚ polyProd n f := hg.pow_dvd_mul_cancel hgn h2'
      exact ih (fun i hi => hsq i (Nat.lt_succ_of_lt hi))
               (fun i j hi hj => hcop i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj)) h2p

/-- Existence of a cyclotomic polynomial Φ_d over Q of degree φ(d) ≥ 1 for every d ≥ 1. -/
theorem exists_cycPoly (d : Nat) (hd : 1 ≤ d) :
    ∃ p : Poly Q, p ≠ 0 ∧ Poly.deg p = phi d ∧
      (∀ F : IrredPoly, F.p ∣ₚ p ↔ IsPrimRoot (QuotField.bar F Poly.X) d) ∧
      (∀ g : Poly Q, Poly.Irreducible g → ¬ ((g ^ 2) ∣ₚ p)) := by
  suffices ∀ N d, 1 ≤ d → d ≤ N →
      ∃ p : Poly Q, p ≠ 0 ∧ Poly.deg p = phi d ∧
        (∀ F : IrredPoly, F.p ∣ₚ p ↔ IsPrimRoot (QuotField.bar F Poly.X) d) ∧
        (∀ g : Poly Q, Poly.Irreducible g → ¬ ((g ^ 2) ∣ₚ p)) from
    this d d hd (Nat.le_refl d)
  intro N
  induction N with
  | zero => intro d hd1 hd0; omega
  | succ N ih =>
    intro d hd1 hdle
    by_cases hle : d ≤ N
    · exact ih d hd1 hle
    · have hdeq : d = N + 1 := by omega
      subst hdeq
      let f : Nat → Poly Q := fun k =>
        if hk : 1 ≤ k ∧ k ∣ (N + 1) ∧ k < N + 1 then
          Classical.choose (ih k hk.1 (by omega))
        else 1
      have hf_spec : ∀ k, (hk : 1 ≤ k ∧ k ∣ (N + 1) ∧ k < N + 1) →
          f k ≠ 0 ∧ Poly.deg (f k) = phi k ∧
          (∀ F : IrredPoly, F.p ∣ₚ f k ↔ IsPrimRoot (QuotField.bar F Poly.X) k) ∧
          (∀ g : Poly Q, Poly.Irreducible g → ¬ ((g ^ 2) ∣ₚ f k)) := by
        intro k hk
        dsimp only [f]
        rw [dif_pos hk]
        exact Classical.choose_spec (ih k hk.1 (by omega))
      have hf_ne : ∀ k, k < N + 1 → f k ≠ 0 := by
        intro k hk
        by_cases hcond : 1 ≤ k ∧ k ∣ (N + 1) ∧ k < N + 1
        · exact (hf_spec k hcond).1
        · show (if h : 1 ≤ k ∧ k ∣ (N + 1) ∧ k < N + 1 then _ else (1 : Poly Q)) ≠ 0
          simp only [hcond, dite_false]
          intro hz
          have := congrArg (fun p : Poly Q => p.coeff 0) hz
          rw [Poly.coeff_one, if_pos rfl, Poly.coeff_zero] at this
          exact KField.one_ne_zero this
      let D : Poly Q := polyProd (N + 1) f
      have hD_ne : D ≠ 0 := polyProd_ne_zero hf_ne
      have hD_sq : ∀ g : Poly Q, Poly.Irreducible g → ¬ ((g ^ 2) ∣ₚ D) := by
        apply polyProd_squarefree
        · intro k hk g hg
          by_cases hcond : 1 ≤ k ∧ k ∣ (N + 1) ∧ k < N + 1
          · exact (hf_spec k hcond).2.2.2 g hg
          · intro h2
            have h1 : g ∣ₚ f k := Poly.dvd_trans ⟨g, by rw [Poly.pow_succ, Poly.pow_one]⟩ h2
            have hfk1 : f k = 1 := by
              show (if h : 1 ≤ k ∧ k ∣ (N + 1) ∧ k < N + 1 then _ else (1 : Poly Q)) = 1
              simp only [hcond, dite_false]
            rw [hfk1] at h1
            rcases h1 with ⟨r, hr⟩
            have hr0 : r ≠ 0 := by
              intro hz; rw [hz, Poly.mul_zero] at hr
              have := congrArg (fun p : Poly Q => p.coeff 0) hr
              rw [Poly.coeff_one, if_pos rfl, Poly.coeff_zero] at this
              exact KField.one_ne_zero this
            have hdm : Poly.deg (1 : Poly Q) = Poly.deg g + Poly.deg r := by
              rw [hr, Poly.deg_mul hg.ne_zero hr0]
            have hd1' : Poly.deg (1 : Poly Q) = 0 := Poly.deg_C 1
            have := hg.1; omega
        · intro i j hi hj hne g hg ⟨hgi, hgj⟩
          have hci : 1 ≤ i ∧ i ∣ (N + 1) ∧ i < N + 1 := by
            by_cases hc : 1 ≤ i ∧ i ∣ (N + 1) ∧ i < N + 1
            · exact hc
            · exfalso
              have hfi1 : f i = 1 := by
                show (if h : 1 ≤ i ∧ i ∣ (N + 1) ∧ i < N + 1 then _ else (1 : Poly Q)) = 1
                simp only [hc, dite_false]
              rw [hfi1] at hgi
              rcases hgi with ⟨r, hr⟩
              have hr0 : r ≠ 0 := by
                intro hz; rw [hz, Poly.mul_zero] at hr
                have := congrArg (fun p : Poly Q => p.coeff 0) hr
                rw [Poly.coeff_one, if_pos rfl, Poly.coeff_zero] at this
                exact KField.one_ne_zero this
              have hdm : Poly.deg (1 : Poly Q) = Poly.deg g + Poly.deg r := by
                rw [hr, Poly.deg_mul hg.ne_zero hr0]
              have hd1' : Poly.deg (1 : Poly Q) = 0 := Poly.deg_C 1
              have := hg.1; omega
          have hcj : 1 ≤ j ∧ j ∣ (N + 1) ∧ j < N + 1 := by
            by_cases hc : 1 ≤ j ∧ j ∣ (N + 1) ∧ j < N + 1
            · exact hc
            · exfalso
              have hfj1 : f j = 1 := by
                show (if h : 1 ≤ j ∧ j ∣ (N + 1) ∧ j < N + 1 then _ else (1 : Poly Q)) = 1
                simp only [hc, dite_false]
              rw [hfj1] at hgj
              rcases hgj with ⟨r, hr⟩
              have hr0 : r ≠ 0 := by
                intro hz; rw [hz, Poly.mul_zero] at hr
                have := congrArg (fun p : Poly Q => p.coeff 0) hr
                rw [Poly.coeff_one, if_pos rfl, Poly.coeff_zero] at this
                exact KField.one_ne_zero this
              have hdm : Poly.deg (1 : Poly Q) = Poly.deg g + Poly.deg r := by
                rw [hr, Poly.deg_mul hg.ne_zero hr0]
              have hd1' : Poly.deg (1 : Poly Q) = 0 := Poly.deg_C 1
              have := hg.1; omega
          let G : IrredPoly := ⟨g, hg⟩
          have hpi : IsPrimRoot (QuotField.bar G Poly.X) i := ((hf_spec i hci).2.2.1 G).mp hgi
          have hpj : IsPrimRoot (QuotField.bar G Poly.X) j := ((hf_spec j hcj).2.2.1 G).mp hgj
          exact hne (hpi.unique hpj)
      have hD_dvd : D ∣ₚ (Poly.X ^ (N + 1) - 1 : Poly Q) := by
        apply Poly.dvd_of_all_irred_pow_dvd hD_ne
        intro g hg e hge
        cases e with
        | zero => exact ⟨Poly.X ^ (N + 1) - 1, (Poly.one_mul _).symm⟩
        | succ e' =>
          cases e' with
          | zero =>
            rw [Poly.pow_one] at hge ⊢
            rcases (irred_dvd_polyProd_iff hg).mp hge with ⟨k, hk, hgk⟩
            have hcond : 1 ≤ k ∧ k ∣ (N + 1) ∧ k < N + 1 := by
              by_cases hc : 1 ≤ k ∧ k ∣ (N + 1) ∧ k < N + 1
              · exact hc
              · exfalso
                have hfk1 : f k = 1 := by
                  show (if h : 1 ≤ k ∧ k ∣ (N + 1) ∧ k < N + 1 then _ else (1 : Poly Q)) = 1
                  simp only [hc, dite_false]
                rw [hfk1] at hgk
                rcases hgk with ⟨r, hr⟩
                have hr0 : r ≠ 0 := by
                  intro hz; rw [hz, Poly.mul_zero] at hr
                  have := congrArg (fun p : Poly Q => p.coeff 0) hr
                  rw [Poly.coeff_one, if_pos rfl, Poly.coeff_zero] at this
                  exact KField.one_ne_zero this
                have hdm : Poly.deg (1 : Poly Q) = Poly.deg g + Poly.deg r := by
                  rw [hr, Poly.deg_mul hg.ne_zero hr0]
                have hd1' : Poly.deg (1 : Poly Q) = 0 := Poly.deg_C 1
                have := hg.1; omega
            let G : IrredPoly := ⟨g, hg⟩
            have hprim : IsPrimRoot (QuotField.bar G Poly.X) k := ((hf_spec k hcond).2.2.1 G).mp hgk
            have hpow1 : (QuotField.bar G Poly.X) ^ (N + 1) = 1 :=
              (hprim.pow_eq_one_iff (N + 1)).mpr hcond.2.1
            rw [← mapPoly.eval_barX_eq_zero_iff G]
            rw [mapPoly.sub, mapPoly.pow, mapPoly.X, mapPoly.one,
                Poly.eval_sub, Poly.eval_pow, Poly.eval_X, Poly.eval_one, hpow1, KField.sub_self]
          | succ e'' =>
            exfalso
            have h2 : (g ^ 2) ∣ₚ D := by
              have hpow : (g ^ 2) ∣ₚ g ^ (e'' + 2) := ⟨g ^ e'', by
                have : e'' + 2 = 2 + e'' := by omega
                rw [this, Poly.pow_add]⟩
              exact Poly.dvd_trans hpow hge
            exact hD_sq g hg h2
      rcases hD_dvd with ⟨p, hp_eq⟩
      have hp_ne : p ≠ 0 := by
        intro hz; rw [hz, Poly.mul_zero] at hp_eq
        exact X_pow_sub_one_ne_zero (K := Q) (by omega) hp_eq
      have hdeg_D : Poly.deg D + phi (N + 1) = N + 1 := by
        rw [polyProd_deg hf_ne]
        have hsum := sum_divisors_phi (N + 1) (by omega)
        change natSum (N + 1) (fun k => if 1 ≤ k ∧ k ∣ (N + 1) then phi k else 0) +
               (if 1 ≤ N + 1 ∧ (N + 1) ∣ (N + 1) then phi (N + 1) else 0) = N + 1 at hsum
        rw [if_pos ⟨by omega, Nat.dvd_refl (N + 1)⟩] at hsum
        have hcongr : natSum (N + 1) (fun i => Poly.deg (f i)) =
                      natSum (N + 1) (fun k => if 1 ≤ k ∧ k ∣ (N + 1) then phi k else 0) := by
          apply natSum_congr; intro k hk
          by_cases hc : 1 ≤ k ∧ k ∣ (N + 1)
          · rw [if_pos hc]; exact (hf_spec k ⟨hc.1, hc.2, hk⟩).2.1
          · rw [if_neg hc]
            have hfk1 : f k = 1 := by
              show (if h : 1 ≤ k ∧ k ∣ (N + 1) ∧ k < N + 1 then _ else (1 : Poly Q)) = 1
              have hnc : ¬ (1 ≤ k ∧ k ∣ (N + 1) ∧ k < N + 1) := fun h => hc ⟨h.1, h.2.1⟩
              simp only [hnc, dite_false]
            rw [hfk1]; exact Poly.deg_C 1
        rw [hcongr]; exact hsum
      have hdeg_p : Poly.deg p = phi (N + 1) := by
        have hdm : Poly.deg (Poly.X ^ (N + 1) - 1 : Poly Q) = Poly.deg D + Poly.deg p := by
          rw [hp_eq, Poly.deg_mul hD_ne hp_ne]
        rw [X_pow_sub_one_deg (by omega)] at hdm
        omega
      refine ⟨p, hp_ne, hdeg_p, ?_, ?_⟩
      · intro F
        constructor
        · intro hFp
          have hFxd : F.p ∣ₚ (Poly.X ^ (N + 1) - 1 : Poly Q) := by
            rw [hp_eq]; exact Poly.dvd_mul_of_dvd_right hFp
          have hpow1 : (QuotField.bar F Poly.X) ^ (N + 1) = 1 := by
            have hev := (mapPoly.eval_barX_eq_zero_iff F (Poly.X ^ (N + 1) - 1)).mpr hFxd
            rw [mapPoly.sub, mapPoly.pow, mapPoly.X, mapPoly.one,
                Poly.eval_sub, Poly.eval_pow, Poly.eval_X, Poly.eval_one] at hev
            exact KField.sub_eq_zero.mp hev
          rcases exists_primRoot_order (by omega) hpow1 with ⟨k, hkd, hprim⟩
          by_cases hkeq : k = N + 1
          · subst hkeq; exact hprim
          · exfalso
            have hklt : k < N + 1 := by
              have hle' : k ≤ N + 1 := Nat.le_of_dvd (by omega) hkd
              omega
            have hFfk : F.p ∣ₚ f k := ((hf_spec k ⟨hprim.1, hkd, hklt⟩).2.2.1 F).mpr hprim
            have hFD : F.p ∣ₚ D := (irred_dvd_polyProd_iff F.irred).mpr ⟨k, hklt, hFfk⟩
            rcases hFD with ⟨q1, hq1⟩; rcases hFp with ⟨q2, hq2⟩
            have hsq : (F.p ^ 2) ∣ₚ (Poly.X ^ (N + 1) - 1 : Poly Q) := by
              refine ⟨q1 * q2, ?_⟩
              rw [hp_eq, hq1, hq2, Poly.pow_succ, Poly.pow_one]
              rw [Poly.mul_assoc, ← Poly.mul_assoc q1, Poly.mul_comm q1 F.p,
                  Poly.mul_assoc F.p, ← Poly.mul_assoc]
            exact X_pow_sub_one_squarefree (by omega) F.irred hsq
        · intro hprim
          have hFxd : F.p ∣ₚ (Poly.X ^ (N + 1) - 1 : Poly Q) := by
            rw [← mapPoly.eval_barX_eq_zero_iff F, mapPoly.sub, mapPoly.pow, mapPoly.X, mapPoly.one,
                Poly.eval_sub, Poly.eval_pow, Poly.eval_X, Poly.eval_one, hprim.2.1, KField.sub_self]
          rw [hp_eq] at hFxd
          cases F.irred.dvd_mul hFxd with
          | inl hFD =>
            exfalso
            rcases (irred_dvd_polyProd_iff F.irred).mp hFD with ⟨k, hk, hFfk⟩
            have hcond : 1 ≤ k ∧ k ∣ (N + 1) ∧ k < N + 1 := by
              by_cases hc : 1 ≤ k ∧ k ∣ (N + 1) ∧ k < N + 1
              · exact hc
              · exfalso
                have hfk1 : f k = 1 := by
                  show (if h : 1 ≤ k ∧ k ∣ (N + 1) ∧ k < N + 1 then _ else (1 : Poly Q)) = 1
                  simp only [hc, dite_false]
                rw [hfk1] at hFfk
                rcases hFfk with ⟨r, hr⟩
                have hr0 : r ≠ 0 := by
                  intro hz; rw [hz, Poly.mul_zero] at hr
                  have := congrArg (fun p : Poly Q => p.coeff 0) hr
                  rw [Poly.coeff_one, if_pos rfl, Poly.coeff_zero] at this
                  exact KField.one_ne_zero this
                have hdm : Poly.deg (1 : Poly Q) = Poly.deg F.p + Poly.deg r := by
                  rw [hr, Poly.deg_mul F.irred.ne_zero hr0]
                have hd1' : Poly.deg (1 : Poly Q) = 0 := Poly.deg_C 1
                have := F.irred.1; omega
            have hpk : IsPrimRoot (QuotField.bar F Poly.X) k := ((hf_spec k hcond).2.2.1 F).mp hFfk
            have := hprim.unique hpk
            omega
          | inr hFp => exact hFp
      · intro g hg h2
        exact X_pow_sub_one_squarefree (by omega) hg (by rw [hp_eq]; exact Poly.dvd_mul_of_dvd_right h2)

theorem exists_primRoot_field (d : Nat) (hd : 1 ≤ d) :
    ∃ F : IrredPoly, IsPrimRoot (QuotField.bar F Poly.X) d := by
  rcases exists_cycPoly d hd with ⟨p, _, hdeg, hiff, _⟩
  have h1 : 1 ≤ Poly.deg p := by rw [hdeg]; exact phi_pos hd
  rcases Poly.exists_irreducible_factor p h1 with ⟨f, hf, hfp⟩
  exact ⟨⟨f, hf⟩, (hiff ⟨f, hf⟩).mp hfp⟩

/-! ### Part 3C: Canonical Polynomials (P_k, Q_k), Exact Valuations, q-Chu-Vandermonde, and Local Valuation Theorem -/

def Q_poly : Nat → Poly Q
  | 0 => 1
  | 1 => 1
  | 2 => 1 - Poly.X
  | k + 1 => (1 - Poly.X ^ (2 * k - 1)) * Q_poly k

def P_poly : Nat → Poly Q
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | k + 1 => (1 - Poly.X ^ (k - 1)) * P_poly k + Poly.X ^ (k - 1) * Q_poly k

theorem P_poly_step {k : Nat} (hk : 2 ≤ k) :
    P_poly (k + 1) = (1 - Poly.X ^ (k - 1)) * P_poly k + Poly.X ^ (k - 1) * Q_poly k := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero => omega
    | succ k'' => rfl

theorem Q_poly_step {k : Nat} (hk : 2 ≤ k) :
    Q_poly (k + 1) = (1 - Poly.X ^ (2 * k - 1)) * Q_poly k := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero => omega
    | succ k'' => rfl

theorem one_sub_X_pow_ne_zero {K : Type} [KField K] {d : Nat} (hd : 1 ≤ d) :
    (1 - Poly.X ^ d : Poly K) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : Poly K => p.coeff d) h
  rw [Poly.coeff_sub, Poly.coeff_one, if_neg (by omega), Poly.X_pow_eq_monomial,
      Poly.coeff_monomial, if_pos rfl, KField.zero_sub, Poly.coeff_zero] at hc
  have h1 : (1 : K) = 0 := by
    have := congrArg (- ·) hc; rw [KField.neg_neg, KField.neg_zero] at this; exact this
  exact KField.one_ne_zero h1

theorem one_sub_X_pow_deg {K : Type} [KField K] {d : Nat} (hd : 1 ≤ d) :
    Poly.deg (1 - Poly.X ^ d : Poly K) = d := by
  apply Poly.deg_eq_of_lead
  · rw [Poly.coeff_sub, Poly.coeff_one, if_neg (by omega), Poly.X_pow_eq_monomial,
        Poly.coeff_monomial, if_pos rfl, KField.zero_sub]
    intro h
    have := congrArg (- ·) h; rw [KField.neg_neg, KField.neg_zero] at this
    exact KField.one_ne_zero this
  · intro n hn
    rw [Poly.coeff_sub, Poly.coeff_one, if_neg (by omega), Poly.X_pow_eq_monomial,
        Poly.coeff_monomial, if_neg (by omega), KField.sub_self]

theorem Q_poly_ne_zero {k : Nat} (hk : 2 ≤ k) : Q_poly k ≠ 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 1
    · subst hk2
      have h1 : Q_poly 2 = 1 - Poly.X ^ 1 := by rw [Poly.pow_one]; rfl
      rw [h1]; exact one_sub_X_pow_ne_zero (by omega)
    · rw [Q_poly_step (by omega)]
      exact Poly.mul_ne_zero (one_sub_X_pow_ne_zero (by omega)) (ih (by omega))

theorem deg_P_lt_deg_Q {k : Nat} (hk : 2 ≤ k) : Poly.deg (P_poly k) < Poly.deg (Q_poly k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 1
    · subst hk2
      have hQ : Q_poly 2 = 1 - Poly.X ^ 1 := by rw [Poly.pow_one]; rfl
      rw [hQ, one_sub_X_pow_deg (by omega)]
      change Poly.deg (Poly.C (1 : Q)) < 1
      rw [Poly.deg_C]; omega
    · have hk' : 2 ≤ k := by omega
      rw [P_poly_step hk', Q_poly_step hk']
      have hQne : Q_poly k ≠ 0 := Q_poly_ne_zero hk'
      have hdegQ : Poly.deg ((1 - Poly.X ^ (2 * k - 1)) * Q_poly k) = (2 * k - 1) + Poly.deg (Q_poly k) := by
        rw [Poly.deg_mul (one_sub_X_pow_ne_zero (by omega)) hQne, one_sub_X_pow_deg (by omega)]
      have hdeg1 : Poly.deg ((1 - Poly.X ^ (k - 1)) * P_poly k) < (2 * k - 1) + Poly.deg (Q_poly k) := by
        by_cases hP0 : P_poly k = 0
        · rw [hP0, Poly.mul_zero, Poly.deg_zero]; omega
        · rw [Poly.deg_mul (one_sub_X_pow_ne_zero (by omega)) hP0, one_sub_X_pow_deg (by omega)]
          have := ih hk'; omega
      have hdeg2 : Poly.deg (Poly.X ^ (k - 1) * Q_poly k) < (2 * k - 1) + Poly.deg (Q_poly k) := by
        have hXne : (Poly.X ^ (k - 1) : Poly Q) ≠ 0 := by
          intro h
          have hc := congrArg (fun p : Poly Q => p.coeff (k - 1)) h
          rw [Poly.X_pow_eq_monomial, Poly.coeff_monomial, if_pos rfl, Poly.coeff_zero] at hc
          exact KField.one_ne_zero hc
        have hXdeg : Poly.deg (Poly.X ^ (k - 1) : Poly Q) = k - 1 := by
          apply Poly.deg_eq_of_lead
          · rw [Poly.X_pow_eq_monomial, Poly.coeff_monomial, if_pos rfl]; exact KField.one_ne_zero
          · intro n hn; rw [Poly.X_pow_eq_monomial, Poly.coeff_monomial, if_neg (by omega)]
        rw [Poly.deg_mul hXne hQne, hXdeg]; omega
      rw [hdegQ]
      have hadd := Poly.deg_add_le ((1 - Poly.X ^ (k - 1)) * P_poly k) (Poly.X ^ (k - 1) * Q_poly k)
      omega

theorem Q_poly_const_coeff {k : Nat} (hk : 2 ≤ k) : (Q_poly k).coeff 0 = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 1
    · subst hk2
      show (1 - Poly.X : Poly Q).coeff 0 = 1
      rw [Poly.coeff_sub, Poly.coeff_one, if_pos rfl, Poly.coeff_X, if_neg (by omega), KField.sub_zero]
    · rw [Q_poly_step (by omega), Poly.coeff_mul, KField.finSum_succ, KField.finSum_zero, KField.zero_add]
      rw [Poly.coeff_sub, Poly.coeff_one, if_pos rfl, Poly.X_pow_eq_monomial, Poly.coeff_monomial,
          if_neg (by omega), KField.sub_zero, ih (by omega), KField.one_mul]

theorem P_poly_const_coeff {k : Nat} (hk : 2 ≤ k) : (P_poly k).coeff 0 = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 1
    · subst hk2; rfl
    · rw [P_poly_step (by omega), Poly.coeff_add, Poly.coeff_mul, Poly.coeff_mul,
          KField.finSum_succ, KField.finSum_zero, KField.zero_add,
          KField.finSum_succ, KField.finSum_zero, KField.zero_add]
      rw [Poly.coeff_sub, Poly.coeff_one, if_pos rfl, Poly.X_pow_eq_monomial, Poly.coeff_monomial,
          if_neg (by omega), KField.sub_zero, KField.zero_mul, KField.add_zero,
          ih (by omega), KField.one_mul]

/-- Exact Taylor order and leading coefficient at x ∈ K. -/
def ExactVal {K : Type} [KField K] (p : Poly K) (x : K) (e : Nat) (c : K) : Prop :=
  ∃ g : Poly K, p = (Poly.X - Poly.C x) ^ e * g ∧ Poly.eval g x = c

namespace ExactVal

variable {K : Type} [KField K]

theorem dvd {p : Poly K} {x : K} {e : Nat} {c : K} (h : ExactVal p x e c) :
    ((Poly.X - Poly.C x) ^ e) ∣ₚ p := by
  rcases h with ⟨g, hg, _⟩; exact ⟨g, hg⟩

theorem not_dvd_succ {p : Poly K} {x : K} {e : Nat} {c : K} (h : ExactVal p x e c) (hc : c ≠ 0) :
    ¬ (((Poly.X - Poly.C x) ^ (e + 1)) ∣ₚ p) := by
  rcases h with ⟨g, rfl, hgx⟩
  rintro ⟨q, hq⟩
  have hcancel : g = (Poly.X - Poly.C x) * q := by
    apply Poly.mul_left_cancel (Poly.pow_ne_zero (Poly.linear_ne_zero x) e)
    rw [hq, Poly.pow_succ, Poly.mul_assoc]
  have hev := congrArg (fun r => Poly.eval r x) hcancel
  rw [hgx, Poly.eval_mul, Poly.eval_sub, Poly.eval_X, Poly.eval_C, KField.sub_self, KField.zero_mul] at hev
  exact hc hev

theorem of_eval (p : Poly K) (x : K) : ExactVal p x 0 (Poly.eval p x) :=
  ⟨p, (Poly.one_mul p).symm, rfl⟩

theorem mul {p1 p2 : Poly K} {x : K} {e1 e2 : Nat} {c1 c2 : K}
    (h1 : ExactVal p1 x e1 c1) (h2 : ExactVal p2 x e2 c2) :
    ExactVal (p1 * p2) x (e1 + e2) (c1 * c2) := by
  rcases h1 with ⟨g1, rfl, hg1⟩
  rcases h2 with ⟨g2, rfl, hg2⟩
  refine ⟨g1 * g2, ?_, by rw [Poly.eval_mul, hg1, hg2]⟩
  rw [Poly.pow_add, Poly.mul_assoc, ← Poly.mul_assoc g1, Poly.mul_comm g1 ((Poly.X - Poly.C x) ^ e2),
      Poly.mul_assoc ((Poly.X - Poly.C x) ^ e2), ← Poly.mul_assoc]

theorem add {p1 p2 : Poly K} {x : K} {e : Nat} {c1 c2 : K}
    (h1 : ExactVal p1 x e c1) (h2 : ExactVal p2 x e c2) :
    ExactVal (p1 + p2) x e (c1 + c2) := by
  rcases h1 with ⟨g1, rfl, hg1⟩
  rcases h2 with ⟨g2, rfl, hg2⟩
  exact ⟨g1 + g2, (Poly.left_distrib _ _ _).symm, by rw [Poly.eval_add, hg1, hg2]⟩

theorem add_right_gt {p1 p2 : Poly K} {x : K} {e : Nat} {c1 c2 : K}
    (h1 : ExactVal p1 x e c1) (h2 : ExactVal p2 x (e + 1) c2) :
    ExactVal (p1 + p2) x e c1 := by
  rcases h1 with ⟨g1, rfl, hg1⟩
  rcases h2 with ⟨g2, rfl, _⟩
  refine ⟨g1 + (Poly.X - Poly.C x) * g2, ?_, ?_⟩
  · rw [Poly.left_distrib, Poly.pow_succ, Poly.mul_assoc]
  · rw [Poly.eval_add, hg1, Poly.eval_mul, Poly.eval_sub, Poly.eval_X, Poly.eval_C,
        KField.sub_self, KField.zero_mul, KField.add_zero]

theorem one_sub_X_pow_zero (n : Nat) (x : K) :
    ExactVal (1 - Poly.X ^ n : Poly K) x 0 (1 - x ^ n) := by
  refine ⟨1 - Poly.X ^ n, (Poly.one_mul _).symm, ?_⟩
  rw [Poly.eval_sub, Poly.eval_one, Poly.eval_pow, Poly.eval_X]

theorem one_sub_X_pow_one {n : Nat} (hn : 1 ≤ n) {x : K} (hx : x ^ n = 1) :
    ExactVal (1 - Poly.X ^ n : Poly K) x 1 (-(KField.ofNat n * x ^ (n - 1))) := by
  have hroot : Poly.eval (1 - Poly.X ^ n : Poly K) x = 0 := by
    rw [Poly.eval_sub, Poly.eval_one, Poly.eval_pow, Poly.eval_X, hx, KField.sub_self]
  rcases (Poly.root_iff_dvd _ x).mp hroot with ⟨g, hg⟩
  refine ⟨g, by rw [Poly.pow_one]; exact hg, ?_⟩
  have hder := congrArg Poly.deriv hg
  rw [Poly.deriv_mul] at hder
  have hlin : Poly.deriv (Poly.X - Poly.C x : Poly K) = 1 := by
    apply Poly.ext; intro k
    rw [Poly.coeff_deriv, Poly.coeff_sub, Poly.coeff_X, Poly.coeff_C, Poly.coeff_one]
    by_cases hk : k = 0
    · subst hk; rw [if_pos rfl, if_neg (by omega), if_pos rfl, KField.sub_zero, KField.ofNat_one, KField.mul_one]
    · rw [if_neg (by omega), if_neg (by omega), if_neg hk, KField.sub_zero, KField.mul_zero]
  rw [hlin, Poly.one_mul] at hder
  have hderL : Poly.deriv (1 - Poly.X ^ n : Poly K) = -(Poly.C (KField.ofNat n) * Poly.X ^ (n - 1)) := by
    apply Poly.ext; intro k
    have h0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
    rw [Poly.coeff_deriv, Poly.coeff_sub, Poly.coeff_one, if_neg h0, Poly.X_pow_eq_monomial,
        Poly.coeff_monomial, KField.zero_sub, KField.mul_neg, Poly.coeff_neg, Poly.C_mul,
        Poly.X_pow_eq_monomial, Poly.coeff_monomial]
    by_cases hk : k = n - 1
    · subst hk
      have h1 : n - 1 + 1 = n := by omega
      rw [h1, if_pos rfl, if_pos rfl, KField.mul_one]
    · rw [if_neg (by omega), if_neg hk, KField.mul_zero, KField.mul_zero, KField.neg_zero]
  rw [hderL] at hder
  have hev := congrArg (fun r => Poly.eval r x) hder
  rw [Poly.eval_neg, Poly.eval_mul, Poly.eval_C, Poly.eval_pow, Poly.eval_X,
      Poly.eval_add, Poly.eval_mul, Poly.eval_sub, Poly.eval_X, Poly.eval_C,
      KField.sub_self, KField.zero_mul, KField.add_zero] at hev
  exact hev.symm

theorem X_pow (n : Nat) (x : K) : ExactVal (Poly.X ^ n : Poly K) x 0 (x ^ n) := by
  refine ⟨Poly.X ^ n, (Poly.one_mul _).symm, ?_⟩
  rw [Poly.eval_pow, Poly.eval_X]

end ExactVal

/-! ### Exact Valuation at x = 1 via Positive Residue Sequence ρ_k -/

def rho_seq : Nat → Q
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | k + 1 => (KField.ofNat (k - 1) * rho_seq k + 1) / KField.ofNat (2 * k - 1)

theorem rho_seq_step {k : Nat} (hk : 2 ≤ k) :
    rho_seq (k + 1) = (KField.ofNat (k - 1) * rho_seq k + 1) / KField.ofNat (2 * k - 1) := by
  cases k with
  | zero => omega
  | succ k' => cases k' with | zero => omega | succ k'' => rfl

theorem rho_seq_pos {k : Nat} (hk : 2 ≤ k) : Q.isPos (rho_seq k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 1
    · subst hk2; exact Q.isPos_one
    · rw [rho_seq_step (by omega)]
      exact Q.isPos_div
        (Q.isPos_add (Q.isPos_mul (Q.isPos_ofNat (by omega)) (ih (by omega))) Q.isPos_one)
        (Q.isPos_ofNat (by omega))

theorem local_val_at_one {K : Type} [CharZeroField K] {k : Nat} (hk : 2 ≤ k) :
    ∃ q1 : K, q1 ≠ 0 ∧
      ExactVal (mapPoly (K := K) (Q_poly k)) 1 (k - 1) q1 ∧
      ExactVal (mapPoly (K := K) (P_poly k)) 1 (k - 2) (-(Q.embed (rho_seq k) * q1)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 1
    · subst hk2
      refine ⟨-(1 : K), by
        intro h; have := congrArg (- ·) h; rw [KField.neg_neg, KField.neg_zero] at this
        exact KField.one_ne_zero this, ?_, ?_⟩
      · have hQ : mapPoly (K := K) (Q_poly 2) = 1 - Poly.X ^ 1 := by
          show mapPoly (1 - Poly.X) = 1 - Poly.X ^ 1
          rw [mapPoly.sub, mapPoly.one, mapPoly.X, Poly.pow_one]
        rw [hQ]
        have h1 := ExactVal.one_sub_X_pow_one (K := K) (n := 1) (by omega) (KField.one_pow 1)
        rw [KField.ofNat_one, KField.one_pow, KField.mul_one] at h1
        exact h1
      · have hP : mapPoly (K := K) (P_poly 2) = 1 := mapPoly.one
        rw [hP]
        have hrho : Q.embed (K := K) (rho_seq 2) = 1 := Q.embed_one
        rw [hrho, KField.one_mul, KField.neg_neg]
        exact ⟨1, (Poly.one_mul 1).symm, Poly.eval_one 1⟩
    · have hk' : 2 ≤ k := by omega
      rcases ih hk' with ⟨q1, hq1_ne, hQ, hP⟩
      have h2k1_ne : (KField.ofNat (2 * k - 1) : K) ≠ 0 := CharZeroField.ofNat_ne_zero _ (by omega)
      have h2k1_Q_ne : (KField.ofNat (2 * k - 1) : Q) ≠ 0 := CharZeroField.ofNat_ne_zero _ (by omega)
      let q1' : K := -(KField.ofNat (2 * k - 1)) * q1
      have hq1'_ne : q1' ≠ 0 := by
        apply KField.mul_ne_zero _ hq1_ne
        intro h; have := congrArg (- ·) h; rw [KField.neg_neg, KField.neg_zero] at this
        exact h2k1_ne this
      refine ⟨q1', hq1'_ne, ?_, ?_⟩
      · rw [Q_poly_step hk', mapPoly.mul, mapPoly.sub, mapPoly.one, mapPoly.pow, mapPoly.X]
        have hf := ExactVal.one_sub_X_pow_one (K := K) (n := 2 * k - 1) (by omega) (KField.one_pow _)
        rw [KField.one_pow, KField.mul_one] at hf
        have hmul := ExactVal.mul hf hQ
        have he : 1 + (k - 1) = k := by omega
        rw [he] at hmul; exact hmul
      · rw [P_poly_step hk', mapPoly.add, mapPoly.mul, mapPoly.mul, mapPoly.sub, mapPoly.one,
            mapPoly.pow, mapPoly.X]
        have hf1 := ExactVal.one_sub_X_pow_one (K := K) (n := k - 1) (by omega) (KField.one_pow _)
        rw [KField.one_pow, KField.mul_one] at hf1
        have hterm1 := ExactVal.mul hf1 hP
        have he1 : 1 + (k - 2) = k - 1 := by omega
        rw [he1] at hterm1
        have hf2 := ExactVal.X_pow (K := K) (k - 1) 1
        rw [KField.one_pow] at hf2
        have hterm2 := ExactVal.mul hf2 hQ
        rw [Nat.zero_add, KField.one_mul] at hterm2
        have hsum := ExactVal.add hterm1 hterm2
        have hcoeff_eq : -(KField.ofNat (k - 1) : K) * -(Q.embed (rho_seq k) * q1) + q1 =
                         -(Q.embed (rho_seq (k + 1)) * q1') := by
          rw [rho_seq_step hk', Q.embed_div _ _ h2k1_Q_ne, Q.embed_add, Q.embed_mul,
              Q.embed_ofNat, Q.embed_one, Q.embed_ofNat]
          rw [KField.neg_mul_neg]
          change (KField.ofNat (k - 1) : K) * (Q.embed (rho_seq k) * q1) + q1 =
                 -(((KField.ofNat (k - 1) * Q.embed (rho_seq k) + 1) / KField.ofNat (2 * k - 1)) *
                   (-(KField.ofNat (2 * k - 1)) * q1))
          rw [KField.neg_mul, KField.mul_neg, KField.neg_neg, ← KField.mul_assoc (_ / _),
              KField.div_mul_cancel h2k1_ne, KField.right_distrib, KField.one_mul, KField.mul_assoc]
        rw [hcoeff_eq] at hsum
        exact hsum

/-! ### Finite q-Chu-Vandermonde Identity and Specialization -/

def qPoch {K : Type} [KField K] (a q : K) (n : Nat) : K :=
  KField.finProd n (fun i => 1 - a * q ^ i)

theorem qPoch_zero {K : Type} [KField K] (a q : K) : qPoch a q 0 = 1 := rfl
theorem qPoch_succ {K : Type} [KField K] (a q : K) (n : Nat) :
    qPoch a q (n + 1) = qPoch a q n * (1 - a * q ^ n) := rfl

theorem qPoch_succ_shift {K : Type} [KField K] (a q : K) (n : Nat) :
    qPoch a q (n + 1) = (1 - a) * qPoch (a * q) q n := by
  induction n with
  | zero => rw [qPoch_succ, qPoch_zero, qPoch_zero, KField.one_mul, KField.mul_one, KField.pow_zero, KField.mul_one]
  | succ n ih =>
    rw [qPoch_succ, ih, qPoch_succ, KField.mul_assoc]
    congr 2; congr 1
    rw [KField.pow_succ, KField.mul_comm (q ^ n) q, ← KField.mul_assoc]

theorem qPoch_vanish {K : Type} [KField K] {q : K} (hq : q ≠ 0) (m : Nat) :
    qPoch (KField.inv q ^ m) q (m + 1) = 0 := by
  rw [qPoch_succ]
  have h1 : KField.inv q ^ m * q ^ m = 1 := by
    rw [← KField.mul_pow, KField.inv_mul_cancel hq, KField.one_pow]
  rw [h1, KField.sub_self, KField.mul_zero]

theorem qPoch_pascal {K : Type} [KField K] {q : K} (hq : q ≠ 0) (m j : Nat) :
    qPoch (KField.inv q ^ (m + 1)) q (j + 1) =
    qPoch (KField.inv q ^ m) q (j + 1) -
      KField.inv q ^ (m + 1) * (1 - q ^ (j + 1)) * qPoch (KField.inv q ^ m) q j := by
  have hshift : KField.inv q ^ (m + 1) * q = KField.inv q ^ m := by
    rw [KField.pow_succ, KField.mul_assoc, KField.inv_mul_cancel hq, KField.mul_one]
  rw [qPoch_succ_shift, hshift, qPoch_succ]
  have hr : qPoch (KField.inv q ^ m) q j * (1 - KField.inv q ^ m * q ^ j) -
            KField.inv q ^ (m + 1) * (1 - q ^ (j + 1)) * qPoch (KField.inv q ^ m) q j =
            ((1 - KField.inv q ^ m * q ^ j) - KField.inv q ^ (m + 1) * (1 - q ^ (j + 1))) *
            qPoch (KField.inv q ^ m) q j := by
    rw [KField.mul_comm (qPoch _ _ j), ← KField.sub_mul]
  rw [hr]
  congr 1
  have hterm : KField.inv q ^ (m + 1) * q ^ (j + 1) = KField.inv q ^ m * q ^ j := by
    rw [KField.pow_succ q j, KField.mul_comm (q ^ j) q, ← KField.mul_assoc, hshift]
  rw [KField.mul_sub, KField.mul_one, hterm]
  -- (1 - a) - (b - a) = 1 - b
  have hsimp : ∀ a b : K, (1 - a) - (b - a) = 1 - b := by
    intro a b
    rw [KField.sub_eq_add_neg, KField.sub_eq_add_neg, KField.sub_eq_add_neg, KField.sub_eq_add_neg,
        KField.neg_add, KField.neg_neg, KField.add_assoc, ← KField.add_assoc (-a),
        KField.add_comm (-a) (-b), KField.add_assoc (-b), KField.add_left_neg, KField.add_zero]
  exact (hsimp _ _).symm

/-- Finite q-Chu-Vandermonde identity in any KField K. -/
theorem q_chu_vandermonde {K : Type} [KField K] {q : K} (hq : q ≠ 0) :
    ∀ (m : Nat), (∀ i, 1 ≤ i → i ≤ m → 1 - q ^ i ≠ 0) → ∀ (b : K),
      KField.finSum (m + 1) (fun j => (qPoch (KField.inv q ^ m) q j * qPoch b q j / qPoch q q j) * q ^ j) =
      b ^ m := by
  intro m
  induction m with
  | zero =>
    intro _ b
    rw [KField.finSum_succ, KField.finSum_zero, KField.zero_add,
        qPoch_zero, qPoch_zero, qPoch_zero, KField.one_mul, KField.div_one,
        KField.pow_zero, KField.mul_one, KField.pow_zero]
  | succ m ih =>
    intro hden b
    have hden_m : ∀ i, 1 ≤ i → i ≤ m → 1 - q ^ i ≠ 0 := fun i h1 h2 => hden i h1 (by omega)
    have hqPoch_ne : ∀ j, j ≤ m + 1 → qPoch q q j ≠ 0 := by
      intro j hj
      apply KField.finProd_ne_zero
      intro i hi
      have hpow : q * q ^ i = q ^ (i + 1) := by rw [KField.pow_succ, KField.mul_comm]
      rw [hpow]; exact hden (i + 1) (by omega) (by omega)
    rw [KField.finSum_succ_shift]
    have hterm0 : (qPoch (KField.inv q ^ (m + 1)) q 0 * qPoch b q 0 / qPoch q q 0) * q ^ 0 =
                  (qPoch (KField.inv q ^ m) q 0 * qPoch b q 0 / qPoch q q 0) * q ^ 0 := rfl
    have hsplit : KField.finSum (m + 1) (fun j =>
        (qPoch (KField.inv q ^ (m + 1)) q (j + 1) * qPoch b q (j + 1) / qPoch q q (j + 1)) * q ^ (j + 1)) =
      KField.finSum (m + 1) (fun j =>
        (qPoch (KField.inv q ^ m) q (j + 1) * qPoch b q (j + 1) / qPoch q q (j + 1)) * q ^ (j + 1)) +
      KField.finSum (m + 1) (fun j =>
        -(KField.inv q ^ m * (1 - b)) *
        ((qPoch (KField.inv q ^ m) q j * qPoch (b * q) q j / qPoch q q j) * q ^ j)) := by
      rw [← KField.finSum_add]
      apply KField.finSum_congr; intro j hj
      rw [qPoch_pascal hq m j, KField.sub_mul, KField.sub_eq_add_neg, KField.add_div,
          KField.right_distrib, KField.neg_div, KField.neg_mul]
      congr 1
      have hden_j1 : qPoch q q (j + 1) = qPoch q q j * (1 - q ^ (j + 1)) := by
        rw [qPoch_succ]; congr 2; rw [KField.pow_succ, KField.mul_comm]
      have h1q_ne : 1 - q ^ (j + 1) ≠ 0 := hden (j + 1) (by omega) (by omega)
      have hqPj_ne : qPoch q q j ≠ 0 := hqPoch_ne j (by omega)
      have hshift : KField.inv q ^ (m + 1) * q = KField.inv q ^ m := by
        rw [KField.pow_succ, KField.mul_assoc, KField.inv_mul_cancel hq, KField.mul_one]
      rw [KField.neg_mul]; congr 1
      rw [hden_j1, qPoch_succ_shift b q j, KField.pow_succ q j]
      -- Simplify fraction by cancelling (1 - q^(j+1))
      have hcancel :
          (KField.inv q ^ (m + 1) * (1 - q ^ (j + 1)) * qPoch (KField.inv q ^ m) q j *
           ((1 - b) * qPoch (b * q) q j) / (qPoch q q j * (1 - q ^ (j + 1)))) * (q ^ j * q) =
          KField.inv q ^ m * (1 - b) *
          ((qPoch (KField.inv q ^ m) q j * qPoch (b * q) q j / qPoch q q j) * q ^ j) := by
        have hL : (KField.inv q ^ (m + 1) * (1 - q ^ (j + 1)) * qPoch (KField.inv q ^ m) q j *
                   ((1 - b) * qPoch (b * q) q j)) / (qPoch q q j * (1 - q ^ (j + 1))) =
                  (KField.inv q ^ (m + 1) * (1 - b) *
                   (qPoch (KField.inv q ^ m) q j * qPoch (b * q) q j)) / qPoch q q j := by
          rw [KField.div_eq_iff (KField.mul_ne_zero hqPj_ne h1q_ne)]
          rw [← KField.mul_assoc (_ / _), KField.div_mul_cancel hqPj_ne]
          -- both sides are products of the same 5 factors
          have hrearr : ∀ a1 a2 a3 a4 a5 : K,
              a1 * a2 * a3 * (a4 * a5) = a1 * a4 * (a3 * a5) * a2 := by
            intro a1 a2 a3 a4 a5
            calc a1 * a2 * a3 * (a4 * a5)
                = a1 * (a2 * (a3 * (a4 * a5))) := by rw [KField.mul_assoc, KField.mul_assoc]
              _ = a1 * ((a3 * (a4 * a5)) * a2) := by rw [KField.mul_comm a2]
              _ = a1 * (a4 * (a3 * a5) * a2) := by
                  congr 2; rw [← KField.mul_assoc a3, KField.mul_comm a3 a4, KField.mul_assoc a4]
              _ = a1 * a4 * (a3 * a5) * a2 := by rw [← KField.mul_assoc, ← KField.mul_assoc]
          exact hrearr _ _ _ _ _
        rw [hL]
        -- Now move q next to inv q^(m+1) to get inv q^m
        rw [KField.div_def, KField.div_def]
        have hrearr2 : ∀ u v w x y z : K,
            u * v * w * x * (y * z) = (u * z) * v * (w * x * y) := by
          intro u v w x y z
          calc u * v * w * x * (y * z)
              = u * v * (w * x * y) * z := by rw [← KField.mul_assoc, ← KField.mul_assoc, KField.mul_assoc (u * v)]
            _ = u * (v * (w * x * y)) * z := by rw [KField.mul_assoc u v]
            _ = u * (z * (v * (w * x * y))) := by rw [KField.mul_assoc u, KField.mul_comm (v * _) z]
            _ = (u * z) * v * (w * x * y) := by rw [← KField.mul_assoc, ← KField.mul_assoc]
        rw [hrearr2, hshift]
      exact hcancel
    have hshift_sum : qPoch (KField.inv q ^ m) q 0 * qPoch b q 0 / qPoch q q 0 * q ^ 0 +
        KField.finSum (m + 1) (fun j => qPoch (KField.inv q ^ m) q (j + 1) * qPoch b q (j + 1) / qPoch q q (j + 1) * q ^ (j + 1)) =
        KField.finSum (m + 2) (fun j => qPoch (KField.inv q ^ m) q j * qPoch b q j / qPoch q q j * q ^ j) :=
      (KField.finSum_succ_shift (m + 1) (fun j => qPoch (KField.inv q ^ m) q j * qPoch b q j / qPoch q q j * q ^ j)).symm
    rw [hterm0, hsplit, ← KField.add_assoc, hshift_sum, KField.finSum_succ,
        qPoch_vanish hq m, KField.zero_mul, KField.zero_div, KField.zero_mul, KField.add_zero,
        ih hden_m b, ← KField.finSum_mul_left, ih hden_m (b * q), KField.mul_pow]
    -- b^m + -(inv q^m * (1 - b)) * (b^m * q^m) = b^(m+1)
    have hqinv : KField.inv q ^ m * q ^ m = 1 := by
      rw [← KField.mul_pow, KField.inv_mul_cancel hq, KField.one_pow]
    calc b ^ m + -(KField.inv q ^ m * (1 - b)) * (b ^ m * q ^ m)
        = b ^ m + -((KField.inv q ^ m * q ^ m) * ((1 - b) * b ^ m)) := by
            rw [KField.neg_mul]; congr 1
            rw [KField.mul_assoc, ← KField.mul_assoc (1 - b), KField.mul_comm (1 - b) (b ^ m),
                KField.mul_assoc (b ^ m), KField.mul_comm (1 - b) (q ^ m), ← KField.mul_assoc (b ^ m),
                KField.mul_comm (b ^ m) (q ^ m), ← KField.mul_assoc (KField.inv q ^ m),
                ← KField.mul_assoc (KField.inv q ^ m), KField.mul_assoc (KField.inv q ^ m * q ^ m),
                KField.mul_comm (b ^ m) (1 - b)]
      _ = b ^ m + -(b ^ m - b ^ (m + 1)) := by
            rw [hqinv, KField.one_mul, KField.sub_mul, KField.one_mul, KField.pow_succ, KField.mul_comm b (b ^ m)]
      _ = b ^ (m + 1) := by
            rw [KField.sub_eq_add_neg, KField.neg_add, KField.neg_neg, ← KField.add_assoc,
                KField.add_right_neg, KField.zero_add]

/-- Specialized q-Chu-Vandermonde at a primitive (2m+1)-th root of unity ζ. -/
theorem q_chu_vandermonde_spec {K : Type} [KField K] {ζ : K} {m : Nat} (hm : 1 ≤ m)
    (hprim : IsPrimRoot ζ (2 * m + 1)) :
    KField.finSum (m + 1) (fun j =>
      ζ ^ j * (KField.finProd j (fun i => 1 - ζ ^ (2 * i + 1)) /
               KField.finProd j (fun i => 1 - ζ ^ (i + 1)))) =
    (-(KField.inv ζ ^ m)) ^ m := by
  have hζ_ne : ζ ≠ 0 := hprim.ne_zero
  have hden : ∀ i, 1 ≤ i → i ≤ m → 1 - ζ ^ i ≠ 0 := by
    intro i h1 h2 h0
    have := KField.sub_eq_zero.mp h0
    exact hprim.2.2 i (by omega) (by omega) this.symm
  have hmain := q_chu_vandermonde hζ_ne m hden (-(KField.inv ζ ^ m))
  rw [← hmain]
  apply KField.finSum_congr; intro j hj
  have hnum : KField.finProd j (fun i => 1 - ζ ^ (2 * i + 1)) =
              qPoch (KField.inv ζ ^ m) ζ j * qPoch (-(KField.inv ζ ^ m)) ζ j := by
    unfold qPoch
    rw [← KField.finProd_mul]
    apply KField.finProd_congr; intro i hi
    have hsq : (KField.inv ζ ^ m * ζ ^ i) * (KField.inv ζ ^ m * ζ ^ i) = ζ ^ (2 * i + 1) := by
      have h2m : KField.inv ζ ^ m * KField.inv ζ ^ m = ζ := by
        rw [← KField.pow_add]
        have hinv_pow : KField.inv ζ ^ (m + m) * ζ ^ (m + m) = 1 := by
          rw [← KField.mul_pow, KField.inv_mul_cancel hζ_ne, KField.one_pow]
        have h2m1 : ζ ^ (m + m) * ζ = 1 := by
          have : m + m + 1 = 2 * m + 1 := by omega
          rw [← KField.pow_succ, this, hprim.2.1]
        calc KField.inv ζ ^ (m + m)
            = KField.inv ζ ^ (m + m) * 1 := (KField.mul_one _).symm
          _ = KField.inv ζ ^ (m + m) * (ζ ^ (m + m) * ζ) := by rw [h2m1]
          _ = (KField.inv ζ ^ (m + m) * ζ ^ (m + m)) * ζ := (KField.mul_assoc _ _ _).symm
          _ = ζ := by rw [hinv_pow, KField.one_mul]
      calc (KField.inv ζ ^ m * ζ ^ i) * (KField.inv ζ ^ m * ζ ^ i)
          = (KField.inv ζ ^ m * KField.inv ζ ^ m) * (ζ ^ i * ζ ^ i) := by
              rw [KField.mul_assoc, ← KField.mul_assoc (ζ ^ i), KField.mul_comm (ζ ^ i) (KField.inv ζ ^ m),
                  KField.mul_assoc (KField.inv ζ ^ m), ← KField.mul_assoc]
        _ = ζ * ζ ^ (i + i) := by rw [h2m, KField.pow_add]
        _ = ζ ^ (2 * i + 1) := by
            have : 2 * i + 1 = (i + i) + 1 := by omega
            rw [this, KField.pow_succ, KField.mul_comm]
    rw [KField.neg_mul, KField.sub_eq_add_neg 1 (-(_)), KField.neg_neg,
        KField.sub_mul, KField.one_mul, KField.left_distrib, KField.mul_one,
        KField.sub_eq_add_neg (1 + _), KField.neg_add, ← KField.add_assoc, KField.add_assoc 1,
        KField.add_right_neg, KField.add_zero, hsq, ← KField.sub_eq_add_neg]
  have hden_eq : KField.finProd j (fun i => 1 - ζ ^ (i + 1)) = qPoch ζ ζ j := by
    unfold qPoch
    apply KField.finProd_congr; intro i _
    rw [KField.pow_succ, KField.mul_comm]
  rw [hnum, hden_eq, KField.mul_comm]

/-! ### Cycle Constants ω₁, ω₂ and Positive Rational Sequence u_a -/

def omega1 {K : Type} [KField K] (ζ : K) (m : Nat) : K :=
  KField.finProd m (fun j => 1 - ζ ^ (j + 1)) / KField.finProd m (fun r => 1 - ζ ^ (2 * r + 1))

def omega2 {K : Type} [KField K] (ζ : K) (m : Nat) : K :=
  KField.finProd m (fun r => 1 - ζ ^ (m + 1 + r)) / KField.finProd m (fun r => 1 - ζ ^ (2 * r + 2))

theorem omega1_ne_zero {K : Type} [KField K] {ζ : K} {m : Nat} (hprim : IsPrimRoot ζ (2 * m + 1)) :
    omega1 ζ m ≠ 0 := by
  unfold omega1
  apply KField.div_ne_zero
  · apply KField.finProd_ne_zero; intro j hj h0
    exact hprim.2.2 (j + 1) (by omega) (by omega) (KField.sub_eq_zero.mp h0).symm
  · apply KField.finProd_ne_zero; intro r hr h0
    exact hprim.2.2 (2 * r + 1) (by omega) (by omega) (KField.sub_eq_zero.mp h0).symm

theorem omega2_ne_zero {K : Type} [KField K] {ζ : K} {m : Nat} (hprim : IsPrimRoot ζ (2 * m + 1)) :
    omega2 ζ m ≠ 0 := by
  unfold omega2
  apply KField.div_ne_zero
  · apply KField.finProd_ne_zero; intro r hr h0
    exact hprim.2.2 (m + 1 + r) (by omega) (by omega) (KField.sub_eq_zero.mp h0).symm
  · apply KField.finProd_ne_zero; intro r hr h0
    exact hprim.2.2 (2 * r + 2) (by omega) (by omega) (KField.sub_eq_zero.mp h0).symm

theorem omega1_mul_omega2 {K : Type} [KField K] {ζ : K} {m : Nat} (hprim : IsPrimRoot ζ (2 * m + 1)) :
    omega1 ζ m * omega2 ζ m = 1 := by
  unfold omega1 omega2
  have hd1 : KField.finProd m (fun r => 1 - ζ ^ (2 * r + 1)) ≠ 0 := by
    apply KField.finProd_ne_zero; intro r hr h0
    exact hprim.2.2 (2 * r + 1) (by omega) (by omega) (KField.sub_eq_zero.mp h0).symm
  have hd2 : KField.finProd m (fun r => 1 - ζ ^ (2 * r + 2)) ≠ 0 := by
    apply KField.finProd_ne_zero; intro r hr h0
    exact hprim.2.2 (2 * r + 2) (by omega) (by omega) (KField.sub_eq_zero.mp h0).symm
  rw [KField.mul_div_mul hd1 hd2]
  have hnum : KField.finProd m (fun j => 1 - ζ ^ (j + 1)) * KField.finProd m (fun r => 1 - ζ ^ (m + 1 + r)) =
              KField.finProd (2 * m) (fun j => 1 - ζ ^ (j + 1)) := by
    have h2m : 2 * m = m + m := by omega
    rw [h2m, KField.finProd_add_split]
    congr 1; apply KField.finProd_congr; intro r _; congr 2; omega
  have hden : KField.finProd m (fun r => 1 - ζ ^ (2 * r + 1)) * KField.finProd m (fun r => 1 - ζ ^ (2 * r + 2)) =
              KField.finProd (2 * m) (fun j => 1 - ζ ^ (j + 1)) := by
    exact (KField.finProd_even_odd m (fun j => 1 - ζ ^ (j + 1))).symm
  rw [hnum, hden]
  exact KField.div_self (KField.finProd_ne_zero fun j hj h0 =>
    hprim.2.2 (j + 1) (by omega) (by omega) (KField.sub_eq_zero.mp h0).symm)

def u_seq : Nat → Q
  | 0 => 1
  | a + 1 => 1 + (KField.ofNat (a + 1) / KField.ofNat (2 * a + 1)) * u_seq a

theorem u_seq_pos (a : Nat) : Q.isPos (u_seq a) := by
  induction a with
  | zero => exact Q.isPos_one
  | succ a ih =>
    unfold u_seq
    exact Q.isPos_add Q.isPos_one
      (Q.isPos_mul (Q.isPos_div (Q.isPos_ofNat (by omega)) (Q.isPos_ofNat (by omega))) ih)

/-- Core Local Valuation Theorem at any primitive odd d-th root of unity ζ (d = 2m + 1 ≥ 3). -/
theorem local_val_at_prim_odd {K : Type} [CharZeroField K] {ζ : K} {m : Nat} (hm : 1 ≤ m)
    (hprim : IsPrimRoot ζ (2 * m + 1)) :
    let d := 2 * m + 1
    let N0 : K := omega1 ζ m * (-(KField.inv ζ ^ m)) ^ m
    ∀ a : Nat,
      (∀ r : Nat, r ≤ m - 1 →
        ∃ qk pk : K, qk ≠ 0 ∧
          ExactVal (mapPoly (K := K) (Q_poly (a * d + 2 + r))) ζ a qk ∧
          ExactVal (mapPoly (K := K) (P_poly (a * d + 2 + r))) ζ a pk) ∧
      (∀ s : Nat, s ≤ m →
        ∃ qk pk : K, qk ≠ 0 ∧
          ExactVal (mapPoly (K := K) (Q_poly (a * d + m + 2 + s))) ζ (a + 1) qk ∧
          ExactVal (mapPoly (K := K) (P_poly (a * d + m + 2 + s))) ζ a pk ∧
          pk / qk =
            (KField.finProd s (fun i => 1 - ζ ^ (m + 1 + i)) /
             KField.finProd s (fun i => 1 - ζ ^ (2 * i + 2))) *
            ((Q.embed (u_seq a) * N0) / (-(KField.ofNat ((2 * a + 1) * d) * KField.inv ζ)))) := by
  intro d N0
  have hd_def : d = 2 * m + 1 := rfl
  have hζ_ne : ζ ≠ 0 := hprim.ne_zero
  have hzd : ζ ^ d = 1 := hprim.2.1
  have hpow_cd : ∀ c : Nat, ζ ^ (c * d) = 1 := by
    intro c; rw [Nat.mul_comm c d, KField.pow_mul, hzd, KField.one_pow]
  have hpow_mod : ∀ c n : Nat, ζ ^ (c * d + n) = ζ ^ n := by
    intro c n; rw [KField.pow_add, hpow_cd, KField.one_mul]
  have hpow_pred : ∀ c : Nat, 1 ≤ c → ζ ^ (c * d - 1) = KField.inv ζ := by
    intro c hc
    have hcd1 : (c * d - 1) + 1 = c * d := by
      have : 1 ≤ c * d := Nat.mul_pos hc (by omega)
      omega
    have hmul : ζ ^ (c * d - 1) * ζ = 1 := by
      rw [← KField.pow_succ, hcd1, hpow_cd]
    calc ζ ^ (c * d - 1) = ζ ^ (c * d - 1) * (ζ * KField.inv ζ) := by rw [KField.mul_inv_cancel hζ_ne, KField.mul_one]
      _ = (ζ ^ (c * d - 1) * ζ) * KField.inv ζ := (KField.mul_assoc _ _ _).symm
      _ = KField.inv ζ := by rw [hmul, KField.one_mul]
  have h1_sub_ne : ∀ j : Nat, 1 ≤ j → j < d → 1 - ζ ^ j ≠ 0 := by
    intro j h1 h2 h0; exact hprim.2.2 j h1 h2 (KField.sub_eq_zero.mp h0).symm
  have h1_sub_ζ_ne : 1 - ζ ≠ 0 := by
    have h := h1_sub_ne 1 (by omega) (by omega); rw [KField.pow_one] at h; exact h
  have hA_ne : ∀ j : Nat, j ≤ m → KField.finProd j (fun i => 1 - ζ ^ (2 * i + 1)) ≠ 0 := by
    intro j hj; apply KField.finProd_ne_zero; intro i hi; exact h1_sub_ne (2 * i + 1) (by omega) (by omega)
  have hB_ne : ∀ j : Nat, j ≤ m → KField.finProd j (fun i => 1 - ζ ^ (i + 1)) ≠ 0 := by
    intro j hj; apply KField.finProd_ne_zero; intro i hi; exact h1_sub_ne (i + 1) (by omega) (by omega)
  have hC_ne : ∀ s : Nat, s ≤ m → KField.finProd s (fun i => 1 - ζ ^ (2 * i + 2)) ≠ 0 := by
    intro s hs; apply KField.finProd_ne_zero; intro i hi; exact h1_sub_ne (2 * i + 2) (by omega) (by omega)
  have hN0_eq : N0 = omega1 ζ m * KField.finSum (m + 1) (fun j =>
      ζ ^ j * (KField.finProd j (fun i => 1 - ζ ^ (2 * i + 1)) /
               KField.finProd j (fun i => 1 - ζ ^ (i + 1)))) := by
    rw [q_chu_vandermonde_spec hm hprim]
  -- Helper 1: Phase 1 propagation from r = 0 to r = m - 1
  have phase1 : ∀ (a : Nat) (X0 q0 p0 : K), q0 ≠ 0 →
      ExactVal (mapPoly (K := K) (Q_poly (a * d + 2))) ζ a q0 →
      ExactVal (mapPoly (K := K) (P_poly (a * d + 2))) ζ a p0 →
      (1 - ζ) * (p0 / q0) = X0 + 1 →
      ∀ r : Nat, r ≤ m - 1 →
        ∃ qk pk : K, qk ≠ 0 ∧
          ExactVal (mapPoly (K := K) (Q_poly (a * d + 2 + r))) ζ a qk ∧
          ExactVal (mapPoly (K := K) (P_poly (a * d + 2 + r))) ζ a pk ∧
          (KField.finProd (r + 1) (fun i => 1 - ζ ^ (2 * i + 1)) /
           KField.finProd r (fun i => 1 - ζ ^ (i + 1))) * (pk / qk) =
          X0 + KField.finSum (r + 1) (fun j => ζ ^ j * (KField.finProd j (fun i => 1 - ζ ^ (2 * i + 1)) /
                                                        KField.finProd j (fun i => 1 - ζ ^ (i + 1)))) := by
    intro a X0 q0 p0 hq0_ne hQ0 hP0 hinit r
    induction r with
    | zero =>
      intro _
      refine ⟨q0, p0, hq0_ne, hQ0, hP0, ?_⟩
      rw [KField.finProd_succ, KField.finProd_zero, KField.finProd_zero, KField.one_mul, KField.div_one, KField.pow_one,
          KField.finSum_succ, KField.finSum_zero, KField.zero_add, KField.pow_zero,
          KField.finProd_zero, KField.finProd_zero, KField.div_one, KField.mul_one]
      exact hinit
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨qk, pk, hqk_ne, hQk, hPk, hrec⟩
      have hstep_idx : a * d + 2 + (r + 1) = (a * d + 2 + r) + 1 := by omega
      have hk2 : 2 ≤ a * d + 2 + r := by omega
      have h2k1_eq : 2 * (a * d + 2 + r) - 1 = (2 * a) * d + (2 * (r + 1) + 1) := by
        have : 2 * (a * d) = (2 * a) * d := (Nat.mul_assoc 2 a d).symm; omega
      have hk1_eq : (a * d + 2 + r) - 1 = a * d + (r + 1) := by omega
      let qk' : K := (1 - ζ ^ (2 * (r + 1) + 1)) * qk
      let pk' : K := (1 - ζ ^ (r + 1)) * pk + ζ ^ (r + 1) * qk
      have h1s_ne : 1 - ζ ^ (2 * (r + 1) + 1) ≠ 0 := h1_sub_ne (2 * (r + 1) + 1) (by omega) (by omega)
      have h1r_ne : 1 - ζ ^ (r + 1) ≠ 0 := h1_sub_ne (r + 1) (by omega) (by omega)
      have hqk'_ne : qk' ≠ 0 := KField.mul_ne_zero h1s_ne hqk_ne
      refine ⟨qk', pk', hqk'_ne, ?_, ?_, ?_⟩
      · rw [hstep_idx, Q_poly_step hk2, h2k1_eq, mapPoly.mul, mapPoly.sub, mapPoly.one, mapPoly.pow, mapPoly.X]
        have hf := ExactVal.one_sub_X_pow_zero (K := K) ((2 * a) * d + (2 * (r + 1) + 1)) ζ
        rw [hpow_mod] at hf
        have hmul := ExactVal.mul hf hQk
        rw [Nat.zero_add] at hmul; exact hmul
      · rw [hstep_idx, P_poly_step hk2, hk1_eq, mapPoly.add, mapPoly.mul, mapPoly.mul, mapPoly.sub,
            mapPoly.one, mapPoly.pow, mapPoly.X]
        have hf1 := ExactVal.one_sub_X_pow_zero (K := K) (a * d + (r + 1)) ζ
        rw [hpow_mod] at hf1
        have hf2 := ExactVal.X_pow (K := K) (a * d + (r + 1)) ζ
        rw [hpow_mod] at hf2
        have h1 := ExactVal.mul hf1 hPk; rw [Nat.zero_add] at h1
        have h2 := ExactVal.mul hf2 hQk; rw [Nat.zero_add] at h2
        exact ExactVal.add h1 h2
      · rw [KField.finSum_succ, ← KField.add_assoc, ← hrec]
        have hAr_ne := hA_ne (r + 1) (by omega)
        have hBr_ne := hB_ne r (by omega)
        have hBr1_ne := hB_ne (r + 1) (by omega)
        have hpk'_div : pk' / qk' = ((1 - ζ ^ (r + 1)) * (pk / qk) + ζ ^ (r + 1)) / (1 - ζ ^ (2 * (r + 1) + 1)) := by
          rw [KField.div_eq_iff hqk'_ne]
          show (1 - ζ ^ (r + 1)) * pk + ζ ^ (r + 1) * qk =
               (((1 - ζ ^ (r + 1)) * (pk / qk) + ζ ^ (r + 1)) / (1 - ζ ^ (2 * (r + 1) + 1))) *
               ((1 - ζ ^ (2 * (r + 1) + 1)) * qk)
          rw [← KField.mul_assoc, KField.div_mul_cancel h1s_ne, KField.right_distrib,
              KField.mul_assoc, KField.div_mul_cancel hqk_ne]
        rw [hpk'_div, KField.finProd_succ (r + 1)]
        rw [KField.mul_div_mul hBr1_ne h1s_ne]
        have hden_ne : KField.finProd (r + 1) (fun i => 1 - ζ ^ (i + 1)) * (1 - ζ ^ (2 * (r + 1) + 1)) ≠ 0 :=
          KField.mul_ne_zero hBr1_ne h1s_ne
        rw [KField.div_eq_iff hden_ne, KField.finProd_succ r (fun i => 1 - ζ ^ (i + 1)), KField.right_distrib]
        have hT1 : (KField.finProd (r + 1) (fun i => 1 - ζ ^ (2 * i + 1)) /
                    KField.finProd r (fun i => 1 - ζ ^ (i + 1))) * (pk / qk) *
                   ((KField.finProd r (fun i => 1 - ζ ^ (i + 1)) * (1 - ζ ^ (r + 1))) *
                    (1 - ζ ^ (2 * (r + 1) + 1))) =
                   (KField.finProd (r + 1) (fun i => 1 - ζ ^ (2 * i + 1)) * (1 - ζ ^ (2 * (r + 1) + 1))) *
                   ((1 - ζ ^ (r + 1)) * (pk / qk)) := by
          let hA := KField.finProd (r + 1) (fun i => 1 - ζ ^ (2 * i + 1))
          let hB := KField.finProd r (fun i => 1 - ζ ^ (i + 1))
          calc (hA / hB) * (pk / qk) * ((hB * (1 - ζ ^ (r + 1))) * (1 - ζ ^ (2 * (r + 1) + 1)))
              = ((hA / hB) * hB) * ((1 - ζ ^ (2 * (r + 1) + 1)) * ((1 - ζ ^ (r + 1)) * (pk / qk))) := by
                  rw [KField.mul_assoc (hA / hB), KField.mul_assoc (hA / hB),
                      ← KField.mul_assoc (pk / qk), KField.mul_comm (pk / qk) (hB * (1 - ζ ^ (r + 1))),
                      KField.mul_assoc hB, KField.mul_assoc hB, KField.mul_comm ((1 - ζ ^ (r + 1)) * (pk / qk)),
                      ← KField.mul_assoc (hA / hB)]
            _ = (hA * (1 - ζ ^ (2 * (r + 1) + 1))) * ((1 - ζ ^ (r + 1)) * (pk / qk)) := by
                  rw [KField.div_mul_cancel hBr_ne, KField.mul_assoc]
        have hT2 : ζ ^ (r + 1) * (KField.finProd (r + 1) (fun i => 1 - ζ ^ (2 * i + 1)) /
                                  (KField.finProd r (fun i => 1 - ζ ^ (i + 1)) * (1 - ζ ^ (r + 1)))) *
                   ((KField.finProd r (fun i => 1 - ζ ^ (i + 1)) * (1 - ζ ^ (r + 1))) *
                    (1 - ζ ^ (2 * (r + 1) + 1))) =
                   (KField.finProd (r + 1) (fun i => 1 - ζ ^ (2 * i + 1)) * (1 - ζ ^ (2 * (r + 1) + 1))) *
                   ζ ^ (r + 1) := by
          rw [KField.mul_assoc (ζ ^ (r + 1)), ← KField.mul_assoc (KField.finProd (r + 1) _ / _),
              KField.div_mul_cancel (KField.mul_ne_zero hBr_ne h1r_ne),
              KField.mul_comm (ζ ^ (r + 1))]
        rw [KField.left_distrib, hT1, hT2]
  -- Helper 2: Phase 2 propagation from Phase 1 end (r = m - 1) to s = 0..m
  have phase2 : ∀ (a : Nat) (X0 qm pm : K), qm ≠ 0 →
      ExactVal (mapPoly (K := K) (Q_poly (a * d + m + 1))) ζ a qm →
      ExactVal (mapPoly (K := K) (P_poly (a * d + m + 1))) ζ a pm →
      (KField.finProd m (fun i => 1 - ζ ^ (2 * i + 1)) /
       KField.finProd (m - 1) (fun i => 1 - ζ ^ (i + 1))) * (pm / qm) =
      X0 + KField.finSum m (fun j => ζ ^ j * (KField.finProd j (fun i => 1 - ζ ^ (2 * i + 1)) /
                                              KField.finProd j (fun i => 1 - ζ ^ (i + 1)))) →
      ∀ s : Nat, s ≤ m →
        ∃ qk pk : K, qk ≠ 0 ∧
          ExactVal (mapPoly (K := K) (Q_poly (a * d + m + 2 + s))) ζ (a + 1) qk ∧
          ExactVal (mapPoly (K := K) (P_poly (a * d + m + 2 + s))) ζ a pk ∧
          pk / qk =
            (KField.finProd s (fun i => 1 - ζ ^ (m + 1 + i)) /
             KField.finProd s (fun i => 1 - ζ ^ (2 * i + 2))) *
            ((omega1 ζ m * X0 + N0) / (-(KField.ofNat ((2 * a + 1) * d) * KField.inv ζ))) := by
    intro a X0 qm pm hqm_ne hQm hPm hrec s
    induction s with
    | zero =>
      intro _
      have hidx : a * d + m + 2 + 0 = (a * d + m + 1) + 1 := by omega
      have hk2 : 2 ≤ a * d + m + 1 := by omega
      have h2k1 : 2 * (a * d + m + 1) - 1 = (2 * a + 1) * d := by
        have : (2 * a + 1) * d = 2 * (a * d) + d := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        omega
      have hk1 : (a * d + m + 1) - 1 = a * d + m := by omega
      have hden_ne : -(KField.ofNat ((2 * a + 1) * d) * KField.inv ζ) ≠ 0 := by
        intro h
        have h1 : (KField.ofNat ((2 * a + 1) * d) : K) * KField.inv ζ = 0 := by
          have := congrArg (- ·) h; rw [KField.neg_neg, KField.neg_zero] at this; exact this
        exact KField.mul_ne_zero (CharZeroField.ofNat_ne_zero _ (by omega)) (KField.inv_ne_zero hζ_ne) h1
      let q' : K := -(KField.ofNat ((2 * a + 1) * d) * KField.inv ζ) * qm
      let p' : K := (1 - ζ ^ m) * pm + ζ ^ m * qm
      have hq'_ne : q' ≠ 0 := KField.mul_ne_zero hden_ne hqm_ne
      refine ⟨q', p', hq'_ne, ?_, ?_, ?_⟩
      · rw [hidx, Q_poly_step hk2, h2k1, mapPoly.mul, mapPoly.sub, mapPoly.one, mapPoly.pow, mapPoly.X]
        have hpow1 : ζ ^ ((2 * a + 1) * d) = 1 := hpow_cd (2 * a + 1)
        have hf := ExactVal.one_sub_X_pow_one (K := K) (n := (2 * a + 1) * d) (by omega) hpow1
        rw [hpow_pred (2 * a + 1) (by omega)] at hf
        have hmul := ExactVal.mul hf hQm
        have he : 1 + a = a + 1 := by omega
        rw [he] at hmul; exact hmul
      · rw [hidx, P_poly_step hk2, mapPoly.add, mapPoly.mul, mapPoly.mul, mapPoly.sub,
            mapPoly.one, mapPoly.pow, mapPoly.X]
        have hf1 := ExactVal.one_sub_X_pow_zero (K := K) ((a * d + m + 1) - 1) ζ
        rw [hk1, hpow_mod] at hf1
        have hf2 := ExactVal.X_pow (K := K) ((a * d + m + 1) - 1) ζ
        rw [hk1, hpow_mod] at hf2
        have h1 := ExactVal.mul hf1 hPm; rw [Nat.zero_add] at h1
        have h2 := ExactVal.mul hf2 hQm; rw [Nat.zero_add] at h2
        exact ExactVal.add h1 h2
      · rw [KField.finProd_zero, KField.finProd_zero, KField.div_one, KField.one_mul]
        have hnum_eq : (1 - ζ ^ m) * (pm / qm) + ζ ^ m = omega1 ζ m * X0 + N0 := by
          have hAm_ne := hA_ne m (Nat.le_refl m)
          have hBm_ne := hB_ne m (Nat.le_refl m)
          have hBm1_ne := hB_ne (m - 1) (by omega)
          have hBm_split : KField.finProd m (fun i => 1 - ζ ^ (i + 1)) =
                           KField.finProd (m - 1) (fun i => 1 - ζ ^ (i + 1)) * (1 - ζ ^ m) := by
            have hm1 : m = (m - 1) + 1 := by omega
            conv => lhs; rw [hm1, KField.finProd_succ]
            rw [← hm1]
          have hstep1 : (1 - ζ ^ m) * (pm / qm) =
                        omega1 ζ m * (X0 + KField.finSum m (fun j => ζ ^ j * (KField.finProd j (fun i => 1 - ζ ^ (2 * i + 1)) /
                                                                               KField.finProd j (fun i => 1 - ζ ^ (i + 1))))) := by
            rw [← hrec, ← KField.mul_assoc]
            congr 1
            unfold omega1
            rw [hBm_split, KField.mul_div_mul hAm_ne hBm1_ne]
            symm
            rw [KField.div_eq_iff (KField.mul_ne_zero hAm_ne hBm1_ne)]
            rw [KField.mul_comm (KField.finProd (m - 1) _) (1 - ζ ^ m),
                KField.mul_assoc (1 - ζ ^ m), KField.mul_comm (KField.finProd (m - 1) _)]
          have hstep2 : ζ ^ m = omega1 ζ m * (ζ ^ m * (KField.finProd m (fun i => 1 - ζ ^ (2 * i + 1)) /
                                                       KField.finProd m (fun i => 1 - ζ ^ (i + 1)))) := by
            unfold omega1
            rw [KField.mul_comm (ζ ^ m), ← KField.mul_assoc, KField.mul_div_mul hAm_ne hBm_ne,
                KField.mul_comm (KField.finProd m (fun i => 1 - ζ ^ (i + 1))),
                KField.div_self (KField.mul_ne_zero hAm_ne hBm_ne), KField.one_mul]
          rw [hstep1, hN0_eq, KField.finSum_succ m, KField.left_distrib, KField.left_distrib,
              KField.add_assoc, ← hstep2]
        rw [← hnum_eq, KField.div_eq_iff hq'_ne]
        show (1 - ζ ^ m) * pm + ζ ^ m * qm =
             (((1 - ζ ^ m) * (pm / qm) + ζ ^ m) / (-(KField.ofNat ((2 * a + 1) * d) * KField.inv ζ))) *
             (-(KField.ofNat ((2 * a + 1) * d) * KField.inv ζ) * qm)
        rw [← KField.mul_assoc, KField.div_mul_cancel hden_ne, KField.right_distrib,
            KField.mul_assoc, KField.div_mul_cancel hqm_ne]
    | succ s ih =>
      intro hs
      rcases ih (by omega) with ⟨qk, pk, hqk_ne, hQk, hPk, hrat⟩
      have hidx : a * d + m + 2 + (s + 1) = (a * d + m + 2 + s) + 1 := by omega
      have hk2 : 2 ≤ a * d + m + 2 + s := by omega
      have hk1 : (a * d + m + 2 + s) - 1 = a * d + (m + 1 + s) := by omega
      have h2k1 : 2 * (a * d + m + 2 + s) - 1 = (2 * a + 1) * d + (2 * s + 2) := by
        have : (2 * a + 1) * d = 2 * (a * d) + d := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        omega
      have h1d_ne : 1 - ζ ^ (2 * s + 2) ≠ 0 := h1_sub_ne (2 * s + 2) (by omega) (by omega)
      let q' : K := (1 - ζ ^ (2 * s + 2)) * qk
      let p' : K := (1 - ζ ^ (m + 1 + s)) * pk
      have hq'_ne : q' ≠ 0 := KField.mul_ne_zero h1d_ne hqk_ne
      refine ⟨q', p', hq'_ne, ?_, ?_, ?_⟩
      · rw [hidx, Q_poly_step hk2, h2k1, mapPoly.mul, mapPoly.sub, mapPoly.one, mapPoly.pow, mapPoly.X]
        have hf := ExactVal.one_sub_X_pow_zero (K := K) ((2 * a + 1) * d + (2 * s + 2)) ζ
        rw [hpow_mod] at hf
        have hmul := ExactVal.mul hf hQk
        rw [Nat.zero_add] at hmul; exact hmul
      · rw [hidx, P_poly_step hk2, hk1, mapPoly.add, mapPoly.mul, mapPoly.mul, mapPoly.sub,
            mapPoly.one, mapPoly.pow, mapPoly.X]
        have hf1 := ExactVal.one_sub_X_pow_zero (K := K) (a * d + (m + 1 + s)) ζ
        rw [hpow_mod] at hf1
        have hf2 := ExactVal.X_pow (K := K) (a * d + (m + 1 + s)) ζ
        have h1 := ExactVal.mul hf1 hPk; rw [Nat.zero_add] at h1
        have h2 := ExactVal.mul hf2 hQk; rw [Nat.zero_add] at h2
        exact ExactVal.add_right_gt h1 h2
      · have hratio_step : p' / q' = ((1 - ζ ^ (m + 1 + s)) / (1 - ζ ^ (2 * s + 2))) * (pk / qk) := by
          rw [KField.mul_div_mul h1d_ne hqk_ne]
        rw [hratio_step, hrat, ← KField.mul_assoc, KField.finProd_succ s, KField.finProd_succ s,
            KField.mul_div_mul h1d_ne (hC_ne s (by omega)), KField.mul_comm (1 - ζ ^ (m + 1 + s)),
            KField.mul_comm (1 - ζ ^ (2 * s + 2))]
  -- Main induction on cycle index a
  intro a
  induction a with
  | zero =>
    have hQ0 : ExactVal (mapPoly (K := K) (Q_poly (0 * d + 2))) ζ 0 (1 - ζ) := by
      have hidx : 0 * d + 2 = 2 := by omega
      rw [hidx]
      have hQ : mapPoly (K := K) (Q_poly 2) = 1 - Poly.X ^ 1 := by
        show mapPoly (1 - Poly.X) = 1 - Poly.X ^ 1
        rw [mapPoly.sub, mapPoly.one, mapPoly.X, Poly.pow_one]
      rw [hQ]
      have h0 := ExactVal.one_sub_X_pow_zero (K := K) 1 ζ
      rw [KField.pow_one] at h0; exact h0
    have hP0 : ExactVal (mapPoly (K := K) (P_poly (0 * d + 2))) ζ 0 1 := by
      have hidx : 0 * d + 2 = 2 := by omega
      rw [hidx]; change ExactVal (mapPoly (1 : Poly Q)) ζ 0 1
      rw [mapPoly.one]; exact ⟨1, (Poly.one_mul 1).symm, Poly.eval_one ζ⟩
    have hinit : (1 - ζ) * ((1 : K) / (1 - ζ)) = 0 + 1 := by
      rw [KField.mul_div_assoc, KField.mul_one, KField.div_self h1_sub_ζ_ne, KField.zero_add]
    have hP1 := phase1 0 0 (1 - ζ) 1 h1_sub_ζ_ne hQ0 hP0 hinit
    rcases hP1 (m - 1) (Nat.le_refl _) with ⟨qm, pm, hqm_ne, hQm, hPm, hrecm⟩
    have hidxm : 0 * d + 2 + (m - 1) = 0 * d + m + 1 := by omega
    have hm1 : (m - 1) + 1 = m := by omega
    rw [hidxm] at hQm hPm
    rw [hm1] at hrecm
    have hP2 := phase2 0 0 qm pm hqm_ne hQm hPm hrecm
    refine ⟨fun r hr => ?_, fun s hs => ?_⟩
    · rcases hP1 r hr with ⟨qk, pk, hqk_ne, hQk, hPk, _⟩
      exact ⟨qk, pk, hqk_ne, hQk, hPk⟩
    · rcases hP2 s hs with ⟨qk, pk, hqk_ne, hQk, hPk, hrat⟩
      refine ⟨qk, pk, hqk_ne, hQk, hPk, ?_⟩
      rw [hrat, KField.mul_zero, KField.zero_add]
      have hu0 : Q.embed (K := K) (u_seq 0) = 1 := Q.embed_one
      rw [hu0, KField.one_mul]
  | succ a ih =>
    rcases ih with ⟨_, hprevP2⟩
    rcases hprevP2 m (Nat.le_refl m) with ⟨qend, pend, hqend_ne, hQend, hPend, hrat_end⟩
    have hend_idx : a * d + m + 2 + m = (a + 1) * d + 1 := by
      have : (a + 1) * d = a * d + d := by rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hend_idx] at hQend hPend
    have hstep_idx : (a + 1) * d + 2 = ((a + 1) * d + 1) + 1 := by omega
    have hk2 : 2 ≤ (a + 1) * d + 1 := by omega
    have h2k1 : 2 * ((a + 1) * d + 1) - 1 = (2 * (a + 1)) * d + 1 := by
      have : 2 * ((a + 1) * d) = (2 * (a + 1)) * d := (Nat.mul_assoc 2 (a + 1) d).symm
      omega
    have hk1 : ((a + 1) * d + 1) - 1 = (a + 1) * d := by omega
    let q0 : K := (1 - ζ) * qend
    let p0 : K := (-(KField.ofNat ((a + 1) * d) * KField.inv ζ)) * pend + qend
    have hq0_ne : q0 ≠ 0 := KField.mul_ne_zero h1_sub_ζ_ne hqend_ne
    have hQ0 : ExactVal (mapPoly (K := K) (Q_poly ((a + 1) * d + 2))) ζ (a + 1) q0 := by
      rw [hstep_idx, Q_poly_step hk2, h2k1, mapPoly.mul, mapPoly.sub, mapPoly.one, mapPoly.pow, mapPoly.X]
      have hf := ExactVal.one_sub_X_pow_zero (K := K) ((2 * (a + 1)) * d + 1) ζ
      rw [hpow_mod, KField.pow_one] at hf
      have hmul := ExactVal.mul hf hQend
      rw [Nat.zero_add] at hmul; exact hmul
    have hP0 : ExactVal (mapPoly (K := K) (P_poly ((a + 1) * d + 2))) ζ (a + 1) p0 := by
      rw [hstep_idx, P_poly_step hk2, mapPoly.add, mapPoly.mul, mapPoly.mul, mapPoly.sub,
          mapPoly.one, mapPoly.pow, mapPoly.X]
      have hpow1 : ζ ^ ((a + 1) * d) = 1 := hpow_cd (a + 1)
      have hf1 := ExactVal.one_sub_X_pow_one (K := K) (n := (a + 1) * d) (by omega) hpow1
      rw [hpow_pred (a + 1) (by omega)] at hf1
      have h1 := ExactVal.mul hf1 hPend
      have he1 : 1 + a = a + 1 := by omega
      rw [he1] at h1
      have hf2 := ExactVal.X_pow (K := K) ((a + 1) * d) ζ
      rw [hpow1] at hf2
      have h2 := ExactVal.mul hf2 hQend
      rw [Nat.zero_add, KField.one_mul] at h2
      rw [hk1]
      exact ExactVal.add h1 h2
    let X0 : K := Q.embed (KField.ofNat (a + 1) / KField.ofNat (2 * a + 1)) * omega2 ζ m * (Q.embed (u_seq a) * N0)
    have hinit : (1 - ζ) * (p0 / q0) = X0 + 1 := by
      have h2a1_Q_ne : (KField.ofNat (2 * a + 1) : Q) ≠ 0 := CharZeroField.ofNat_ne_zero _ (by omega)
      have h2a1_ne : (KField.ofNat (2 * a + 1) : K) ≠ 0 := CharZeroField.ofNat_ne_zero _ (by omega)
      have hinvζ_ne : KField.inv ζ ≠ 0 := KField.inv_ne_zero hζ_ne
      have hden_ne : -(KField.ofNat ((2 * a + 1) * d) * KField.inv ζ) ≠ 0 := by
        intro h
        have h1 : (KField.ofNat ((2 * a + 1) * d) : K) * KField.inv ζ = 0 := by
          have := congrArg (- ·) h; rw [KField.neg_neg, KField.neg_zero] at this; exact this
        exact KField.mul_ne_zero (CharZeroField.ofNat_ne_zero _ (Nat.mul_ne_zero (by omega) (by omega))) hinvζ_ne h1
      have hstep : (1 - ζ) * (p0 / q0) =
                   (-(KField.ofNat ((a + 1) * d) * KField.inv ζ)) * (pend / qend) + 1 := by
        rw [KField.mul_div_assoc, KField.div_eq_iff hq0_ne]
        symm
        change ((-(KField.ofNat ((a + 1) * d) * KField.inv ζ)) * (pend / qend) + 1) * ((1 - ζ) * qend) =
               (1 - ζ) * ((-(KField.ofNat ((a + 1) * d) * KField.inv ζ)) * pend + qend)
        rw [KField.right_distrib, KField.one_mul, KField.left_distrib]
        congr 1
        rw [KField.mul_comm (1 - ζ) qend, ← KField.mul_assoc, KField.mul_assoc (-(KField.ofNat ((a + 1) * d) * KField.inv ζ)),
            KField.div_mul_cancel hqend_ne, KField.mul_comm _ (1 - ζ)]
      rw [hstep, hrat_end]
      congr 1
      change (-(KField.ofNat ((a + 1) * d) * KField.inv ζ)) *
             (omega2 ζ m * ((Q.embed (u_seq a) * N0) / (-(KField.ofNat ((2 * a + 1) * d) * KField.inv ζ)))) =
             Q.embed (KField.ofNat (a + 1) / KField.ofNat (2 * a + 1)) * omega2 ζ m * (Q.embed (u_seq a) * N0)
      rw [Q.embed_div _ _ h2a1_Q_ne, Q.embed_ofNat, Q.embed_ofNat]
      have hfrac : (-(KField.ofNat ((a + 1) * d) * KField.inv ζ)) /
                   (-(KField.ofNat ((2 * a + 1) * d) * KField.inv ζ)) =
                   (KField.ofNat (a + 1) : K) / KField.ofNat (2 * a + 1) := by
        rw [KField.div_eq_iff hden_ne, KField.ofNat_mul, KField.ofNat_mul,
            KField.mul_neg, ← KField.mul_assoc, ← KField.mul_assoc, KField.div_mul_cancel h2a1_ne]
      calc (-(KField.ofNat ((a + 1) * d) * KField.inv ζ)) *
           (omega2 ζ m * ((Q.embed (u_seq a) * N0) / (-(KField.ofNat ((2 * a + 1) * d) * KField.inv ζ))))
          = ((-(KField.ofNat ((a + 1) * d) * KField.inv ζ)) /
             (-(KField.ofNat ((2 * a + 1) * d) * KField.inv ζ))) *
            (omega2 ζ m * (Q.embed (u_seq a) * N0)) := by
              rw [KField.div_def, KField.div_def]
              have hrearr : ∀ u v w x : K, u * (v * (w * x)) = (u * x) * (v * w) := by
                intro u v w x
                calc u * (v * (w * x)) = u * ((v * w) * x) := by rw [KField.mul_assoc v w x]
                  _ = u * (x * (v * w)) := by rw [KField.mul_comm (v * w) x]
                  _ = (u * x) * (v * w) := (KField.mul_assoc u x (v * w)).symm
              exact hrearr _ _ _ _
        _ = ((KField.ofNat (a + 1) : K) / KField.ofNat (2 * a + 1)) * omega2 ζ m * (Q.embed (u_seq a) * N0) := by
              rw [hfrac, KField.mul_assoc]
    have hP1 := phase1 (a + 1) X0 q0 p0 hq0_ne hQ0 hP0 hinit
    rcases hP1 (m - 1) (Nat.le_refl _) with ⟨qm, pm, hqm_ne, hQm, hPm, hrecm⟩
    have hidxm : (a + 1) * d + 2 + (m - 1) = (a + 1) * d + m + 1 := by omega
    have hm1 : (m - 1) + 1 = m := by omega
    rw [hidxm] at hQm hPm
    rw [hm1] at hrecm
    have hP2 := phase2 (a + 1) X0 qm pm hqm_ne hQm hPm hrecm
    have hu_eq : omega1 ζ m * X0 + N0 = Q.embed (u_seq (a + 1)) * N0 := by
      unfold u_seq
      rw [Q.embed_add, Q.embed_one, Q.embed_mul, KField.right_distrib, KField.one_mul, KField.add_comm]
      congr 1
      change omega1 ζ m * (Q.embed (KField.ofNat (a + 1) / KField.ofNat (2 * a + 1)) * omega2 ζ m *
                           (Q.embed (u_seq a) * N0)) =
             Q.embed (KField.ofNat (a + 1) / KField.ofNat (2 * a + 1)) * Q.embed (u_seq a) * N0
      calc omega1 ζ m * (Q.embed (KField.ofNat (a + 1) / KField.ofNat (2 * a + 1)) * omega2 ζ m * (Q.embed (u_seq a) * N0))
          = (omega1 ζ m * omega2 ζ m) * (Q.embed (KField.ofNat (a + 1) / KField.ofNat (2 * a + 1)) * (Q.embed (u_seq a) * N0)) := by
              rw [← KField.mul_assoc, KField.mul_comm (Q.embed (KField.ofNat (a + 1) / KField.ofNat (2 * a + 1))) (omega2 ζ m),
                  ← KField.mul_assoc (omega1 ζ m), KField.mul_assoc (omega1 ζ m * omega2 ζ m)]
        _ = Q.embed (KField.ofNat (a + 1) / KField.ofNat (2 * a + 1)) * Q.embed (u_seq a) * N0 := by
              rw [omega1_mul_omega2 hprim, KField.one_mul, KField.mul_assoc]
    refine ⟨fun r hr => ?_, fun s hs => ?_⟩
    · rcases hP1 r hr with ⟨qk, pk, hqk_ne, hQk, hPk, _⟩
      exact ⟨qk, pk, hqk_ne, hQk, hPk⟩
    · rcases hP2 s hs with ⟨qk, pk, hqk_ne, hQk, hPk, hrat⟩
      refine ⟨qk, pk, hqk_ne, hQk, hPk, ?_⟩
      rw [hrat, hu_eq]

/-! ### Part 3D: Least Period Formula, Polynomial Divisibility, Power Series Bridge, and Main Theorem -/

def lcmOddPhase (k : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 =>
      let prev := lcmOddPhase k d
      let n := d + 1
      if 3 ≤ n ∧ n % 2 = 1 ∧ ((2 * k - 3) / n) % 2 = 1 then Nat.lcm prev n else prev

def leastPeriodS (k : Nat) : Nat := lcmOddPhase k (2 * k - 3)

theorem lcmOddPhase_pos (k B : Nat) : 0 < lcmOddPhase k B := by
  induction B with
  | zero => exact Nat.zero_lt_one
  | succ d ih =>
    dsimp only [lcmOddPhase]
    split
    · next h => exact Nat.lcm_pos ih (by omega)
    · exact ih

theorem leastPeriodS_pos (k : Nat) : 0 < leastPeriodS k :=
  lcmOddPhase_pos k (2 * k - 3)

theorem dvd_lcmOddPhase_of_cond {k B d : Nat} (hd3 : 3 ≤ d) (hdB : d ≤ B)
    (hodd : d % 2 = 1) (hphase : ((2 * k - 3) / d) % 2 = 1) :
    d ∣ lcmOddPhase k B := by
  induction B with
  | zero => omega
  | succ b ih =>
    dsimp only [lcmOddPhase]
    by_cases hdb : d = b + 1
    · subst hdb
      have hcond : 3 ≤ b + 1 ∧ (b + 1) % 2 = 1 ∧ ((2 * k - 3) / (b + 1)) % 2 = 1 := ⟨hd3, hodd, hphase⟩
      rw [if_pos hcond]
      exact Nat.dvd_lcm_right _ _
    · have hle : d ≤ b := by omega
      have hprev := ih hle
      split
      · exact Nat.dvd_trans hprev (Nat.dvd_lcm_left _ _)
      · exact hprev

theorem dvd_leastPeriodS_of_odd_phase {k d : Nat} (hd3 : 3 ≤ d)
    (hodd : d % 2 = 1) (hphase : ((2 * k - 3) / d) % 2 = 1) :
    d ∣ leastPeriodS k := by
  have hdle : d ≤ 2 * k - 3 := Classical.byContradiction fun hlt => by
    have hgt : 2 * k - 3 < d := by omega
    rw [Nat.div_eq_of_lt hgt] at hphase
    omega
  exact dvd_lcmOddPhase_of_cond hd3 hdle hodd hphase

theorem lcmOddPhase_dvd_of_all_dvd {k B M : Nat}
    (h : ∀ d : Nat, 3 ≤ d → d ≤ B → d % 2 = 1 → ((2 * k - 3) / d) % 2 = 1 → d ∣ M) :
    lcmOddPhase k B ∣ M := by
  induction B with
  | zero => exact Nat.one_dvd M
  | succ b ih =>
    dsimp only [lcmOddPhase]
    have hprev : lcmOddPhase k b ∣ M := ih (fun d h1 h2 h3 h4 => h d h1 (by omega) h3 h4)
    split
    · next hcond =>
      exact Nat.lcm_dvd hprev (h (b + 1) hcond.1 (Nat.le_refl _) hcond.2.1 hcond.2.2)
    · exact hprev

theorem leastPeriodS_dvd_of_all_dvd {k M : Nat}
    (h : ∀ d : Nat, 3 ≤ d → d % 2 = 1 → ((2 * k - 3) / d) % 2 = 1 → d ∣ M) :
    leastPeriodS k ∣ M :=
  lcmOddPhase_dvd_of_all_dvd (fun d h1 _ h3 h4 => h d h1 h3 h4)

/-! #### ExactVal ↔ Linear Power Divisibility -/

theorem ExactVal.pow_dvd {K : Type} [KField K] {p : Poly K} {x : K} {e : Nat} {c : K}
    (h : ExactVal p x e c) : ((Poly.X - Poly.C x) ^ e) ∣ₚ p := by
  rcases h with ⟨g, hg, _⟩
  exact ⟨g, hg⟩

theorem ExactVal.not_pow_succ_dvd {K : Type} [KField K] {p : Poly K} {x : K} {e : Nat} {c : K}
    (h : ExactVal p x e c) (hc : c ≠ 0) : ¬ (((Poly.X - Poly.C x) ^ (e + 1)) ∣ₚ p) := by
  rcases h with ⟨g, hg, hgx⟩
  intro ⟨h2, hh2⟩
  have hlin_ne : (Poly.X - Poly.C x : Poly K) ≠ 0 := by
    intro h0
    have := congrArg (fun r => r.coeff 1) h0
    rw [Poly.coeff_sub, Poly.coeff_X, Poly.coeff_C, if_pos rfl, if_neg (by omega),
        Poly.coeff_zero, KField.sub_zero] at this
    exact KField.one_ne_zero this
  have hpow_ne : ∀ n : Nat, (Poly.X - Poly.C x : Poly K) ^ n ≠ 0 := by
    intro n; induction n with
    | zero =>
      rw [Poly.pow_zero]
      intro h0
      have := congrArg (fun r => r.coeff 0) h0
      rw [Poly.coeff_one, if_pos rfl, Poly.coeff_zero] at this
      exact KField.one_ne_zero this
    | succ n ih => rw [Poly.pow_succ]; exact Poly.mul_ne_zero ih hlin_ne
  have heq : (Poly.X - Poly.C x) ^ e * g = (Poly.X - Poly.C x) ^ e * ((Poly.X - Poly.C x) * h2) := by
    rw [← hg, hh2, Poly.pow_succ, Poly.mul_assoc]
  have hg_eq : g = (Poly.X - Poly.C x) * h2 := Poly.mul_left_cancel (hpow_ne e) heq
  have hev : Poly.eval g x = 0 := by
    rw [hg_eq, Poly.eval_mul, Poly.eval_sub, Poly.eval_X, Poly.eval_C, KField.sub_self, KField.zero_mul]
  rw [hgx] at hev
  exact hc hev

theorem ExactVal.le_of_pow_dvd {K : Type} [KField K] {p : Poly K} {x : K} {e j : Nat} {c : K}
    (h : ExactVal p x e c) (hc : c ≠ 0) (hdvd : ((Poly.X - Poly.C x) ^ j) ∣ₚ p) : j ≤ e := by
  apply Classical.byContradiction
  intro hgt
  have hge : e + 1 ≤ j := by omega
  have hsub : ((Poly.X - Poly.C x) ^ (e + 1)) ∣ₚ ((Poly.X - Poly.C x) ^ j) := by
    refine ⟨(Poly.X - Poly.C x) ^ (j - (e + 1)), ?_⟩
    rw [← Poly.pow_add]
    have : e + 1 + (j - (e + 1)) = j := by omega
    rw [this]
  exact h.not_pow_succ_dvd hc (Poly.dvd_trans hsub hdvd)

theorem poly_pow_dvd_pow {K : Type} [KField K] (p : Poly K) {a b : Nat} (hab : a ≤ b) :
    (p ^ a) ∣ₚ (p ^ b) := by
  refine ⟨p ^ (b - a), ?_⟩
  rw [← Poly.pow_add]
  have : a + (b - a) = b := by omega
  rw [this]

/-! #### Roots of Q_poly are Odd Roots of Unity -/

theorem Q_poly_root_is_odd_root_of_unity {K : Type} [CharZeroField K] {k : Nat} (hk : 2 ≤ k)
    {ζ : K} (hroot : Poly.eval (mapPoly (K := K) (Q_poly k)) ζ = 0) :
    ∃ n : Nat, 1 ≤ n ∧ n % 2 = 1 ∧ ζ ^ n = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      have hQ : mapPoly (K := K) (Q_poly 2) = 1 - Poly.X := by
        show mapPoly (1 - Poly.X) = 1 - Poly.X
        rw [mapPoly.sub, mapPoly.one, mapPoly.X]
      rw [hQ, Poly.eval_sub, Poly.eval_one, Poly.eval_X] at hroot
      exact ⟨1, by omega, by omega, by rw [KField.pow_one]; exact (KField.sub_eq_zero.mp hroot).symm⟩
    · have hk2 : 2 ≤ k := by omega
      rw [Q_poly_step hk2, mapPoly.mul, mapPoly.sub, mapPoly.one, mapPoly.pow, mapPoly.X,
          Poly.eval_mul, Poly.eval_sub, Poly.eval_one, Poly.eval_pow, Poly.eval_X] at hroot
      rcases KField.mul_eq_zero hroot with h1 | h2
      · exact ⟨2 * k - 1, by omega, by omega, (KField.sub_eq_zero.mp h1).symm⟩
      · exact ih hk2 h2

theorem exists_primRoot_of_pow_eq_one_odd {K : Type} [KField K] {ζ : K} {n : Nat}
    (hn : 1 ≤ n) (hodd : n % 2 = 1) (hzn : ζ ^ n = 1) :
    ∃ d : Nat, 1 ≤ d ∧ d % 2 = 1 ∧ IsPrimRoot ζ d := by
  suffices ∀ B : Nat, (∃ d : Nat, 1 ≤ d ∧ d ≤ B ∧ ζ ^ d = 1) →
      ∃ d : Nat, 1 ≤ d ∧ ζ ^ d = 1 ∧ (∀ j : Nat, 1 ≤ j → j < d → ζ ^ j ≠ 1) by
    rcases this n ⟨n, hn, Nat.le_refl n, hzn⟩ with ⟨d, hd1, hzd, hmin⟩
    have hprim : IsPrimRoot ζ d := ⟨hd1, hzd, hmin⟩
    have hdn : d ∣ n := (hprim.pow_eq_one_iff n).mp hzn
    have hd_odd : d % 2 = 1 := Classical.byContradiction fun hne => by
      rcases hdn with ⟨q, hq⟩
      have h2d : 2 * (d / 2) = d := by omega
      have hq' : n = 2 * ((d / 2) * q) := by rw [hq, ← Nat.mul_assoc, h2d]
      omega
    exact ⟨d, hd1, hd_odd, hprim⟩
  intro B
  induction B with
  | zero =>
    intro ⟨d, hd1, hd0, _⟩; omega
  | succ b ih =>
    intro ⟨d, hd1, hdb, hzd⟩
    by_cases hex : ∃ d' : Nat, 1 ≤ d' ∧ d' ≤ b ∧ ζ ^ d' = 1
    · exact ih hex
    · have hdeq : d = b + 1 := Classical.byContradiction fun hne =>
        hex ⟨d, hd1, by omega, hzd⟩
      subst hdeq
      refine ⟨b + 1, by omega, hzd, ?_⟩
      intro j hj1 hjb hzj
      exact hex ⟨j, hj1, by omega, hzj⟩

/-! #### Valuation Comparison at Odd Primitive Roots and Polynomial Divisibility Theorem -/

theorem poly_dvd_iff_leastPeriodS_dvd {k M : Nat} (hk : 2 ≤ k) (hM : 1 ≤ M) :
    Q_poly k ∣ₚ ((1 - Poly.X ^ M) * P_poly k) ↔ leastPeriodS k ∣ M := by
  constructor
  · intro hdvd
    apply leastPeriodS_dvd_of_all_dvd
    intro d hd3 hodd hphase
    let m : Nat := (d - 1) / 2
    have hm : 1 ≤ m := by omega
    have hd_eq : d = 2 * m + 1 := by omega
    rcases exists_primRoot_field d (by omega) with ⟨F, hprim⟩
    let ζ : QuotField F := QuotField.bar F Poly.X
    have hprim' : IsPrimRoot ζ (2 * m + 1) := by rw [← hd_eq]; exact hprim
    have hζ_ne : ζ ≠ 0 := hprim'.ne_zero
    let q := (2 * k - 3) / d
    let a := q / 2
    let rem := (2 * k - 3) % d
    have hq_eq : q = 2 * a + 1 := by omega
    have hdiv_mod : d * q + rem = 2 * k - 3 := Nat.div_add_mod (2 * k - 3) d
    have hrem_lt : rem < d := Nat.mod_lt (2 * k - 3) (by omega)
    have hrem_even : rem % 2 = 0 := by
      have : (d * q) % 2 = 1 := by
        rw [hd_eq, hq_eq]
        have : (2 * m + 1) * (2 * a + 1) = 2 * (2 * m * a + m + a) + 1 := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_one]
          have : 2 * m * (2 * a) = 2 * (2 * m * a) := by
            rw [Nat.mul_assoc 2 m, Nat.mul_comm m (2 * a), Nat.mul_assoc 2 a m,
                Nat.mul_comm a m, ← Nat.mul_assoc 2 m a]
          omega
        omega
      omega
    let s := rem / 2
    have hs_le : s ≤ m := by omega
    have hk_eq : k = a * (2 * m + 1) + m + 2 + s := by
      have hmul : (2 * m + 1) * (2 * a + 1) = 2 * (a * (2 * m + 1)) + (2 * m + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 * m + 1) (2 * a), Nat.mul_assoc]
      have h1 : d * q = 2 * (a * (2 * m + 1)) + (2 * m + 1) := by
        rw [hd_eq, hq_eq, hmul]
      omega
    have hloc := (local_val_at_prim_odd (K := QuotField F) hm hprim' a).2 s hs_le
    rcases hloc with ⟨qk, pk, hqk_ne, hQk, hPk, hrat⟩
    rw [← hk_eq] at hQk hPk
    have hpk_ne : pk ≠ 0 := by
      have h1_sub_ne : ∀ j : Nat, 1 ≤ j → j < 2 * m + 1 → (1 : QuotField F) - ζ ^ j ≠ 0 := by
        intro j h1 h2 h0; exact hprim'.2.2 j h1 h2 (KField.sub_eq_zero.mp h0).symm
      have hnum1_ne : KField.finProd s (fun i => (1 : QuotField F) - ζ ^ (m + 1 + i)) ≠ 0 :=
        KField.finProd_ne_zero fun i hi => h1_sub_ne (m + 1 + i) (by omega) (by omega)
      have hden1_ne : KField.finProd s (fun i => (1 : QuotField F) - ζ ^ (2 * i + 2)) ≠ 0 :=
        KField.finProd_ne_zero fun i hi => h1_sub_ne (2 * i + 2) (by omega) (by omega)
      have hfrac1_ne : KField.finProd s (fun i => (1 : QuotField F) - ζ ^ (m + 1 + i)) /
                       KField.finProd s (fun i => (1 : QuotField F) - ζ ^ (2 * i + 2)) ≠ 0 := by
        rw [KField.div_def]
        exact KField.mul_ne_zero hnum1_ne (KField.inv_ne_zero hden1_ne)
      have hu_ne : Q.embed (K := QuotField F) (u_seq a) ≠ 0 :=
        Q.embed_ne_zero (Q.isPos_ne_zero (u_seq_pos a))
      have hN0_ne : omega1 ζ m * (-(KField.inv ζ ^ m)) ^ m ≠ 0 := by
        apply KField.mul_ne_zero (omega1_ne_zero hprim')
        have hbase_ne : -(KField.inv ζ ^ m) ≠ 0 := by
          intro h
          have h1 : KField.inv ζ ^ m = 0 := by
            have := congrArg (- ·) h; rw [KField.neg_neg, KField.neg_zero] at this; exact this
          have hpow_ne : ∀ n : Nat, KField.inv ζ ^ n ≠ 0 := by
            intro n; induction n with
            | zero => rw [KField.pow_zero]; exact KField.one_ne_zero
            | succ n ih => rw [KField.pow_succ]; exact KField.mul_ne_zero ih (KField.inv_ne_zero hζ_ne)
          exact hpow_ne m h1
        have hpow_ne : ∀ n : Nat, (-(KField.inv ζ ^ m)) ^ n ≠ 0 := by
          intro n; induction n with
          | zero => rw [KField.pow_zero]; exact KField.one_ne_zero
          | succ n ih => rw [KField.pow_succ]; exact KField.mul_ne_zero ih hbase_ne
        exact hpow_ne m
      have hden2_ne : -(KField.ofNat ((2 * a + 1) * (2 * m + 1)) * KField.inv ζ) ≠ 0 := by
        intro h
        have h1 : (KField.ofNat ((2 * a + 1) * (2 * m + 1)) : QuotField F) * KField.inv ζ = 0 := by
          have := congrArg (- ·) h; rw [KField.neg_neg, KField.neg_zero] at this; exact this
        exact KField.mul_ne_zero (CharZeroField.ofNat_ne_zero _ (Nat.mul_ne_zero (by omega) (by omega)))
          (KField.inv_ne_zero hζ_ne) h1
      have hfrac2_ne : (Q.embed (K := QuotField F) (u_seq a) * (omega1 ζ m * (-(KField.inv ζ ^ m)) ^ m)) /
                       (-(KField.ofNat ((2 * a + 1) * (2 * m + 1)) * KField.inv ζ)) ≠ 0 := by
        rw [KField.div_def]
        exact KField.mul_ne_zero (KField.mul_ne_zero hu_ne hN0_ne) (KField.inv_ne_zero hden2_ne)
      have hrhs_ne : pk / qk ≠ 0 := by
        rw [hrat]; exact KField.mul_ne_zero hfrac1_ne hfrac2_ne
      intro hpk0
      rw [hpk0, KField.zero_div] at hrhs_ne
      exact hrhs_ne rfl
    have hmap_dvd : mapPoly (K := QuotField F) (Q_poly k) ∣ₚ
        ((1 - Poly.X ^ M) * mapPoly (K := QuotField F) (P_poly k)) := by
      rcases hdvd with ⟨r, hr⟩
      refine ⟨mapPoly (K := QuotField F) r, ?_⟩
      have h1 := congrArg (mapPoly (K := QuotField F)) hr
      rw [mapPoly.mul, mapPoly.sub, mapPoly.one, mapPoly.pow, mapPoly.X, mapPoly.mul] at h1
      exact h1
    have hpow_dvd_prod : ((Poly.X - Poly.C ζ) ^ (a + 1)) ∣ₚ
        ((1 - Poly.X ^ M) * mapPoly (K := QuotField F) (P_poly k)) :=
      Poly.dvd_trans hQk.pow_dvd hmap_dvd
    apply Classical.byContradiction
    intro hndvd
    have hζM_ne : ζ ^ M ≠ 1 := fun h1 => hndvd ((hprim.pow_eq_one_iff M).mp h1)
    have h1M_ne : (1 : QuotField F) - ζ ^ M ≠ 0 := fun h0 => hζM_ne (KField.sub_eq_zero.mp h0).symm
    have hEv_prod : ExactVal ((1 - Poly.X ^ M) * mapPoly (K := QuotField F) (P_poly k)) ζ a
        ((1 - ζ ^ M) * pk) := by
      have h1 := ExactVal.mul (ExactVal.one_sub_X_pow_zero M ζ) hPk
      rw [Nat.zero_add] at h1; exact h1
    exact hEv_prod.not_pow_succ_dvd (KField.mul_ne_zero h1M_ne hpk_ne) hpow_dvd_prod
  · intro hLM
    apply Poly.dvd_of_all_irred_pow_dvd (Q_poly_ne_zero hk)
    intro f hf e hfe
    cases e with
    | zero => exact ⟨(1 - Poly.X ^ M) * P_poly k, (Poly.one_mul _).symm⟩
    | succ e' =>
      let F : IrredPoly := ⟨f, hf⟩
      let ζ : QuotField F := QuotField.bar F Poly.X
      have hfe_lin : ((Poly.X - Poly.C ζ) ^ (e' + 1)) ∣ₚ mapPoly (K := QuotField F) (Q_poly k) :=
        (mapPoly.pow_dvd_iff_linear_pow_dvd F (Q_poly k) (e' + 1)).mp hfe
      have hroot : Poly.eval (mapPoly (K := QuotField F) (Q_poly k)) ζ = 0 := by
        rcases hfe_lin with ⟨g, hg⟩
        rw [hg, Poly.eval_mul, Poly.eval_pow, Poly.eval_sub, Poly.eval_X, Poly.eval_C,
            KField.sub_self, KField.pow_succ, KField.mul_zero, KField.zero_mul]
      rcases Q_poly_root_is_odd_root_of_unity hk hroot with ⟨n, hn1, hnodd, hzn⟩
      rcases exists_primRoot_of_pow_eq_one_odd hn1 hnodd hzn with ⟨d, hd1, hdodd, hprim⟩
      rw [mapPoly.pow_dvd_iff_linear_pow_dvd F ((1 - Poly.X ^ M) * P_poly k) (e' + 1)]
      rw [mapPoly.mul, mapPoly.sub, mapPoly.one, mapPoly.pow, mapPoly.X]
      by_cases hd_one : d = 1
      · subst hd_one
        have hζ1 : QuotField.bar F Poly.X = 1 := by
          have := hprim.2.1; rw [KField.pow_one] at this; exact this
        dsimp only [ζ] at hfe_lin
        rw [hζ1] at hfe_lin ⊢
        rcases local_val_at_one (K := QuotField F) hk with ⟨q1, hq1_ne, hQ1, hP1⟩
        have he_le : e' + 1 ≤ k - 1 := hQ1.le_of_pow_dvd hq1_ne hfe_lin
        have hlin_1M : (Poly.X - Poly.C (1 : QuotField F)) ∣ₚ (1 - Poly.X ^ M) := by
          rw [← Poly.root_iff_dvd, Poly.eval_sub, Poly.eval_one, Poly.eval_pow, Poly.eval_X,
              KField.one_pow, KField.sub_self]
        have hprod_dvd : ((Poly.X - Poly.C (1 : QuotField F)) ^ (k - 1)) ∣ₚ
            ((1 - Poly.X ^ M) * mapPoly (K := QuotField F) (P_poly k)) := by
          rcases hlin_1M with ⟨g1, hg1⟩
          rcases hP1.pow_dvd with ⟨g2, hg2⟩
          refine ⟨g1 * g2, ?_⟩
          have hk1 : k - 1 = 1 + (k - 2) := by omega
          rw [hg1, hg2, hk1, Poly.pow_add, Poly.pow_one]
          calc (Poly.X - Poly.C 1) * g1 * ((Poly.X - Poly.C 1) ^ (k - 2) * g2)
              = (Poly.X - Poly.C 1) * (g1 * ((Poly.X - Poly.C 1) ^ (k - 2) * g2)) := Poly.mul_assoc _ _ _
            _ = (Poly.X - Poly.C 1) * (((Poly.X - Poly.C 1) ^ (k - 2) * g2) * g1) := by rw [Poly.mul_comm g1]
            _ = (Poly.X - Poly.C 1) * ((Poly.X - Poly.C 1) ^ (k - 2) * (g2 * g1)) := by rw [Poly.mul_assoc]
            _ = ((Poly.X - Poly.C 1) * (Poly.X - Poly.C 1) ^ (k - 2)) * (g1 * g2) := by
                  rw [← Poly.mul_assoc, Poly.mul_comm g2 g1]
        exact Poly.dvd_trans (poly_pow_dvd_pow _ he_le) hprod_dvd
      · let m : Nat := (d - 1) / 2
        have hm : 1 ≤ m := by omega
        have hd_eq : d = 2 * m + 1 := by omega
        have hprim' : IsPrimRoot ζ (2 * m + 1) := by rw [← hd_eq]; exact hprim
        let q := (2 * k - 3) / d
        let a := q / 2
        let rem := (2 * k - 3) % d
        have hdiv_mod : d * q + rem = 2 * k - 3 := Nat.div_add_mod (2 * k - 3) d
        have hrem_lt : rem < d := Nat.mod_lt (2 * k - 3) (by omega)
        by_cases hq_even : q % 2 = 0
        · have hq_eq : q = 2 * a := by omega
          have hrem_odd : rem % 2 = 1 := by
            have : (d * q) % 2 = 0 := by
              rw [hq_eq]
              have : d * (2 * a) = 2 * (d * a) := by
                rw [Nat.mul_comm d (2 * a), Nat.mul_assoc, Nat.mul_comm a d]
              omega
            omega
          let r := (rem - 1) / 2
          have hr_le : r ≤ m - 1 := by omega
          have hk_eq : k = a * (2 * m + 1) + 2 + r := by
            have hmul : d * q = 2 * (a * (2 * m + 1)) := by
              rw [hd_eq, hq_eq, Nat.mul_comm (2 * m + 1) (2 * a), Nat.mul_assoc]
            omega
          rcases (local_val_at_prim_odd (K := QuotField F) hm hprim' a).1 r hr_le with ⟨qk, pk, hqk_ne, hQk, hPk⟩
          rw [← hk_eq] at hQk hPk
          have he_le : e' + 1 ≤ a := hQk.le_of_pow_dvd hqk_ne hfe_lin
          exact Poly.dvd_trans (poly_pow_dvd_pow _ he_le) (Poly.dvd_mul_of_dvd_right hPk.pow_dvd)
        · have hq_odd : q % 2 = 1 := by omega
          have hq_eq : q = 2 * a + 1 := by omega
          have hd_dvd_M : d ∣ M :=
            Nat.dvd_trans (dvd_leastPeriodS_of_odd_phase (by omega) hdodd hq_odd) hLM
          have hrem_even : rem % 2 = 0 := by
            have : (d * q) % 2 = 1 := by
              rw [hd_eq, hq_eq]
              have : (2 * m + 1) * (2 * a + 1) = 2 * (2 * m * a + m + a) + 1 := by
                rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_one]
                have : 2 * m * (2 * a) = 2 * (2 * m * a) := by
                  rw [Nat.mul_assoc 2 m, Nat.mul_comm m (2 * a), Nat.mul_assoc 2 a m,
                      Nat.mul_comm a m, ← Nat.mul_assoc 2 m a]
                omega
              omega
            omega
          let s := rem / 2
          have hs_le : s ≤ m := by omega
          have hk_eq : k = a * (2 * m + 1) + m + 2 + s := by
            have hmul : (2 * m + 1) * (2 * a + 1) = 2 * (a * (2 * m + 1)) + (2 * m + 1) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 * m + 1) (2 * a), Nat.mul_assoc]
            have h1 : d * q = 2 * (a * (2 * m + 1)) + (2 * m + 1) := by
              rw [hd_eq, hq_eq, hmul]
            omega
          rcases (local_val_at_prim_odd (K := QuotField F) hm hprim' a).2 s hs_le with ⟨qk, pk, hqk_ne, hQk, hPk, _⟩
          rw [← hk_eq] at hQk hPk
          have he_le : e' + 1 ≤ a + 1 := hQk.le_of_pow_dvd hqk_ne hfe_lin
          have hζM : ζ ^ M = 1 := (hprim.pow_eq_one_iff M).mpr hd_dvd_M
          have hlin_1M : (Poly.X - Poly.C ζ) ∣ₚ (1 - Poly.X ^ M) := by
            rw [← Poly.root_iff_dvd, Poly.eval_sub, Poly.eval_one, Poly.eval_pow, Poly.eval_X,
                hζM, KField.sub_self]
          have hprod_dvd : ((Poly.X - Poly.C ζ) ^ (a + 1)) ∣ₚ
              ((1 - Poly.X ^ M) * mapPoly (K := QuotField F) (P_poly k)) := by
            rcases hlin_1M with ⟨g1, hg1⟩
            rcases hPk.pow_dvd with ⟨g2, hg2⟩
            refine ⟨g1 * g2, ?_⟩
            rw [hg1, hg2, Poly.pow_succ]
            calc (Poly.X - Poly.C ζ) * g1 * ((Poly.X - Poly.C ζ) ^ a * g2)
                = (Poly.X - Poly.C ζ) * (g1 * ((Poly.X - Poly.C ζ) ^ a * g2)) := Poly.mul_assoc _ _ _
              _ = (Poly.X - Poly.C ζ) * (((Poly.X - Poly.C ζ) ^ a * g2) * g1) := by rw [Poly.mul_comm g1]
              _ = (Poly.X - Poly.C ζ) * ((Poly.X - Poly.C ζ) ^ a * (g2 * g1)) := by rw [Poly.mul_assoc]
              _ = ((Poly.X - Poly.C ζ) ^ a * (Poly.X - Poly.C ζ)) * (g1 * g2) := by
                    rw [← Poly.mul_assoc, Poly.mul_comm (Poly.X - Poly.C ζ) ((Poly.X - Poly.C ζ) ^ a),
                        Poly.mul_comm g2 g1]
          exact Poly.dvd_trans (poly_pow_dvd_pow _ he_le) hprod_dvd

/-! #### Formal Power Series Bridge and Andrews-El Bachraoui Recurrence -/

def intToQ : Int → Q
  | Int.ofNat n => KField.ofNat n
  | Int.negSucc n => -(KField.ofNat (n + 1))

theorem intToQ_zero : intToQ 0 = 0 := rfl
theorem intToQ_one : intToQ 1 = 1 := by
  show (0 : Q) + 1 = 1
  exact KField.zero_add 1

theorem intToQ_neg (z : Int) : intToQ (-z) = -intToQ z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => show intToQ 0 = -(0 : Q); rw [intToQ_zero, KField.neg_zero]
    | succ n => rfl
  | negSucc n =>
    show KField.ofNat (n + 1) = -(-(KField.ofNat (n + 1) : Q))
    rw [KField.neg_neg]

theorem intToQ_eq_mk (z : Int) : intToQ z = (Quotient.mk QSetoid ⟨z, 1, by omega⟩ : Q) := by
  have hnat : ∀ n : Nat, (KField.ofNat n : Q) = (Quotient.mk QSetoid ⟨Int.ofNat n, 1, by omega⟩ : Q) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      change (KField.ofNat n : Q) + 1 = (Quotient.mk QSetoid ⟨Int.ofNat (n + 1), 1, by omega⟩ : Q)
      rw [ih]
      apply Quotient.sound
      show (Int.ofNat n * 1 + 1 * 1) * 1 = Int.ofNat (n + 1) * (1 * 1)
      have : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [this]; omega
  cases z with
  | ofNat n => exact hnat n
  | negSucc n =>
    show -(KField.ofNat (n + 1) : Q) = (Quotient.mk QSetoid ⟨Int.negSucc n, 1, by omega⟩ : Q)
    rw [hnat (n + 1)]
    apply Quotient.sound
    show (-(Int.ofNat (n + 1))) * 1 = Int.negSucc n * 1
    have : -(Int.ofNat (n + 1)) = Int.negSucc n := rfl
    rw [this]

theorem intToQ_add (a b : Int) : intToQ (a + b) = intToQ a + intToQ b := by
  rw [intToQ_eq_mk (a + b), intToQ_eq_mk a, intToQ_eq_mk b]
  apply Quotient.sound
  show (a + b) * (1 * 1) = (a * 1 + b * 1) * 1
  omega

theorem intToQ_sub (a b : Int) : intToQ (a - b) = intToQ a - intToQ b := by
  have : a - b = a + (-b) := by omega
  rw [this, intToQ_add, intToQ_neg, KField.sub_eq_add_neg]

theorem intToQ_injective {a b : Int} (h : intToQ a = intToQ b) : a = b := by
  rw [intToQ_eq_mk a, intToQ_eq_mk b] at h
  have heq : a * 1 = b * 1 := Quotient.exact h
  omega

/-! #### Formal Power Series Cauchy Product -/

def fpsMul (p : Poly Q) (s : Nat → Q) (n : Nat) : Q :=
  KField.finSum (n + 1) (fun i => p.coeff i * s (n - i))

theorem fpsMul_congr_series (p : Poly Q) {s1 s2 : Nat → Q} (h : ∀ n, s1 n = s2 n) (n : Nat) :
    fpsMul p s1 n = fpsMul p s2 n := by
  unfold fpsMul
  apply KField.finSum_congr
  intro i _; rw [h]

theorem fpsMul_add_left (p q : Poly Q) (s : Nat → Q) (n : Nat) :
    fpsMul (p + q) s n = fpsMul p s n + fpsMul q s n := by
  unfold fpsMul
  rw [← KField.finSum_add]
  apply KField.finSum_congr
  intro i _
  rw [Poly.coeff_add, KField.right_distrib]

theorem fpsMul_sub_left (p q : Poly Q) (s : Nat → Q) (n : Nat) :
    fpsMul (p - q) s n = fpsMul p s n - fpsMul q s n := by
  unfold fpsMul
  rw [KField.sub_eq_add_neg, KField.finSum_neg, ← KField.finSum_add]
  apply KField.finSum_congr
  intro i _
  rw [Poly.coeff_sub, KField.sub_mul, KField.sub_eq_add_neg]

theorem fpsMul_one (s : Nat → Q) (n : Nat) : fpsMul 1 s n = s n := by
  unfold fpsMul
  rw [KField.finSum_eq_single (k := 0) (by omega)]
  · rw [Poly.coeff_one, if_pos rfl, KField.one_mul, Nat.sub_zero]
  · intro i _ hi
    rw [Poly.coeff_one, if_neg hi, KField.zero_mul]

theorem fpsMul_X_pow (d : Nat) (s : Nat → Q) (n : Nat) :
    fpsMul (Poly.X ^ d) s n = if n < d then 0 else s (n - d) := by
  unfold fpsMul
  by_cases hlt : n < d
  · rw [if_pos hlt]
    calc KField.finSum (n + 1) (fun i => (Poly.X ^ d).coeff i * s (n - i))
        = KField.finSum (n + 1) (fun _ => (0 : Q)) := by
            apply KField.finSum_congr; intro i hi
            rw [Poly.X_pow_eq_monomial, Poly.coeff_monomial, if_neg (by omega), KField.zero_mul]
      _ = 0 := KField.finSum_zero_fn (n + 1)
  · rw [if_neg hlt]
    rw [KField.finSum_eq_single (k := d) (by omega)]
    · rw [Poly.X_pow_eq_monomial, Poly.coeff_monomial, if_pos rfl, KField.one_mul]
    · intro i _ hi
      rw [Poly.X_pow_eq_monomial, Poly.coeff_monomial, if_neg hi, KField.zero_mul]

theorem fpsMul_poly (p r : Poly Q) (n : Nat) :
    fpsMul p (fun i => r.coeff i) n = (p * r).coeff n := by
  unfold fpsMul
  rw [Poly.coeff_mul]

theorem fpsMul_assoc (p q : Poly Q) (s : Nat → Q) (n : Nat) :
    fpsMul (p * q) s n = fpsMul p (fpsMul q s) n := by
  unfold fpsMul
  have hL : KField.finSum (n + 1) (fun k => (p * q).coeff k * s (n - k)) =
            KField.finSum (n + 1) (fun k => KField.finSum (n + 1)
              (fun i => if i ≤ k then p.coeff i * q.coeff (k - i) * s (n - k) else 0)) := by
    apply KField.finSum_congr; intro k hk
    rw [Poly.coeff_mul, KField.finSum_mul_right]
    have hsplit : n + 1 = (k + 1) + (n - k) := by omega
    conv => rhs; rw [hsplit, KField.finSum_add_split]
    have hpart1 : KField.finSum (k + 1) (fun i => if i ≤ k then p.coeff i * q.coeff (k - i) * s (n - k) else 0) =
                  KField.finSum (k + 1) (fun i => p.coeff i * q.coeff (k - i) * s (n - k)) := by
      apply KField.finSum_congr; intro i hi; rw [if_pos (by omega)]
    have hpart2 : KField.finSum (n - k) (fun j => if k + 1 + j ≤ k then p.coeff (k + 1 + j) * q.coeff (k - (k + 1 + j)) * s (n - k) else 0) = 0 := by
      calc KField.finSum (n - k) (fun j => if k + 1 + j ≤ k then p.coeff (k + 1 + j) * q.coeff (k - (k + 1 + j)) * s (n - k) else 0)
          = KField.finSum (n - k) (fun _ => (0 : Q)) := by
              apply KField.finSum_congr; intro j _; rw [if_neg (by omega)]
        _ = 0 := KField.finSum_zero_fn (n - k)
    rw [hpart1, hpart2, KField.add_zero]
  rw [hL, KField.finSum_swap]
  apply KField.finSum_congr; intro i hi
  rw [KField.finSum_mul_left]
  have hsplit : n + 1 = i + (n - i + 1) := by omega
  rw [hsplit, KField.finSum_add_split]
  have hpart1 : KField.finSum i (fun k => if i ≤ k then p.coeff i * q.coeff (k - i) * s (n - k) else 0) = 0 := by
    calc KField.finSum i (fun k => if i ≤ k then p.coeff i * q.coeff (k - i) * s (n - k) else 0)
        = KField.finSum i (fun _ => (0 : Q)) := by
            apply KField.finSum_congr; intro k hk; rw [if_neg (by omega)]
      _ = 0 := KField.finSum_zero_fn i
  rw [hpart1, KField.zero_add]
  apply KField.finSum_congr; intro j hj
  rw [if_pos (by omega), KField.mul_assoc]
  have h1 : i + j - i = j := by omega
  have h2 : n - (i + j) = n - i - j := by omega
  rw [h1, h2]

theorem fpsMul_unique {p : Poly Q} (hp0 : p.coeff 0 ≠ 0) {s1 s2 : Nat → Q}
    (h : ∀ n, fpsMul p s1 n = fpsMul p s2 n) : ∀ n, s1 n = s2 n := by
  intro n
  suffices ∀ m, ∀ k, k ≤ m → s1 k = s2 k from this n n (Nat.le_refl n)
  intro m
  induction m with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have h0 := h 0
    unfold fpsMul at h0
    rw [KField.finSum_succ, KField.finSum_zero, KField.zero_add,
        KField.finSum_succ, KField.finSum_zero, KField.zero_add, Nat.sub_zero] at h0
    have hsub : p.coeff 0 * (s1 0 - s2 0) = 0 := by
      rw [KField.mul_sub, h0, KField.sub_self]
    rcases KField.mul_eq_zero hsub with h1 | h2
    · exact False.elim (hp0 h1)
    · exact KField.sub_eq_zero.mp h2
  | succ m ih =>
    intro k hk
    by_cases hkm : k ≤ m
    · exact ih k hkm
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      have hm1 := h (m + 1)
      unfold fpsMul at hm1
      have hs1 := KField.finSum_succ_shift (m + 1) (fun i => p.coeff i * s1 (m + 1 - i))
      have hs2 := KField.finSum_succ_shift (m + 1) (fun i => p.coeff i * s2 (m + 1 - i))
      rw [hs1, hs2, Nat.sub_zero] at hm1
      have htail : KField.finSum (m + 1) (fun i => p.coeff (i + 1) * s1 (m + 1 - (i + 1))) =
                   KField.finSum (m + 1) (fun i => p.coeff (i + 1) * s2 (m + 1 - (i + 1))) := by
        apply KField.finSum_congr; intro i hi
        rw [ih (m + 1 - (i + 1)) (by omega)]
      rw [htail] at hm1
      have hhead : p.coeff 0 * s1 (m + 1) = p.coeff 0 * s2 (m + 1) := by
        have h1 := congrArg (fun x => x - KField.finSum (m + 1) (fun i => p.coeff (i + 1) * s2 (m + 1 - (i + 1)))) hm1
        rw [KField.sub_eq_add_neg, KField.add_assoc, KField.add_right_neg, KField.add_zero,
            KField.sub_eq_add_neg, KField.add_assoc, KField.add_right_neg, KField.add_zero] at h1
        exact h1
      have hsub : p.coeff 0 * (s1 (m + 1) - s2 (m + 1)) = 0 := by
        rw [KField.mul_sub, hhead, KField.sub_self]
      rcases KField.mul_eq_zero hsub with h1 | h2
      · exact False.elim (hp0 h1)
      · exact KField.sub_eq_zero.mp h2

/-! #### Andrews-El Bachraoui Power Series Sequences c_k(n) and G_k(n) -/

def c : Nat → Nat → Int
  | 0, _ => 0
  | 1, _ => 0
  | 2, _ => 1
  | k + 3, n =>
      let prev := if _ : n < 2 * (k + 2) - 1 then 0 else c (k + 3) (n - (2 * (k + 2) - 1))
      let sub := if n < (k + 2) - 1 then 0 else c (k + 2) (n - ((k + 2) - 1))
      let bump : Int := if n = (k + 2) - 1 then 1 else 0
      prev + c (k + 2) n - sub + bump
termination_by k n => (k, n)
decreasing_by all_goals (simp_wf; omega)

def G (k n : Nat) : Int :=
  if n % 2 = 1 then c k (n / 2) else 0

theorem c_two (n : Nat) : c 2 n = 1 := by unfold c; rfl

theorem c_step {k : Nat} (hk : 2 ≤ k) (n : Nat) :
    c (k + 1) n =
      (if n < 2 * k - 1 then 0 else c (k + 1) (n - (2 * k - 1))) +
      c k n - (if n < k - 1 then 0 else c k (n - (k - 1))) +
      (if n = k - 1 then 1 else 0) := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero => omega
    | succ k'' =>
      conv => lhs; unfold c
      dsimp only
      by_cases h : n < 2 * (k'' + 2) - 1
      · rw [dif_pos h, if_pos h]
      · rw [dif_neg h, if_neg h]

theorem Q_poly_fpsMul_c {k : Nat} (hk : 2 ≤ k) (n : Nat) :
    fpsMul (Q_poly k) (fun i => intToQ (c k i)) n = (P_poly k).coeff n := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      rw [fpsMul_congr_series (Q_poly 2) (fun i => by rw [c_two i, intToQ_one])]
      show fpsMul (1 - Poly.X) (fun _ => (1 : Q)) n = (1 : Poly Q).coeff n
      rw [fpsMul_sub_left, fpsMul_one]
      have hX1 : (Poly.X : Poly Q) = Poly.X ^ 1 := (Poly.pow_one _).symm
      rw [hX1, fpsMul_X_pow, Poly.coeff_one]
      by_cases hn0 : n = 0
      · subst hn0; rw [if_pos (by omega), if_pos rfl, KField.sub_zero]
      · rw [if_neg (by omega), if_neg hn0, KField.sub_self]
    · have hk2 : 2 ≤ k := by omega
      have hrec_Q : ∀ m : Nat,
          fpsMul (1 - Poly.X ^ (2 * k - 1)) (fun i => intToQ (c (k + 1) i)) m =
          fpsMul (1 - Poly.X ^ (k - 1)) (fun i => intToQ (c k i)) m + (Poly.X ^ (k - 1) : Poly Q).coeff m := by
        intro m
        rw [fpsMul_sub_left, fpsMul_one, fpsMul_X_pow, fpsMul_sub_left, fpsMul_one, fpsMul_X_pow,
            Poly.X_pow_eq_monomial, Poly.coeff_monomial]
        have hstep := c_step hk2 m
        have hstepQ := congrArg intToQ hstep
        rw [intToQ_add, intToQ_sub, intToQ_add] at hstepQ
        have hprevQ : intToQ (if m < 2 * k - 1 then 0 else c (k + 1) (m - (2 * k - 1))) =
                      if m < 2 * k - 1 then 0 else intToQ (c (k + 1) (m - (2 * k - 1))) := by
          split <;> rfl
        have hsubQ : intToQ (if m < k - 1 then 0 else c k (m - (k - 1))) =
                     if m < k - 1 then 0 else intToQ (c k (m - (k - 1))) := by
          split <;> rfl
        have hbumpQ : intToQ (if m = k - 1 then 1 else 0) = if m = k - 1 then 1 else 0 := by
          split
          · exact intToQ_one
          · rfl
        rw [hprevQ, hsubQ, hbumpQ] at hstepQ
        rw [hstepQ]
        have hsimp : ∀ A B C D : Q, (A + B - C + D) - A = (B - C) + D := by
          intro A B C D
          calc (A + B - C + D) - A
              = ((A + (B + -C)) + D) + -A := by
                  rw [KField.sub_eq_add_neg, KField.sub_eq_add_neg, KField.add_assoc A B]
            _ = (A + ((B + -C) + D)) + -A := by rw [KField.add_assoc A]
            _ = ((B + -C) + D) + (A + -A) := by rw [KField.add_comm A, KField.add_assoc]
            _ = (B - C) + D := by rw [KField.add_right_neg, KField.add_zero, ← KField.sub_eq_add_neg]
        exact hsimp _ _ _ _
      rw [Q_poly_step hk2, Poly.mul_comm, fpsMul_assoc]
      rw [fpsMul_congr_series (Q_poly k) hrec_Q]
      have hsplit : fpsMul (Q_poly k)
          (fun m => fpsMul (1 - Poly.X ^ (k - 1)) (fun i => intToQ (c k i)) m + (Poly.X ^ (k - 1) : Poly Q).coeff m) n =
          fpsMul (Q_poly k) (fpsMul (1 - Poly.X ^ (k - 1)) (fun i => intToQ (c k i))) n +
          fpsMul (Q_poly k) (fun m => (Poly.X ^ (k - 1) : Poly Q).coeff m) n := by
        unfold fpsMul
        rw [← KField.finSum_add]
        apply KField.finSum_congr; intro i _
        rw [KField.left_distrib]
      rw [hsplit, ← fpsMul_assoc, Poly.mul_comm (Q_poly k) (1 - Poly.X ^ (k - 1)), fpsMul_assoc,
          fpsMul_congr_series (1 - Poly.X ^ (k - 1)) (fun m => ih hk2 m),
          fpsMul_poly, fpsMul_poly, Poly.mul_comm (Q_poly k) (Poly.X ^ (k - 1)),
          ← Poly.coeff_add, ← P_poly_step hk2]

theorem c_zero_eq_one {k : Nat} (hk : 2 ≤ k) : c k 0 = 1 := by
  have h0 := Q_poly_fpsMul_c hk 0
  unfold fpsMul at h0
  rw [KField.finSum_succ, KField.finSum_zero, KField.zero_add, Nat.sub_zero,
      Q_poly_const_coeff hk, KField.one_mul, P_poly_const_coeff hk] at h0
  rw [← intToQ_one] at h0
  exact intToQ_injective h0

/-! #### Periodicity ↔ Polynomial Divisibility -/

theorem c_periodic_iff_poly_dvd {k M : Nat} (hk : 2 ≤ k) (hM : 1 ≤ M) :
    (∀ n : Nat, c k (n + M) = c k n) ↔ Q_poly k ∣ₚ ((1 - Poly.X ^ M) * P_poly k) := by
  constructor
  · intro hper
    let R : Poly Q := ⟨fun i => if i < M then intToQ (c k i) else 0, M, fun i hi => if_neg (by omega)⟩
    have h1M : ∀ n : Nat, fpsMul (1 - Poly.X ^ M) (fun i => intToQ (c k i)) n = R.coeff n := by
      intro n
      rw [fpsMul_sub_left, fpsMul_one, fpsMul_X_pow]
      show intToQ (c k n) - (if n < M then 0 else intToQ (c k (n - M))) =
           if n < M then intToQ (c k n) else 0
      by_cases hlt : n < M
      · rw [if_pos hlt, if_pos hlt, KField.sub_zero]
      · rw [if_neg hlt, if_neg hlt]
        have hnm : n - M + M = n := by omega
        have heq : c k n = c k (n - M) := by
          have := hper (n - M); rw [hnm] at this; exact this
        rw [heq, KField.sub_self]
    refine ⟨R, ?_⟩
    apply Poly.ext; intro n
    calc ((1 - Poly.X ^ M) * P_poly k).coeff n
        = fpsMul (1 - Poly.X ^ M) (fun i => (P_poly k).coeff i) n := (fpsMul_poly _ _ n).symm
      _ = fpsMul (1 - Poly.X ^ M) (fpsMul (Q_poly k) (fun i => intToQ (c k i))) n :=
            fpsMul_congr_series _ (fun i => (Q_poly_fpsMul_c hk i).symm) n
      _ = fpsMul ((1 - Poly.X ^ M) * Q_poly k) (fun i => intToQ (c k i)) n := (fpsMul_assoc _ _ _ n).symm
      _ = fpsMul (Q_poly k * (1 - Poly.X ^ M)) (fun i => intToQ (c k i)) n := by rw [Poly.mul_comm]
      _ = fpsMul (Q_poly k) (fpsMul (1 - Poly.X ^ M) (fun i => intToQ (c k i))) n := fpsMul_assoc _ _ _ n
      _ = fpsMul (Q_poly k) (fun i => R.coeff i) n := fpsMul_congr_series _ h1M n
      _ = (Q_poly k * R).coeff n := fpsMul_poly _ _ n
  · intro ⟨R, hR⟩
    have hR_vanish : ∀ n : Nat, M ≤ n → R.coeff n = 0 := by
      by_cases hR0 : R = 0
      · subst hR0; intro n _; exact Poly.coeff_zero n
      · have hQ_ne : Q_poly k ≠ 0 := Q_poly_ne_zero hk
        have hP_ne : P_poly k ≠ 0 := by
          intro h0
          have := congrArg (fun p => p.coeff 0) h0
          rw [P_poly_const_coeff hk, Poly.coeff_zero] at this
          exact KField.one_ne_zero this
        have h1M_ne : (1 - Poly.X ^ M : Poly Q) ≠ 0 := by
          intro h0
          have := congrArg (fun p => p.coeff 0) h0
          rw [Poly.coeff_sub, Poly.coeff_one, if_pos rfl, Poly.X_pow_eq_monomial,
              Poly.coeff_monomial, if_neg (by omega), KField.sub_zero, Poly.coeff_zero] at this
          exact KField.one_ne_zero this
        have hdeg_1M : Poly.deg (1 - Poly.X ^ M : Poly Q) = M :=
          one_sub_X_pow_deg hM
        have hdeg_eq := congrArg Poly.deg hR
        rw [Poly.deg_mul h1M_ne hP_ne, Poly.deg_mul hQ_ne hR0, hdeg_1M] at hdeg_eq
        have hPQ_lt : Poly.deg (P_poly k) < Poly.deg (Q_poly k) := deg_P_lt_deg_Q hk
        have hR_lt : Poly.deg R < M := by omega
        intro n hn
        exact Poly.coeff_eq_zero_of_deg_lt (by omega)
    have hQ0_ne : (Q_poly k).coeff 0 ≠ 0 := by
      rw [Q_poly_const_coeff hk]; exact KField.one_ne_zero
    have hfps_eq : ∀ n : Nat,
        fpsMul (Q_poly k) (fpsMul (1 - Poly.X ^ M) (fun i => intToQ (c k i))) n =
        fpsMul (Q_poly k) (fun i => R.coeff i) n := by
      intro n
      calc fpsMul (Q_poly k) (fpsMul (1 - Poly.X ^ M) (fun i => intToQ (c k i))) n
          = fpsMul (Q_poly k * (1 - Poly.X ^ M)) (fun i => intToQ (c k i)) n := (fpsMul_assoc _ _ _ n).symm
        _ = fpsMul ((1 - Poly.X ^ M) * Q_poly k) (fun i => intToQ (c k i)) n := by rw [Poly.mul_comm]
        _ = fpsMul (1 - Poly.X ^ M) (fpsMul (Q_poly k) (fun i => intToQ (c k i))) n := fpsMul_assoc _ _ _ n
        _ = fpsMul (1 - Poly.X ^ M) (fun i => (P_poly k).coeff i) n :=
              fpsMul_congr_series _ (fun i => Q_poly_fpsMul_c hk i) n
        _ = ((1 - Poly.X ^ M) * P_poly k).coeff n := fpsMul_poly _ _ n
        _ = (Q_poly k * R).coeff n := by rw [hR]
        _ = fpsMul (Q_poly k) (fun i => R.coeff i) n := (fpsMul_poly _ _ n).symm
    have h1M_eq := fpsMul_unique hQ0_ne hfps_eq
    intro n
    have hstep := h1M_eq (n + M)
    rw [fpsMul_sub_left, fpsMul_one, fpsMul_X_pow, if_neg (by omega),
        Nat.add_sub_cancel, hR_vanish (n + M) (by omega)] at hstep
    exact intToQ_injective (KField.sub_eq_zero.mp hstep)

/-! #### Main Theorem: Exact Least Period of G_k(q) -/

theorem exact_least_period_G (k : Nat) (hk : 2 ≤ k) :
    (∀ n : Nat, G k (n + 2 * leastPeriodS k) = G k n) ∧
    (∀ P : Nat, 0 < P → (∀ n : Nat, G k (n + P) = G k n) → (2 * leastPeriodS k) ∣ P) := by
  have hLpos : 1 ≤ leastPeriodS k := leastPeriodS_pos k
  constructor
  · have hc_per : ∀ n : Nat, c k (n + leastPeriodS k) = c k n :=
      (c_periodic_iff_poly_dvd hk hLpos).mpr
        ((poly_dvd_iff_leastPeriodS_dvd hk hLpos).mpr (Nat.dvd_refl _))
    intro n
    unfold G
    have hmod : (n + 2 * leastPeriodS k) % 2 = n % 2 := by omega
    rw [hmod]
    split
    · have hdiv : (n + 2 * leastPeriodS k) / 2 = n / 2 + leastPeriodS k := by omega
      rw [hdiv]
      exact hc_per (n / 2)
    · rfl
  · intro P hP hGper
    have hP_even : P % 2 = 0 := Classical.byContradiction fun hodd => by
      have h1 := hGper 1
      unfold G at h1
      have h1P_mod : (1 + P) % 2 = 0 := by omega
      rw [if_neg (by omega), if_pos (by omega)] at h1
      have hc0 : c k 0 = 1 := c_zero_eq_one hk
      have h1div : 1 / 2 = 0 := rfl
      rw [h1div, hc0] at h1
      omega
    let M : Nat := P / 2
    have hM_pos : 1 ≤ M := by omega
    have hP_eq : P = 2 * M := by omega
    have hc_per : ∀ n : Nat, c k (n + M) = c k n := by
      intro n
      have h1 := hGper (2 * n + 1)
      unfold G at h1
      have hm1 : (2 * n + 1 + P) % 2 = 1 := by omega
      have hm2 : (2 * n + 1) % 2 = 1 := by omega
      have hd1 : (2 * n + 1 + P) / 2 = n + M := by omega
      have hd2 : (2 * n + 1) / 2 = n := by omega
      rw [if_pos hm1, if_pos hm2, hd1, hd2] at h1
      exact h1
    have hL_dvd_M : leastPeriodS k ∣ M :=
      (poly_dvd_iff_leastPeriodS_dvd hk hM_pos).mp
        ((c_periodic_iff_poly_dvd hk hM_pos).mp hc_per)
    rcases hL_dvd_M with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [hP_eq, ht, Nat.mul_assoc]

end ExactLeastPeriod

#print axioms ExactLeastPeriod.exact_least_period_G
