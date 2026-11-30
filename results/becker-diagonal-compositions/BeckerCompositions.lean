/-!
# Sharp Diagonal Composition Identities for Degrees `d = 3` and `d = 5` over `ℚ`

In *Becker's Conjecture on Compositions of Higher Degree Diagonal Forms*
(arXiv:2611.11750v1, November 9, 2026), Huang, Liu, Lu, and Tang construct
compositions of size `[r, s, 2^(d-1)]` over `ℚ` for odd `d > 2` (Theorem 3.2)—
giving `[r, s, 4]` for `d = 3` and `[r, s, 16]` for `d = 5`—and leave open
the problem of reducing the number of summands over `ℚ` (Section 5).

We formally verify two exact universal identities over `ℤ` (hence over every
characteristic-zero field `F`, in particular `ℚ`):
1. `ryley_cube_identity`: for every `N : Int`, with `p = N^2 + 3`, `q = N^2 - 3`,
   `r = 36 * N^2`,
     `(p^3 + q*r)^3 + (-p^3 + p*r)^3 + (-q*r)^3 = N * (6 * N * p^2)^3`.
   Dividing by `(6 * N * p^2)^3` yields a rational composition of size `[r, s, 3]`
   over `ℚ(X, Y)`, refuting Becker's conjecture over `ℚ` already at `[2, 2, 3]`.
2. `choudhry_fifth_power_identity`: for every `T : Int`,
     `(T + a)^5 + (T + b)^5 + (2*T + 2*c)^5 + (-T - d)^5 + (-T - e)^5 + (-2*T - 2*f)^5 = C1 * T`
   with `C1 ≠ 0`, yielding a polynomial composition of size `[r, s, 6]` over `ℚ[X, Y]`
   (improving Theorem 3.2 from `16` to `6` and refuting Becker's conjecture over `ℚ`
   for all `r * s ≥ 7`).

Pure Lean 4 core, zero external dependencies, standard axioms only.
-/

namespace BeckerCompositions

/-! ## 1. Degree `d = 3`: Size `[r, s, 3]` over `ℚ(X, Y)` via Ryley's Identity -/

/-- Pure `Int` algebraic expansion for `(A + B)^3 + (-A + C)^3 + (-B)^3`. -/
private theorem sum_three_cubes_cancel (A B C : Int) :
    (A + B) ^ 3 + (-A + C) ^ 3 + (-B) ^ 3 =
      3 * A * A * B + 3 * A * B * B + 3 * A * A * C - 3 * A * C * C + C * C * C := by
  have h1 : (A + B) ^ 3 = A * A * A + 3 * A * A * B + 3 * A * B * B + B * B * B := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    simp only [Int.add_mul, Int.mul_add]
    have a1 : A * B * A = A * A * B := by ac_rfl
    have a2 : B * A * A = A * A * B := by ac_rfl
    have a3 : B * A * B = A * B * B := by ac_rfl
    have a4 : B * B * A = A * B * B := by ac_rfl
    have c1 : 3 * A * A * B = 3 * (A * A * B) := by ac_rfl
    have c2 : 3 * A * B * B = 3 * (A * B * B) := by ac_rfl
    rw [a1, a2, a3, a4, c1, c2]
    omega
  have h2 : (-A + C) ^ 3 = -(A * A * A) + 3 * A * A * C - 3 * A * C * C + C * C * C := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have a1 : A * C * A = A * A * C := by ac_rfl
    have a2 : C * A * A = A * A * C := by ac_rfl
    have a3 : C * A * C = A * C * C := by ac_rfl
    have a4 : C * C * A = A * C * C := by ac_rfl
    have c1 : 3 * A * A * C = 3 * (A * A * C) := by ac_rfl
    have c2 : 3 * A * C * C = 3 * (A * C * C) := by ac_rfl
    rw [a1, a2, a3, a4, c1, c2]
    omega
  have h3 : (-B) ^ 3 = -(B * B * B) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [h1, h2, h3]
  omega

/-- Exact Ryley 3-cube identity over `ℤ`:
    `(p^3 + q*r)^3 + (-p^3 + p*r)^3 + (-q*r)^3 = N * (6 * N * p^2)^3`. -/
theorem ryley_cube_identity (N : Int) :
    let p := N ^ 2 + 3
    let q := N ^ 2 - 3
    let r := 36 * N ^ 2
    (p ^ 3 + q * r) ^ 3 + (-p ^ 3 + p * r) ^ 3 + (-(q * r)) ^ 3 = N * (6 * N * p ^ 2) ^ 3 := by
  intro p q r
  rw [sum_three_cubes_cancel (p ^ 3) (q * r) (p * r)]
  -- Factor out p^3 * r and use:
  --   p + q = 2 * N^2
  --   r = 3 * (p^2 - q^2) = 36 * N^2
  have hpq_add : p + q = 2 * N ^ 2 := by
    dsimp only [p, q]; omega
  have hr_eq : r = 3 * (p * p - q * q) := by
    dsimp only [p, q, r]
    have h1 : (N ^ 2 + 3) * (N ^ 2 + 3) = N ^ 2 * N ^ 2 + 6 * N ^ 2 + 9 := by
      simp only [Int.add_mul, Int.mul_add]; omega
    have h2 : (N ^ 2 - 3) * (N ^ 2 - 3) = N ^ 2 * N ^ 2 - 6 * N ^ 2 + 9 := by
      simp only [Int.sub_mul, Int.mul_sub]; omega
    rw [h1, h2]; omega
  -- Rewrite p^3 as p * p * p and p^2 as p * p
  have hp3 : p ^ 3 = p * p * p := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hp2 : p ^ 2 = p * p := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  -- Core factorization:
  --   LHS = p^3 * r * (3 * p^3 * (p + q) + r * (r - 3 * (p*p - q*q)))
  have hlhs :
      3 * p ^ 3 * p ^ 3 * (q * r) + 3 * p ^ 3 * (q * r) * (q * r) +
      3 * p ^ 3 * p ^ 3 * (p * r) - 3 * p ^ 3 * (p * r) * (p * r) +
      p * r * (p * r) * (p * r)
      = p ^ 3 * r * (3 * p ^ 3 * (p + q) + r * (r - 3 * (p * p - q * q))) := by
    rw [hp3]
    -- Both sides are multilinear polynomials in p, q, r; expand both via Int distributivity
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    -- Normalize associativity & commutativity of each monomial
    have t1 : p * p * p * (p * p * p) * (q * r) = p * p * p * r * (p * p * p * q) := by
      ac_rfl
    have t2 : p * p * p * (q * r) * (q * r) = p * p * p * r * (r * (q * q)) := by
      ac_rfl
    have t3 : p * p * p * (p * p * p) * (p * r) = p * p * p * r * (p * p * p * p) := by
      ac_rfl
    have t4 : p * p * p * (p * r) * (p * r) = p * p * p * r * (r * (p * p)) := by
      ac_rfl
    have t5 : p * r * (p * r) * (p * r) = p * p * p * r * (r * r) := by
      ac_rfl
    have s1 : 3 * (p * p * p) * (p * p * p) * (q * r) = 3 * (p * p * p * (p * p * p) * (q * r)) := by ac_rfl
    have s2 : 3 * (p * p * p) * (q * r) * (q * r) = 3 * (p * p * p * (q * r) * (q * r)) := by ac_rfl
    have s3 : 3 * (p * p * p) * (p * p * p) * (p * r) = 3 * (p * p * p * (p * p * p) * (p * r)) := by ac_rfl
    have s4 : 3 * (p * p * p) * (p * r) * (p * r) = 3 * (p * p * p * (p * r) * (p * r)) := by ac_rfl
    have u1 : p * p * p * r * (3 * (p * p * p) * p) = 3 * (p * p * p * r * (p * p * p * p)) := by ac_rfl
    have u2 : p * p * p * r * (3 * (p * p * p) * q) = 3 * (p * p * p * r * (p * p * p * q)) := by ac_rfl
    have u3 : p * p * p * r * (r * (3 * (p * p))) = 3 * (p * p * p * r * (r * (p * p))) := by ac_rfl
    have u4 : p * p * p * r * (r * (3 * (q * q))) = 3 * (p * p * p * r * (r * (q * q))) := by ac_rfl
    rw [s1, s2, s3, s4, t1, t2, t3, t4, t5, u1, u2, u3, u4]
    omega
  rw [hlhs, hpq_add, ← hr_eq]
  simp only [Int.sub_self, Int.mul_zero, Int.add_zero]
  -- Now goal is: p^3 * r * (3 * p^3 * (2 * N^2)) = N * (6 * N * p^2)^3
  dsimp only [r]
  have hN2 : N ^ 2 = N * N := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [hp3, hp2, hN2]
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  have h216 : (36 : Int) * 3 * 2 = 6 * 6 * 6 := by decide
  calc
    p * p * p * (36 * (N * N)) * (3 * (p * p * p) * (2 * (N * N)))
        = (36 * 3 * 2) * (N * N * N * N * (p * p * p * p * p * p)) := by ac_rfl
    _   = (6 * 6 * 6) * (N * N * N * N * (p * p * p * p * p * p)) := by rw [h216]
    _   = N * (6 * N * (p * p) * (6 * N * (p * p)) * (6 * N * (p * p))) := by ac_rfl

/-! ## 2. Degree `d = 5`: Polynomial Composition of Size `[r, s, 6]` over `ℚ[X, Y]` -/

def a5 : Int := -225478523
def b5 : Int := -172632729
def c5 : Int :=  112165576
def d5 : Int := -291996273
def e5 : Int :=  277027261
def f5 : Int :=  100192381

def C1 : Int := -39229512181325041564326437290620000

theorem C1_ne_zero : C1 ≠ 0 := by decide

/-- Binomial expansion of `(T + x)^5` in `Int`. -/
private theorem add_pow_five (T x : Int) :
    (T + x) ^ 5 =
      T ^ 5 + 5 * x * T ^ 4 + 10 * x ^ 2 * T ^ 3 + 10 * x ^ 3 * T ^ 2 + 5 * x ^ 4 * T + x ^ 5 := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  simp only [Int.add_mul, Int.mul_add]
  have m4 : T * T * T * T * x = x * (T * T * T * T) := by ac_rfl
  have m3a : T * T * T * x * T = x * (T * T * T * T) := by ac_rfl
  have m3b : T * T * x * T * T = x * (T * T * T * T) := by ac_rfl
  have m3c : T * x * T * T * T = x * (T * T * T * T) := by ac_rfl
  have m3d : x * T * T * T * T = x * (T * T * T * T) := by ac_rfl
  have m2a : T * T * T * x * x = x * x * (T * T * T) := by ac_rfl
  have m2b : T * T * x * T * x = x * x * (T * T * T) := by ac_rfl
  have m2c : T * T * x * x * T = x * x * (T * T * T) := by ac_rfl
  have m2d : T * x * T * T * x = x * x * (T * T * T) := by ac_rfl
  have m2e : T * x * T * x * T = x * x * (T * T * T) := by ac_rfl
  have m2f : T * x * x * T * T = x * x * (T * T * T) := by ac_rfl
  have m2g : x * T * T * T * x = x * x * (T * T * T) := by ac_rfl
  have m2h : x * T * T * x * T = x * x * (T * T * T) := by ac_rfl
  have m2i : x * T * x * T * T = x * x * (T * T * T) := by ac_rfl
  have m2j : x * x * T * T * T = x * x * (T * T * T) := by ac_rfl
  have m1a : T * T * x * x * x = x * x * x * (T * T) := by ac_rfl
  have m1b : T * x * T * x * x = x * x * x * (T * T) := by ac_rfl
  have m1c : T * x * x * T * x = x * x * x * (T * T) := by ac_rfl
  have m1d : T * x * x * x * T = x * x * x * (T * T) := by ac_rfl
  have m1e : x * T * T * x * x = x * x * x * (T * T) := by ac_rfl
  have m1f : x * T * x * T * x = x * x * x * (T * T) := by ac_rfl
  have m1g : x * T * x * x * T = x * x * x * (T * T) := by ac_rfl
  have m1h : x * x * T * T * x = x * x * x * (T * T) := by ac_rfl
  have m1i : x * x * T * x * T = x * x * x * (T * T) := by ac_rfl
  have m1j : x * x * x * T * T = x * x * x * (T * T) := by ac_rfl
  have m0a : T * x * x * x * x = x * x * x * x * T := by ac_rfl
  have m0b : x * T * x * x * x = x * x * x * x * T := by ac_rfl
  have m0c : x * x * T * x * x = x * x * x * x * T := by ac_rfl
  have m0d : x * x * x * T * x = x * x * x * x * T := by ac_rfl
  have c4 : 5 * x * (T * T * T * T) = 5 * (x * (T * T * T * T)) := by ac_rfl
  have c3 : 10 * (x * x) * (T * T * T) = 10 * (x * x * (T * T * T)) := by ac_rfl
  have c2 : 10 * (x * x * x) * (T * T) = 10 * (x * x * x * (T * T)) := by ac_rfl
  have c1 : 5 * (x * x * x * x) * T = 5 * (x * x * x * x * T) := by ac_rfl
  rw [m4, m3a, m3b, m3c, m3d, m2a, m2b, m2c, m2d, m2e, m2f, m2g, m2h, m2i, m2j,
      m1a, m1b, m1c, m1d, m1e, m1f, m1g, m1h, m1i, m1j, m0a, m0b, m0c, m0d,
      c4, c3, c2, c1]
  omega

/-- Oddness of 5th power: `(-y)^5 = -(y^5)`. -/
private theorem neg_pow_five (y : Int) : (-y) ^ 5 = -(y ^ 5) := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]

/-- Scaling of 5th power: `(2 * y)^5 = 32 * y^5`. -/
private theorem two_mul_pow_five (y : Int) : (2 * y) ^ 5 = 32 * y ^ 5 := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  have h32 : (2 : Int) * 2 * 2 * 2 * 2 = 32 := by decide
  calc
    2 * y * (2 * y) * (2 * y) * (2 * y) * (2 * y)
        = (2 * 2 * 2 * 2 * 2) * (y * y * y * y * y) := by ac_rfl
    _   = 32 * (y * y * y * y * y) := by rw [h32]

/-- Multigrade moment cancellations for `(a5, b5, c5)` vs `(d5, e5, f5)`. -/
theorem moments_cancel :
    (a5 + b5 + 32 * c5 - d5 - e5 - 32 * f5 = 0) ∧
    (a5 ^ 2 + b5 ^ 2 + 32 * c5 ^ 2 - d5 ^ 2 - e5 ^ 2 - 32 * f5 ^ 2 = 0) ∧
    (a5 ^ 3 + b5 ^ 3 + 32 * c5 ^ 3 - d5 ^ 3 - e5 ^ 3 - 32 * f5 ^ 3 = 0) ∧
    (5 * (a5 ^ 4 + b5 ^ 4 + 32 * c5 ^ 4 - d5 ^ 4 - e5 ^ 4 - 32 * f5 ^ 4) = C1) ∧
    (a5 ^ 5 + b5 ^ 5 + 32 * c5 ^ 5 - d5 ^ 5 - e5 ^ 5 - 32 * f5 ^ 5 = 0) := by
  decide

/-- Exact 6-term 5th-power polynomial identity over `ℤ` (hence over `ℚ[X, Y]`):
    `(T + a5)^5 + (T + b5)^5 + (2*T + 2*c5)^5 + (-T - d5)^5 + (-T - e5)^5 + (-2*T - 2*f5)^5 = C1 * T`. -/
theorem choudhry_fifth_power_identity (T : Int) :
    (T + a5) ^ 5 + (T + b5) ^ 5 + (2 * T + 2 * c5) ^ 5 +
    (-T - d5) ^ 5 + (-T - e5) ^ 5 + (-2 * T - 2 * f5) ^ 5 = C1 * T := by
  have h2c : 2 * T + 2 * c5 = 2 * (T + c5) := by omega
  have hnd : -T - d5 = -(T + d5) := by omega
  have hne : -T - e5 = -(T + e5) := by omega
  have hnf : -2 * T - 2 * f5 = -(2 * (T + f5)) := by omega
  rw [h2c, hnd, hne, hnf, neg_pow_five, neg_pow_five, neg_pow_five,
      two_mul_pow_five, two_mul_pow_five]
  rw [add_pow_five T a5, add_pow_five T b5, add_pow_five T c5,
      add_pow_five T d5, add_pow_five T e5, add_pow_five T f5]
  rcases moments_cancel with ⟨h1, h2, h3, h4, h5⟩
  -- Collect coefficients of T^4, T^3, T^2, T^1, T^0
  have k4 : 5 * a5 * T ^ 4 + 5 * b5 * T ^ 4 + 32 * (5 * c5 * T ^ 4) -
            5 * d5 * T ^ 4 - 5 * e5 * T ^ 4 - 32 * (5 * f5 * T ^ 4) =
            5 * (a5 + b5 + 32 * c5 - d5 - e5 - 32 * f5) * T ^ 4 := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
    have r1 : 32 * (5 * c5 * T ^ 4) = 5 * (32 * c5) * T ^ 4 := by ac_rfl
    have r2 : 32 * (5 * f5 * T ^ 4) = 5 * (32 * f5) * T ^ 4 := by ac_rfl
    rw [r1, r2]; omega
  have k3 : 10 * a5 ^ 2 * T ^ 3 + 10 * b5 ^ 2 * T ^ 3 + 32 * (10 * c5 ^ 2 * T ^ 3) -
            10 * d5 ^ 2 * T ^ 3 - 10 * e5 ^ 2 * T ^ 3 - 32 * (10 * f5 ^ 2 * T ^ 3) =
            10 * (a5 ^ 2 + b5 ^ 2 + 32 * c5 ^ 2 - d5 ^ 2 - e5 ^ 2 - 32 * f5 ^ 2) * T ^ 3 := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
    have r1 : 32 * (10 * c5 ^ 2 * T ^ 3) = 10 * (32 * c5 ^ 2) * T ^ 3 := by ac_rfl
    have r2 : 32 * (10 * f5 ^ 2 * T ^ 3) = 10 * (32 * f5 ^ 2) * T ^ 3 := by ac_rfl
    rw [r1, r2]; omega
  have k2 : 10 * a5 ^ 3 * T ^ 2 + 10 * b5 ^ 3 * T ^ 2 + 32 * (10 * c5 ^ 3 * T ^ 2) -
            10 * d5 ^ 3 * T ^ 2 - 10 * e5 ^ 3 * T ^ 2 - 32 * (10 * f5 ^ 3 * T ^ 2) =
            10 * (a5 ^ 3 + b5 ^ 3 + 32 * c5 ^ 3 - d5 ^ 3 - e5 ^ 3 - 32 * f5 ^ 3) * T ^ 2 := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
    have r1 : 32 * (10 * c5 ^ 3 * T ^ 2) = 10 * (32 * c5 ^ 3) * T ^ 2 := by ac_rfl
    have r2 : 32 * (10 * f5 ^ 3 * T ^ 2) = 10 * (32 * f5 ^ 3) * T ^ 2 := by ac_rfl
    rw [r1, r2]; omega
  have k1 : 5 * a5 ^ 4 * T + 5 * b5 ^ 4 * T + 32 * (5 * c5 ^ 4 * T) -
            5 * d5 ^ 4 * T - 5 * e5 ^ 4 * T - 32 * (5 * f5 ^ 4 * T) =
            5 * (a5 ^ 4 + b5 ^ 4 + 32 * c5 ^ 4 - d5 ^ 4 - e5 ^ 4 - 32 * f5 ^ 4) * T := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
    have r1 : 32 * (5 * c5 ^ 4 * T) = 5 * (32 * c5 ^ 4) * T := by ac_rfl
    have r2 : 32 * (5 * f5 ^ 4 * T) = 5 * (32 * f5 ^ 4) * T := by ac_rfl
    rw [r1, r2]; omega
  rw [h1] at k4; simp only [Int.mul_zero, Int.zero_mul] at k4
  rw [h2] at k3; simp only [Int.mul_zero, Int.zero_mul] at k3
  rw [h3] at k2; simp only [Int.mul_zero, Int.zero_mul] at k2
  rw [h4] at k1
  simp only [Int.mul_add]
  omega

#print axioms ryley_cube_identity
#print axioms choudhry_fifth_power_identity
#print axioms C1_ne_zero

end BeckerCompositions
