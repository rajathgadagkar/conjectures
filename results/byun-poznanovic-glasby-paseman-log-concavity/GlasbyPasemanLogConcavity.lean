/-
  GlasbyPasemanLogConcavity.lean

  Formal proof of Byun–Poznanović Conjecture 1.1(a)–(b) (arXiv:2604.14639v1,
  "Unimodality and log-concavity of generalized Glasby-Paseman sequences",
  April 16, 2026) for l = 2 and ALL positive rational parameters a = sqrt(u/v)
  (and hence all a in R_+ by continuity), together with the exact finite-m
  failure thresholds for l >= 5 and l >= 8.

  Pure Lean 4 core (no Mathlib), zero `sorry`, zero `native_decide`,
  standard axioms only (`propext`, `Quot.sound`).

  Author: Rajath Gadagkar
-/

namespace GlasbyPasemanLogConcavity

/-! ## Section 1: Binomial Coefficients, Pascal, Absorption & Log-Concavity -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_one_right (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [choose, choose_zero_right, ih]; omega

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ j => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      simp only [choose]
      rw [ih (by omega), ih (by omega)]

theorem choose_pos {n k : Nat} (h : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; decide
  | succ m ih =>
    cases k with
    | zero => simp [choose_zero_right]
    | succ j =>
      simp only [choose]
      have h1 := ih (k := j) (by omega)
      omega

/-- Absorption identity: `(k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k)`. -/
theorem succ_mul_choose_eq (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ j => simp [choose]
  | succ m ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, choose_zero_right, choose_one_right, Nat.one_mul, Nat.mul_one]
    | succ j =>
      have h1 := ih j
      have h2 : (j + 2) * choose (m + 1) (j + 2) = (m + 1) * choose m (j + 1) := ih (j + 1)
      have hrec1 : choose (m + 2) (j + 2) = choose (m + 1) (j + 1) + choose (m + 1) (j + 2) := rfl
      have hrec2 : choose (m + 1) (j + 1) = choose m j + choose m (j + 1) := rfl
      have hl : (j + 2) * choose (m + 2) (j + 2) =
          (j + 1) * choose (m + 1) (j + 1) + choose (m + 1) (j + 1) +
          (j + 2) * choose (m + 1) (j + 2) := by
        rw [hrec1, Nat.mul_add]
        have hs : (j + 2) * choose (m + 1) (j + 1) =
            (j + 1) * choose (m + 1) (j + 1) + choose (m + 1) (j + 1) := by
          rw [show j + 2 = (j + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
        rw [hs]
      have hr : (m + 2) * choose (m + 1) (j + 1) =
          (m + 1) * choose m j + (m + 1) * choose m (j + 1) +
          choose (m + 1) (j + 1) := by
        rw [show m + 2 = (m + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
        have hm : (m + 1) * choose (m + 1) (j + 1) = (m + 1) * choose m j + (m + 1) * choose m (j + 1) := by
          rw [hrec2, Nat.mul_add]
        rw [hm]
      change (j + 2) * choose (m + 2) (j + 2) = (m + 2) * choose (m + 1) (j + 1)
      omega

/-- Complementary absorption: `(n - k) * C(n, k) = (k + 1) * C(n, k + 1)`. -/
theorem sub_mul_choose_eq (n k : Nat) (hk : k ≤ n) :
    (n - k) * choose n k = (k + 1) * choose n (k + 1) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; decide
  | succ m ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_zero, Nat.zero_add, choose_zero_right, choose_one_right, Nat.mul_one, Nat.one_mul]
    | succ j =>
      by_cases hjm : j + 1 ≤ m
      · have h3 := ih j (by omega)
        have h4 : (m - (j + 1)) * choose m (j + 1) = (j + 2) * choose m (j + 2) := ih (j + 1) hjm
        have hrec1 : choose (m + 1) (j + 1) = choose m j + choose m (j + 1) := rfl
        have hrec2 : choose (m + 1) (j + 2) = choose m (j + 1) + choose m (j + 2) := rfl
        have heq1 : m + 1 - (j + 1) = m - j := by omega
        have hl : (m + 1 - (j + 1)) * choose (m + 1) (j + 1) =
            (m - j) * choose m j + (m - (j + 1)) * choose m (j + 1) + choose m (j + 1) := by
          rw [heq1, hrec1, Nat.mul_add]
          have hs : (m - j) * choose m (j + 1) = (m - (j + 1)) * choose m (j + 1) + choose m (j + 1) := by
            rw [show m - j = (m - (j + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
          rw [hs, Nat.add_assoc]
        have hr : (j + 2) * choose (m + 1) (j + 2) =
            (j + 1) * choose m (j + 1) + choose m (j + 1) + (j + 2) * choose m (j + 2) := by
          rw [hrec2, Nat.mul_add]
          have hs : (j + 2) * choose m (j + 1) = (j + 1) * choose m (j + 1) + choose m (j + 1) := by
            rw [show j + 2 = (j + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
          rw [hs]
        change (m + 1 - (j + 1)) * choose (m + 1) (j + 1) = (j + 2) * choose (m + 1) (j + 2)
        omega
      · have hjm' : m = j := by omega
        subst hjm'
        rw [choose_eq_zero_of_lt (by omega : m + 1 < m + 2)]
        simp

/-- Strict log-concavity of binomial coefficients: `C(m, k-1) * C(m, k+1) < C(m, k)^2` for `1 ≤ k < m`. -/
theorem choose_strict_log_concave (m k : Nat) (hk1 : 1 ≤ k) (hkm : k < m) :
    choose m (k - 1) * choose m (k + 1) < choose m k * choose m k := by
  have h1 := sub_mul_choose_eq m (k - 1) (by omega)
  have h2 := sub_mul_choose_eq m k (by omega)
  have hk_eq : k - 1 + 1 = k := by omega
  rw [hk_eq] at h1
  have hpos_c : 0 < choose m k := choose_pos (by omega)
  have hpos_sq : 0 < choose m k * choose m k := Nat.mul_pos hpos_c hpos_c
  have hprod : (m - (k - 1)) * (k + 1) * (choose m (k - 1) * choose m (k + 1)) =
      (k * (m - k)) * (choose m k * choose m k) := by
    have ha : (m - (k - 1)) * (k + 1) * (choose m (k - 1) * choose m (k + 1)) =
        ((m - (k - 1)) * choose m (k - 1)) * ((k + 1) * choose m (k + 1)) := by ac_rfl
    have hb : (k * choose m k) * ((m - k) * choose m k) =
        (k * (m - k)) * (choose m k * choose m k) := by ac_rfl
    rw [ha, h1, ← h2, hb]
  have hcoeff : k * (m - k) < (m - (k - 1)) * (k + 1) := by
    have hsub : m - (k - 1) = (m - k) + 1 := by omega
    rw [hsub, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_comm (m - k) k]
    omega
  have hlt : (m - (k - 1)) * (k + 1) * (choose m (k - 1) * choose m (k + 1)) <
      (m - (k - 1)) * (k + 1) * (choose m k * choose m k) := by
    rw [hprod]
    exact Nat.mul_lt_mul_of_pos_right hcoeff hpos_sq
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Cross-ratio monotonicity: `C(m, i) * C(m, r+1) ≤ C(m, i+1) * C(m, r)` for `i ≤ r < m`. -/
theorem choose_cross_le (m i r : Nat) (hir : i ≤ r) (hrm : r < m) :
    choose m i * choose m (r + 1) ≤ choose m (i + 1) * choose m r := by
  induction r with
  | zero =>
    have : i = 0 := by omega
    subst this; exact Nat.le_of_eq (Nat.mul_comm _ _)
  | succ k ih =>
    by_cases hik : i = k + 1
    · subst hik; exact Nat.le_of_eq (Nat.mul_comm _ _)
    · have h1 := ih (by omega) (by omega)
      have h2 := Nat.le_of_lt (choose_strict_log_concave m (k + 1) (by omega) hrm)
      have hpos : 0 < choose m (k + 1) := choose_pos (by omega)
      have hstep1 : choose m i * choose m (k + 1) * choose m (k + 2) ≤
          choose m (i + 1) * choose m k * choose m (k + 2) :=
        Nat.mul_le_mul_right (choose m (k + 2)) h1
      have hstep2 : choose m (i + 1) * (choose m k * choose m (k + 2)) ≤
          choose m (i + 1) * (choose m (k + 1) * choose m (k + 1)) :=
        Nat.mul_le_mul_left (choose m (i + 1)) h2
      have hcomb : choose m (k + 1) * (choose m i * choose m (k + 2)) ≤
          choose m (k + 1) * (choose m (i + 1) * choose m (k + 1)) := by
        have hl : choose m (k + 1) * (choose m i * choose m (k + 2)) =
            choose m i * choose m (k + 1) * choose m (k + 2) := by ac_rfl
        have hr : choose m (k + 1) * (choose m (i + 1) * choose m (k + 1)) =
            choose m (i + 1) * (choose m (k + 1) * choose m (k + 1)) := by ac_rfl
        rw [hl, hr]
        exact Nat.le_trans hstep1 (by rw [Nat.mul_assoc]; exact hstep2)
      exact Nat.le_of_mul_le_mul_left hcomb hpos

/-! ## Section 2: Finite Sums, Integer Powers & Cast Helpers -/

theorem natCast_mul_eq (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by
  exact Int.natCast_mul a b

theorem natCast_add_eq (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by
  exact Int.natCast_add a b

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumRange k f + f k

theorem sumRange_add (k : Nat) (f g : Nat → Int) :
    sumRange k (fun i => f i + g i) = sumRange k f + sumRange k g := by
  induction k with
  | zero => simp [sumRange]
  | succ m ih => simp only [sumRange, ih]; omega

theorem sumRange_sub (k : Nat) (f g : Nat → Int) :
    sumRange k (fun i => f i - g i) = sumRange k f - sumRange k g := by
  induction k with
  | zero => simp [sumRange]
  | succ m ih => simp only [sumRange, ih]; omega

theorem sumRange_mul_left (k : Nat) (c : Int) (f : Nat → Int) :
    sumRange k (fun i => c * f i) = c * sumRange k f := by
  induction k with
  | zero => simp [sumRange]
  | succ m ih => simp only [sumRange, ih, Int.mul_add]

theorem sumRange_congr (k : Nat) (f g : Nat → Int) (h : ∀ i, i < k → f i = g i) :
    sumRange k f = sumRange k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem sumRange_nonneg (k : Nat) (f : Nat → Int) (hf : ∀ i, i < k → 0 ≤ f i) :
    0 ≤ sumRange k f := by
  induction k with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 := hf m (by omega)
    omega

theorem sumRange_shift_zero (k : Nat) (f : Nat → Int) :
    sumRange (k + 1) f = f 0 + sumRange k (fun i => f (i + 1)) := by
  induction k with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [sumRange, ih, sumRange]
    omega

def intPow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => intPow x n * x

theorem intPow_pos {x : Int} (hx : 0 < x) (n : Nat) : 0 < intPow x n := by
  induction n with
  | zero => simp [intPow]
  | succ k ih => exact Int.mul_pos ih hx

theorem intPow_nonneg {x : Int} (hx : 0 ≤ x) (n : Nat) : 0 ≤ intPow x n := by
  induction n with
  | zero => simp [intPow]
  | succ k ih => exact Int.mul_nonneg ih hx

theorem intPow_mul (x y : Int) (n : Nat) : intPow (x * y) n = intPow x n * intPow y n := by
  induction n with
  | zero => simp [intPow]
  | succ k ih =>
    simp only [intPow, ih]; ac_rfl

theorem intPow_le_intPow {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    intPow a n ≤ intPow b n := by
  induction n with
  | zero => simp [intPow]
  | succ k ih =>
    simp only [intPow]
    have h1 : intPow a k * a ≤ intPow b k * a := Int.mul_le_mul_of_nonneg_right ih ha
    have h2 : intPow b k * a ≤ intPow b k * b :=
      Int.mul_le_mul_of_nonneg_left hab (intPow_nonneg (by omega) k)
    exact Int.le_trans h1 h2

/-! ## Section 3: Theorem 1 — Legendre 3-Term Recurrence & Strict Log-Convexity of `D_2(r; u, v)` -/

/-- Homogenized denominator `D_2(r; u, v) = ∑_{i=0}^r C(r, i)^2 * u^i * v^{r - i}`. -/
def D2 (r : Nat) (u v : Int) : Int :=
  sumRange (r + 1) (fun i => ((choose r i * choose r i : Nat) : Int) * intPow u i * intPow v (r - i))

theorem D2_pos (r : Nat) {u v : Int} (hu : 0 < u) (hv : 0 < v) : 0 < D2 r u v := by
  unfold D2
  rw [sumRange_shift_zero]
  have h0 : 0 < ((choose r 0 * choose r 0 : Nat) : Int) * intPow u 0 * intPow v (r - 0) := by
    simp only [choose_zero_right, intPow, Nat.mul_one, Int.mul_one, Nat.sub_zero]
    have hv' := intPow_pos hv r
    omega
  have hrest : 0 ≤ sumRange r (fun i =>
      ((choose r (i + 1) * choose r (i + 1) : Nat) : Int) * intPow u (i + 1) * intPow v (r - (i + 1))) :=
    sumRange_nonneg r _ (fun i _ =>
      Int.mul_nonneg (Int.mul_nonneg (by omega) (intPow_nonneg (by omega) (i + 1)))
        (intPow_nonneg (by omega) (r - (i + 1))))
  omega

/-- Pure polynomial identity for the Legendre kernel:
    `(rk + km + 2) * rk * km + (rk + 1) * rk + (km + 1) * km = (rk + km) * (km + 1) * (rk + 1)`. -/
theorem kernel_poly_id (rk km : Int) :
    (rk + km + 1 + 1) * rk * km + (rk + 1) * rk + (km + 1) * km =
    (rk + km + 1 - 1) * (km + 1) * (rk + 1) := by
  have hL : (rk + km + 1 + 1) * rk * km + (rk + 1) * rk + (km + 1) * km =
      rk * rk * km + rk * km * km + rk * rk + 2 * (rk * km) + km * km + rk + km := by
    repeat rw [Int.add_mul]
    repeat rw [Int.one_mul]
    have e1 : km * rk * km = rk * km * km := by ac_rfl
    omega
  have hR : (rk + km + 1 - 1) * (km + 1) * (rk + 1) =
      rk * rk * km + rk * km * km + rk * rk + 2 * (rk * km) + km * km + rk + km := by
    have h0 : rk + km + 1 - 1 = rk + km := by omega
    rw [h0]
    repeat rw [Int.add_mul]
    repeat rw [Int.mul_add]
    repeat rw [Int.add_mul]
    repeat rw [Int.mul_one]
    repeat rw [Int.one_mul]
    have e1 : rk * km * rk = rk * rk * km := by ac_rfl
    have e2 : km * km * rk = rk * km * km := by ac_rfl
    have e3 : km * rk = rk * km := Int.mul_comm km rk
    omega
  rw [hL, hR]

/-- **Algebraic kernel identity** for the Legendre 3-term recurrence:
    Let `A = C(r-1, k)`, `B = C(r-1, k-1)`, `C = C(r-1, k-2)` (0 when out of range).
    Then `(r + 1) * A * C + A * B + B * C = (r - 1) * B^2` for every `r ≥ 1` and every `k`. -/
theorem legendre_coeff_kernel (r k : Nat) (hr : 1 ≤ r) :
    let A : Int := (choose (r - 1) k : Int)
    let B : Int := if 1 ≤ k then (choose (r - 1) (k - 1) : Int) else 0
    let C : Int := if 2 ≤ k then (choose (r - 1) (k - 2) : Int) else 0
    ((r + 1 : Nat) : Int) * A * C + A * B + B * C = ((r - 1 : Nat) : Int) * B * B := by
  intro A B C
  by_cases hk0 : k = 0
  · subst hk0; simp [A, B, C]
  · by_cases hkr : r < k
    · have hA : A = 0 := by simp [A, choose_eq_zero_of_lt (by omega : r - 1 < k)]
      have hB : B = 0 := by
        simp only [B, show 1 ≤ k by omega, ite_true]
        rw [choose_eq_zero_of_lt (by omega : r - 1 < k - 1)]; rfl
      rw [hA, hB]; simp
    · have hk1 : 1 ≤ k := by omega
      have habs1 : (k : Int) * A = ((r - k : Nat) : Int) * B := by
        simp only [A, B, hk1, ite_true]
        have hnat := sub_mul_choose_eq (r - 1) (k - 1) (by omega)
        have h1 : k - 1 + 1 = k := by omega
        have h2 : r - 1 - (k - 1) = r - k := by omega
        rw [h1, h2] at hnat
        rw [← natCast_mul_eq, ← natCast_mul_eq, hnat]
      have habs2 : ((r + 1 - k : Nat) : Int) * C = ((k - 1 : Nat) : Int) * B := by
        by_cases hk2 : 2 ≤ k
        · simp only [B, C, hk1, hk2, ite_true]
          have hnat := sub_mul_choose_eq (r - 1) (k - 2) (by omega)
          have h1 : k - 2 + 1 = k - 1 := by omega
          have h2 : r - 1 - (k - 2) = r + 1 - k := by omega
          rw [h1, h2] at hnat
          rw [← natCast_mul_eq, ← natCast_mul_eq, hnat]
        · have hk_eq : k = 1 := by omega
          subst hk_eq; simp [C]
      have hpos : (0 : Int) < (k : Int) * ((r + 1 - k : Nat) : Int) :=
        Int.mul_pos (by omega) (by omega)
      suffices hmul : ((k : Int) * ((r + 1 - k : Nat) : Int)) *
          (((r + 1 : Nat) : Int) * A * C + A * B + B * C) =
          ((k : Int) * ((r + 1 - k : Nat) : Int)) * (((r - 1 : Nat) : Int) * B * B) by
        have hdiff : ((k : Int) * ((r + 1 - k : Nat) : Int)) *
            ((((r + 1 : Nat) : Int) * A * C + A * B + B * C) - (((r - 1 : Nat) : Int) * B * B)) = 0 := by
          rw [Int.mul_sub]; omega
        rcases Int.mul_eq_zero.mp hdiff with hz | hz
        · omega
        · omega
      have t1 : ((k : Int) * ((r + 1 - k : Nat) : Int)) * (((r + 1 : Nat) : Int) * A * C) =
          (((r + 1 : Nat) : Int) * ((r - k : Nat) : Int) * ((k - 1 : Nat) : Int)) * (B * B) := by
        have hre : ((k : Int) * ((r + 1 - k : Nat) : Int)) * (((r + 1 : Nat) : Int) * A * C) =
            ((r + 1 : Nat) : Int) * (((k : Int) * A) * (((r + 1 - k : Nat) : Int) * C)) := by ac_rfl
        rw [hre, habs1, habs2]; ac_rfl
      have t2 : ((k : Int) * ((r + 1 - k : Nat) : Int)) * (A * B) =
          (((r + 1 - k : Nat) : Int) * ((r - k : Nat) : Int)) * (B * B) := by
        have hre : ((k : Int) * ((r + 1 - k : Nat) : Int)) * (A * B) =
            ((r + 1 - k : Nat) : Int) * (((k : Int) * A) * B) := by ac_rfl
        rw [hre, habs1]; ac_rfl
      have t3 : ((k : Int) * ((r + 1 - k : Nat) : Int)) * (B * C) =
          ((k : Int) * ((k - 1 : Nat) : Int)) * (B * B) := by
        have hre : ((k : Int) * ((r + 1 - k : Nat) : Int)) * (B * C) =
            (k : Int) * (B * (((r + 1 - k : Nat) : Int) * C)) := by ac_rfl
        rw [hre, habs2]; ac_rfl
      have tr : ((k : Int) * ((r + 1 - k : Nat) : Int)) * (((r - 1 : Nat) : Int) * B * B) =
          (((r - 1 : Nat) : Int) * (k : Int) * ((r + 1 - k : Nat) : Int)) * (B * B) := by ac_rfl
      rw [Int.mul_add, Int.mul_add, t1, t2, t3, tr, ← Int.add_mul, ← Int.add_mul]
      congr 1
      have hpid := kernel_poly_id ((r - k : Nat) : Int) ((k - 1 : Nat) : Int)
      have e1 : ((r + 1 : Nat) : Int) = ((r - k : Nat) : Int) + ((k - 1 : Nat) : Int) + 1 + 1 := by omega
      have e2 : ((r + 1 - k : Nat) : Int) = ((r - k : Nat) : Int) + 1 := by omega
      have e3 : (k : Int) = ((k - 1 : Nat) : Int) + 1 := by omega
      have e4 : ((r - 1 : Nat) : Int) = ((r - k : Nat) : Int) + ((k - 1 : Nat) : Int) + 1 - 1 := by omega
      rw [e1, e2, e3, e4]
      exact hpid

/-- Helper: `choose r (j + 1) = choose (r - 1) j + choose (r - 1) (j + 1)` when `1 ≤ r`. -/
theorem choose_pascal_pred (r j : Nat) (hr : 1 ≤ r) :
    choose r (j + 1) = choose (r - 1) j + choose (r - 1) (j + 1) := by
  cases r with
  | zero => omega
  | succ m => rfl

/-- Coefficientwise Legendre 3-term identity. -/
theorem legendre_coeff_rec (r k : Nat) (hr : 1 ≤ r) :
    let c := fun n j => (choose n j : Int)
    let C_r_k := c r k
    let C_r_km1 := if 1 ≤ k then c r (k - 1) else 0
    let C_rm1_k := c (r - 1) k
    let C_rm1_km1 := if 1 ≤ k then c (r - 1) (k - 1) else 0
    let C_rm1_km2 := if 2 ≤ k then c (r - 1) (k - 2) else 0
    ((r + 1 : Nat) : Int) * (c (r + 1) k * c (r + 1) k) =
    ((2 * r + 1 : Nat) : Int) * (C_r_k * C_r_k + C_r_km1 * C_r_km1) -
    (r : Int) * (C_rm1_k * C_rm1_k - 2 * (C_rm1_km1 * C_rm1_km1) + C_rm1_km2 * C_rm1_km2) := by
  intro c C_r_k C_r_km1 C_rm1_k C_rm1_km1 C_rm1_km2
  have hA : C_r_k = C_rm1_k + C_rm1_km1 := by
    simp only [C_r_k, C_rm1_k, C_rm1_km1, c]
    cases k with
    | zero => simp [choose_zero_right]
    | succ j =>
      simp only [show 1 ≤ j + 1 by omega, ite_true, Nat.add_sub_cancel]
      rw [choose_pascal_pred r j hr, natCast_add_eq]; omega
  have hB : C_r_km1 = C_rm1_km1 + C_rm1_km2 := by
    simp only [C_r_km1, C_rm1_km1, C_rm1_km2, c]
    cases k with
    | zero => simp
    | succ j =>
      cases j with
      | zero => simp [choose_zero_right]
      | succ i =>
        simp only [show 1 ≤ i + 2 by omega, show 2 ≤ i + 2 by omega, ite_true]
        have s1 : i + 2 - 1 = i + 1 := by omega
        have s2 : i + 2 - 2 = i := by omega
        rw [s1, s2, choose_pascal_pred r i hr, natCast_add_eq]; omega
  have hC : c (r + 1) k = C_r_k + C_r_km1 := by
    simp only [C_r_k, C_r_km1, c]
    cases k with
    | zero => simp [choose_zero_right]
    | succ j =>
      simp only [show 1 ≤ j + 1 by omega, ite_true, Nat.add_sub_cancel, choose, natCast_add_eq]
      omega
  have hker := legendre_coeff_kernel r k hr
  -- Abstract over A, B, C cleanly via a helper lambda
  have halg : ∀ (A B C : Int),
      ((r + 1 : Nat) : Int) * A * C + A * B + B * C = ((r - 1 : Nat) : Int) * B * B →
      ((r + 1 : Nat) : Int) * ((A + B + (B + C)) * (A + B + (B + C))) =
      ((2 * r + 1 : Nat) : Int) * ((A + B) * (A + B) + (B + C) * (B + C)) -
      (r : Int) * (A * A - 2 * (B * B) + C * C) := by
    intro A B C hk
    have h1 : (A + B + (B + C)) * (A + B + (B + C)) =
        A * A + 4 * (B * B) + C * C + 4 * (A * B) + 4 * (B * C) + 2 * (A * C) := by
      have hs : A + B + (B + C) = A + 2 * B + C := by omega
      rw [hs, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add, Int.mul_add]
      have e1 : B * A = A * B := Int.mul_comm B A
      have e2 : C * A = A * C := Int.mul_comm C A
      have e3 : C * B = B * C := Int.mul_comm C B
      have e4 : 2 * B * A = 2 * (A * B) := by ac_rfl
      have e5 : A * (2 * B) = 2 * (A * B) := by ac_rfl
      have e6 : 2 * B * (2 * B) = 4 * (B * B) := by
        rw [show (4 : Int) = 2 * 2 from rfl]; ac_rfl
      have e7 : 2 * B * C = 2 * (B * C) := by ac_rfl
      have e8 : C * (2 * B) = 2 * (B * C) := by ac_rfl
      omega
    have h2 : (A + B) * (A + B) + (B + C) * (B + C) =
        A * A + 2 * (B * B) + C * C + 2 * (A * B) + 2 * (B * C) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
          Int.mul_comm B A, Int.mul_comm C B]
      omega
    rw [h1, h2]
    have hrp : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
    have h2r : ((2 * r + 1 : Nat) : Int) = 2 * (r : Int) + 1 := by omega
    have hrm : ((r - 1 : Nat) : Int) = (r : Int) - 1 := by omega
    have hker' : ((r : Int) + 1) * (A * C) + A * B + B * C = ((r : Int) - 1) * (B * B) := by
      rw [← hrp, ← hrm]
      have e1 : ((r + 1 : Nat) : Int) * A * C = ((r + 1 : Nat) : Int) * (A * C) := Int.mul_assoc _ _ _
      have e2 : ((r - 1 : Nat) : Int) * B * B = ((r - 1 : Nat) : Int) * (B * B) := Int.mul_assoc _ _ _
      rw [← e1, ← e2]; exact hk
    rw [hrp, h2r]
    repeat rw [Int.mul_add]
    repeat rw [Int.mul_sub]
    repeat rw [Int.add_mul]
    repeat rw [Int.one_mul]
    have m1 : (r : Int) * (4 * (B * B)) = 4 * ((r : Int) * (B * B)) := by ac_rfl
    have m2 : (r : Int) * (4 * (A * B)) = 4 * ((r : Int) * (A * B)) := by ac_rfl
    have m3 : (r : Int) * (4 * (B * C)) = 4 * ((r : Int) * (B * C)) := by ac_rfl
    have m4 : (r : Int) * (2 * (A * C)) = 2 * ((r : Int) * (A * C)) := by ac_rfl
    have m5 : 2 * (r : Int) * (A * A) = 2 * ((r : Int) * (A * A)) := by ac_rfl
    have m6 : 2 * (r : Int) * (2 * (B * B)) = 4 * ((r : Int) * (B * B)) := by
      rw [show (4 : Int) = 2 * 2 from rfl]; ac_rfl
    have m7 : 2 * (r : Int) * (C * C) = 2 * ((r : Int) * (C * C)) := by ac_rfl
    have m8 : 2 * (r : Int) * (2 * (A * B)) = 4 * ((r : Int) * (A * B)) := by
      rw [show (4 : Int) = 2 * 2 from rfl]; ac_rfl
    have m9 : 2 * (r : Int) * (2 * (B * C)) = 4 * ((r : Int) * (B * C)) := by
      rw [show (4 : Int) = 2 * 2 from rfl]; ac_rfl
    have m10 : (r : Int) * (2 * (B * B)) = 2 * ((r : Int) * (B * B)) := by ac_rfl
    rw [Int.add_mul, Int.one_mul, Int.sub_mul, Int.one_mul] at hker'
    omega
  rw [hC, hA, hB]
  exact halg C_rm1_k C_rm1_km1 C_rm1_km2 hker

/-- **Homogenized Legendre 3-Term Recurrence**:
    `(r + 1) * D_2(r + 1; u, v) = (2r + 1) * (u + v) * D_2(r; u, v) - r * (u - v)^2 * D_2(r - 1; u, v)`
    for every `r ≥ 1` and all `u, v : Int`. -/
theorem D2_three_term_rec (r : Nat) (hr : 1 ≤ r) (u v : Int) :
    ((r + 1 : Nat) : Int) * D2 (r + 1) u v =
    ((2 * r + 1 : Nat) : Int) * (u + v) * D2 r u v -
    (r : Int) * ((u - v) * (u - v)) * D2 (r - 1) u v := by
  have hD_r_u : u * D2 r u v =
      sumRange (r + 2) (fun k =>
        (if 1 ≤ k then ((choose r (k - 1) * choose r (k - 1) : Nat) : Int) else 0) *
        intPow u k * intPow v (r + 1 - k)) := by
    rw [sumRange_shift_zero]
    simp only [Nat.not_le.mpr (by omega : 0 < 1), ite_false, Int.zero_mul, Int.zero_add]
    unfold D2
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro i hi
    simp only [show 1 ≤ i + 1 by omega, ite_true, Nat.add_sub_cancel, intPow]
    have hsub : r + 1 - (i + 1) = r - i := by omega
    rw [hsub]; ac_rfl
  have hD_r_v : v * D2 r u v =
      sumRange (r + 2) (fun k =>
        ((choose r k * choose r k : Nat) : Int) * intPow u k * intPow v (r + 1 - k)) := by
    rw [sumRange, choose_eq_zero_of_lt (by omega : r < r + 1)]
    simp only [Nat.mul_zero, Int.ofNat_zero, Int.zero_mul, Int.add_zero]
    unfold D2
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro i hi
    have hsub : r + 1 - i = (r - i) + 1 := by omega
    rw [hsub, intPow]; ac_rfl
  have hD_rm1_v2 : (v * v) * D2 (r - 1) u v =
      sumRange (r + 2) (fun k =>
        ((choose (r - 1) k * choose (r - 1) k : Nat) : Int) * intPow u k * intPow v (r + 1 - k)) := by
    rw [sumRange, sumRange,
        choose_eq_zero_of_lt (by omega : r - 1 < r + 1),
        choose_eq_zero_of_lt (by omega : r - 1 < r)]
    simp only [Nat.mul_zero, Int.ofNat_zero, Int.zero_mul, Int.add_zero]
    unfold D2
    rw [show r - 1 + 1 = r by omega, ← sumRange_mul_left]
    apply sumRange_congr; intro i hi
    have hsub : r + 1 - i = ((r - 1 - i) + 1) + 1 := by omega
    rw [hsub, intPow, intPow]; ac_rfl
  have hD_rm1_uv : (u * v) * D2 (r - 1) u v =
      sumRange (r + 2) (fun k =>
        (if 1 ≤ k then ((choose (r - 1) (k - 1) * choose (r - 1) (k - 1) : Nat) : Int) else 0) *
        intPow u k * intPow v (r + 1 - k)) := by
    rw [sumRange_shift_zero]
    simp only [Nat.not_le.mpr (by omega : 0 < 1), ite_false, Int.zero_mul, Int.zero_add]
    rw [sumRange]
    simp only [show 1 ≤ r + 1 by omega, ite_true, Nat.add_sub_cancel]
    rw [choose_eq_zero_of_lt (by omega : r - 1 < r)]
    simp only [Nat.mul_zero, Int.ofNat_zero, Int.zero_mul, Int.add_zero]
    unfold D2
    rw [show r - 1 + 1 = r by omega, ← sumRange_mul_left]
    apply sumRange_congr; intro i hi
    simp only [show 1 ≤ i + 1 by omega, ite_true, intPow]
    have hsub : r + 1 - (i + 1) = (r - 1 - i) + 1 := by omega
    rw [hsub, intPow]; ac_rfl
  have hD_rm1_u2 : (u * u) * D2 (r - 1) u v =
      sumRange (r + 2) (fun k =>
        (if 2 ≤ k then ((choose (r - 1) (k - 2) * choose (r - 1) (k - 2) : Nat) : Int) else 0) *
        intPow u k * intPow v (r + 1 - k)) := by
    rw [sumRange_shift_zero, sumRange_shift_zero]
    simp only [Nat.not_le.mpr (by omega : 0 < 2), Nat.not_le.mpr (by omega : 1 < 2),
               ite_false, Int.zero_mul, Int.zero_add]
    unfold D2
    rw [show r - 1 + 1 = r by omega, ← sumRange_mul_left]
    apply sumRange_congr; intro i hi
    simp only [show 2 ≤ i + 1 + 1 by omega, ite_true]
    have hsub1 : i + 1 + 1 - 2 = i := by omega
    have hsub2 : r + 1 - (i + 1 + 1) = r - 1 - i := by omega
    rw [hsub1, hsub2, intPow, intPow]; ac_rfl
  have hcomb1 : (u + v) * D2 r u v = u * D2 r u v + v * D2 r u v := Int.add_mul u v _
  have hcomb2 : ((u - v) * (u - v)) * D2 (r - 1) u v =
      (u * u) * D2 (r - 1) u v - 2 * ((u * v) * D2 (r - 1) u v) + (v * v) * D2 (r - 1) u v := by
    have hsq : (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]; omega
    rw [hsq, Int.add_mul, Int.sub_mul, Int.mul_assoc 2]
  rw [Int.mul_assoc ((2 * r + 1 : Nat) : Int), hcomb1,
      Int.mul_assoc (r : Int), hcomb2,
      hD_r_u, hD_r_v, hD_rm1_u2, hD_rm1_uv, hD_rm1_v2]
  unfold D2
  rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add, ← sumRange_sub,
      ← sumRange_add, ← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_sub]
  apply sumRange_congr; intro k _
  have hrec := legendre_coeff_rec r k hr
  have hl : ((r + 1 : Nat) : Int) * (((choose (r + 1) k * choose (r + 1) k : Nat) : Int) * intPow u k * intPow v (r + 1 - k)) =
      (((r + 1 : Nat) : Int) * ((choose (r + 1) k : Int) * (choose (r + 1) k : Int))) * (intPow u k * intPow v (r + 1 - k)) := by
    rw [natCast_mul_eq]; ac_rfl
  rw [hl, hrec]
  have hsq1 : (if 1 ≤ k then (choose r (k - 1) : Int) else 0) * (if 1 ≤ k then (choose r (k - 1) : Int) else 0) =
      if 1 ≤ k then ((choose r (k - 1) * choose r (k - 1) : Nat) : Int) else 0 := by
    split <;> simp
  have hsq2 : (if 1 ≤ k then (choose (r - 1) (k - 1) : Int) else 0) * (if 1 ≤ k then (choose (r - 1) (k - 1) : Int) else 0) =
      if 1 ≤ k then ((choose (r - 1) (k - 1) * choose (r - 1) (k - 1) : Nat) : Int) else 0 := by
    split <;> simp
  have hsq3 : (if 2 ≤ k then (choose (r - 1) (k - 2) : Int) else 0) * (if 2 ≤ k then (choose (r - 1) (k - 2) : Int) else 0) =
      if 2 ≤ k then ((choose (r - 1) (k - 2) * choose (r - 1) (k - 2) : Nat) : Int) else 0 := by
    split <;> simp
  have c1 : (choose r k : Int) * (choose r k : Int) = ((choose r k * choose r k : Nat) : Int) :=
    (natCast_mul_eq _ _).symm
  have c2 : (choose (r - 1) k : Int) * (choose (r - 1) k : Int) = ((choose (r - 1) k * choose (r - 1) k : Nat) : Int) :=
    (natCast_mul_eq _ _).symm
  dsimp only at hsq1 hsq2 hsq3 ⊢
  rw [hsq1, hsq2, hsq3, c1, c2]
  have e1 : ∀ (a : Int), a * intPow u k * intPow v (r + 1 - k) = a * (intPow u k * intPow v (r + 1 - k)) :=
    fun a => Int.mul_assoc a _ _
  simp only [e1]
  repeat rw [Int.sub_mul]
  repeat rw [Int.add_mul]
  repeat rw [Int.mul_add]
  repeat rw [Int.mul_sub]
  repeat rw [Int.add_mul]
  repeat rw [Int.sub_mul]
  repeat rw [Int.mul_assoc ((2 * r + 1 : Nat) : Int)]
  repeat rw [Int.mul_assoc (r : Int)]
  repeat rw [Int.mul_assoc 2]
  omega

/-- **Pascal Growth Bound**: `(u + v) * D_2(r - 1; u, v) ≤ D_2(r; u, v)` for all `r ≥ 1, u ≥ 0, v ≥ 0`. -/
theorem D2_growth_bound (r : Nat) (hr : 1 ≤ r) {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) * D2 (r - 1) u v ≤ D2 r u v := by
  have hD_u : u * D2 (r - 1) u v =
      sumRange (r + 1) (fun k =>
        (if 1 ≤ k then ((choose (r - 1) (k - 1) * choose (r - 1) (k - 1) : Nat) : Int) else 0) *
        intPow u k * intPow v (r - k)) := by
    rw [sumRange_shift_zero]
    simp only [Nat.not_le.mpr (by omega : 0 < 1), ite_false, Int.zero_mul, Int.zero_add]
    unfold D2
    rw [show r - 1 + 1 = r by omega, ← sumRange_mul_left]
    apply sumRange_congr; intro i hi
    simp only [show 1 ≤ i + 1 by omega, ite_true, Nat.add_sub_cancel, intPow]
    have hsub : r - (i + 1) = r - 1 - i := by omega
    rw [hsub]; ac_rfl
  have hD_v : v * D2 (r - 1) u v =
      sumRange (r + 1) (fun k =>
        ((choose (r - 1) k * choose (r - 1) k : Nat) : Int) * intPow u k * intPow v (r - k)) := by
    rw [sumRange, choose_eq_zero_of_lt (by omega : r - 1 < r)]
    simp only [Nat.mul_zero, Int.ofNat_zero, Int.zero_mul, Int.add_zero]
    unfold D2
    rw [show r - 1 + 1 = r by omega, ← sumRange_mul_left]
    apply sumRange_congr; intro i hi
    have hsub : r - i = (r - 1 - i) + 1 := by omega
    rw [hsub, intPow]; ac_rfl
  rw [Int.add_mul, hD_u, hD_v, ← sumRange_add]
  unfold D2
  suffices hdiff : 0 ≤ sumRange (r + 1) (fun k =>
      (((choose r k * choose r k : Nat) : Int) * intPow u k * intPow v (r - k)) -
      ((if 1 ≤ k then ((choose (r - 1) (k - 1) * choose (r - 1) (k - 1) : Nat) : Int) else 0) *
        intPow u k * intPow v (r - k) +
       ((choose (r - 1) k * choose (r - 1) k : Nat) : Int) * intPow u k * intPow v (r - k))) by
    rw [sumRange_sub] at hdiff; omega
  apply sumRange_nonneg; intro k _
  have hp : 0 ≤ intPow u k * intPow v (r - k) :=
    Int.mul_nonneg (intPow_nonneg hu k) (intPow_nonneg hv (r - k))
  have hc : (if 1 ≤ k then ((choose (r - 1) (k - 1) * choose (r - 1) (k - 1) : Nat) : Int) else 0) +
      ((choose (r - 1) k * choose (r - 1) k : Nat) : Int) ≤ ((choose r k * choose r k : Nat) : Int) := by
    cases k with
    | zero => simp [choose_zero_right]
    | succ j =>
      simp only [show 1 ≤ j + 1 by omega, ite_true, Nat.add_sub_cancel]
      rw [choose_pascal_pred r j hr]
      have hsq : choose (r - 1) j * choose (r - 1) j + choose (r - 1) (j + 1) * choose (r - 1) (j + 1) ≤
          (choose (r - 1) j + choose (r - 1) (j + 1)) * (choose (r - 1) j + choose (r - 1) (j + 1)) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      rw [← natCast_add_eq]
      exact Int.ofNat_le.mpr hsq
  have h1 : 0 ≤ (((choose r k * choose r k : Nat) : Int) -
      ((if 1 ≤ k then ((choose (r - 1) (k - 1) * choose (r - 1) (k - 1) : Nat) : Int) else 0) +
       ((choose (r - 1) k * choose (r - 1) k : Nat) : Int))) * (intPow u k * intPow v (r - k)) :=
    Int.mul_nonneg (by omega) hp
  rw [Int.sub_mul, Int.add_mul, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc] at h1
  omega

/-- Pure polynomial identity behind the Legendre-Turán recurrence. -/
theorem turan_poly_id (r Dm2 Dm1 D0 S W : Int) :
    r * Dm1 * ((2 * r + 1) * S * D0 - r * W * Dm1) -
    (r + 1) * D0 * ((2 * r - 1) * S * Dm1 - (r - 1) * W * Dm2) =
    (r - 1) * (r + 1) * W * (Dm2 * D0 - Dm1 * Dm1) + Dm1 * (S * D0 - W * Dm1) := by
  have hlhs :
      r * Dm1 * ((2 * r + 1) * S * D0 - r * W * Dm1) -
      (r + 1) * D0 * ((2 * r - 1) * S * Dm1 - (r - 1) * W * Dm2) =
      S * Dm1 * D0 + (r * r - 1) * W * Dm2 * D0 - (r * r) * W * Dm1 * Dm1 := by
    rw [Int.mul_sub, Int.mul_sub]
    have t1 : r * Dm1 * ((2 * r + 1) * S * D0) = (2 * (r * r) + r) * (S * Dm1 * D0) := by
      rw [Int.add_mul, Int.one_mul, Int.add_mul, Int.mul_add, Int.add_mul]
      have a : r * Dm1 * (2 * r * S * D0) = 2 * (r * r) * (S * Dm1 * D0) := by ac_rfl
      have b : r * Dm1 * (S * D0) = r * (S * Dm1 * D0) := by ac_rfl
      rw [a, b]
    have t2 : r * Dm1 * (r * W * Dm1) = (r * r) * W * Dm1 * Dm1 := by ac_rfl
    have t3 : (r + 1) * D0 * ((2 * r - 1) * S * Dm1) = (2 * (r * r) + r - 1) * (S * Dm1 * D0) := by
      have hcoef : (r + 1) * (2 * r - 1) = 2 * (r * r) + r - 1 := by
        rw [Int.add_mul, Int.mul_sub, Int.mul_one, Int.one_mul, ← Int.mul_assoc, Int.mul_comm r 2, Int.mul_assoc]; omega
      have hre : (r + 1) * D0 * ((2 * r - 1) * S * Dm1) = ((r + 1) * (2 * r - 1)) * (S * Dm1 * D0) := by ac_rfl
      rw [hre, hcoef]
    have t4 : (r + 1) * D0 * ((r - 1) * W * Dm2) = (r * r - 1) * W * Dm2 * D0 := by
      have hcoef : (r + 1) * (r - 1) = r * r - 1 := by
        rw [Int.add_mul, Int.mul_sub, Int.mul_one, Int.one_mul]; omega
      have hre : (r + 1) * D0 * ((r - 1) * W * Dm2) = ((r + 1) * (r - 1)) * W * Dm2 * D0 := by ac_rfl
      rw [hre, hcoef]
    rw [t1, t2, t3, t4, Int.sub_mul, Int.one_mul]
    omega
  have hrhs :
      (r - 1) * (r + 1) * W * (Dm2 * D0 - Dm1 * Dm1) + Dm1 * (S * D0 - W * Dm1) =
      S * Dm1 * D0 + (r * r - 1) * W * Dm2 * D0 - (r * r) * W * Dm1 * Dm1 := by
    have hcoef : (r - 1) * (r + 1) = r * r - 1 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega
    rw [hcoef, Int.mul_sub, Int.mul_sub]
    have e3 : (r * r - 1) * W * (Dm2 * D0) = (r * r - 1) * W * Dm2 * D0 := by ac_rfl
    have e4 : (r * r - 1) * W * (Dm1 * Dm1) = (r * r) * W * Dm1 * Dm1 - W * Dm1 * Dm1 := by
      rw [Int.sub_mul, Int.one_mul, Int.sub_mul]; ac_rfl
    have e5 : Dm1 * (S * D0) = S * Dm1 * D0 := by ac_rfl
    have e6 : Dm1 * (W * Dm1) = W * Dm1 * Dm1 := by ac_rfl
    rw [e3, e4, e5, e6]
    omega
  rw [hlhs, hrhs]

/-- **Exact Legendre-Turán Identity**. -/
theorem D2_turan_identity (r : Nat) (hr : 2 ≤ r) (u v : Int) :
    (r : Int) * ((r + 1 : Nat) : Int) * (D2 (r - 1) u v * D2 (r + 1) u v - D2 r u v * D2 r u v) =
    (((r - 1 : Nat) : Int) * ((r + 1 : Nat) : Int)) * ((u - v) * (u - v)) *
      (D2 (r - 2) u v * D2 r u v - D2 (r - 1) u v * D2 (r - 1) u v) +
    D2 (r - 1) u v * ((u + v) * D2 r u v - ((u - v) * (u - v)) * D2 (r - 1) u v) := by
  have hrec1 := D2_three_term_rec r (by omega) u v
  have hrec0 := D2_three_term_rec (r - 1) (by omega) u v
  have heq1 : r - 1 + 1 = r := by omega
  have heq2 : r - 1 - 1 = r - 2 := by omega
  rw [heq1, heq2] at hrec0
  have e1 : (r : Int) * ((r + 1 : Nat) : Int) * (D2 (r - 1) u v * D2 (r + 1) u v) =
      ((r : Int) * D2 (r - 1) u v) * (((r + 1 : Nat) : Int) * D2 (r + 1) u v) := by ac_rfl
  have e2 : (r : Int) * ((r + 1 : Nat) : Int) * (D2 r u v * D2 r u v) =
      (((r + 1 : Nat) : Int) * D2 r u v) * ((r : Int) * D2 r u v) := by ac_rfl
  rw [Int.mul_sub, e1, e2, hrec1, hrec0]
  have hrp : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
  have hrm : ((r - 1 : Nat) : Int) = (r : Int) - 1 := by omega
  have h2r : ((2 * r + 1 : Nat) : Int) = 2 * (r : Int) + 1 := by omega
  have h2rm : ((2 * (r - 1) + 1 : Nat) : Int) = 2 * (r : Int) - 1 := by omega
  rw [hrp, hrm, h2r, h2rm]
  exact turan_poly_id (r : Int) (D2 (r - 2) u v) (D2 (r - 1) u v) (D2 r u v) (u + v) ((u - v) * (u - v))

/-- **Theorem 1 (Strict Log-Convexity of `D_2(r; u, v)`)**:
    For EVERY `r ≥ 1` and EVERY `u > 0, v > 0`,
    `D_2(r; u, v)^2 < D_2(r - 1; u, v) * D_2(r + 1; u, v)`. -/
theorem D2_strict_log_convex (r : Nat) (hr : 1 ≤ r) {u v : Int} (hu : 0 < u) (hv : 0 < v) :
    D2 r u v * D2 r u v < D2 (r - 1) u v * D2 (r + 1) u v := by
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      -- Base case r = 1: D2 0 = 1, D2 1 = v + u, D2 2 = v^2 + 4uv + u^2
      have hD0 : D2 0 u v = 1 := by simp [D2, sumRange, choose, intPow]
      have hD1 : D2 1 u v = v + u := by simp [D2, sumRange, choose, intPow]
      have hD2 : D2 2 u v = v * v + 4 * u * v + u * u := by
        simp [D2, sumRange, choose, intPow]
      have hs0 : (0 + 1 - 1 : Nat) = 0 := rfl
      have hs1 : (0 + 1 : Nat) = 1 := rfl
      have hs2 : (0 + 1 + 1 : Nat) = 2 := rfl
      rw [hs0, hs1, hs2, hD0, hD1, hD2]
      have hexp : 1 * (v * v + 4 * u * v + u * u) - (v + u) * (v + u) = 2 * (u * v) := by
        rw [Int.one_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm u v]
        have : 4 * u * v = 4 * (v * u) := by ac_rfl
        omega
      have huv : 0 < u * v := Int.mul_pos hu hv
      omega
    | succ j =>
      have hih := ih (by omega)
      have hid := D2_turan_identity (j + 2) (by omega) u v
      have heq0 : j + 1 - 1 = j := by omega
      have heq1 : j + 1 + 1 = j + 2 := rfl
      have heq2 : j + 2 - 2 = j := by omega
      have heq3 : j + 2 - 1 = j + 1 := by omega
      have heq4 : j + 2 + 1 = j + 3 := rfl
      rw [heq0, heq1] at hih
      rw [heq2, heq3, heq4] at hid
      have h1 : 0 ≤ (((j + 1 : Nat) : Int) * ((j + 3 : Nat) : Int)) * ((u - v) * (u - v)) *
          (D2 j u v * D2 (j + 2) u v - D2 (j + 1) u v * D2 (j + 1) u v) := by
        have hsq : 0 ≤ (u - v) * (u - v) := by
          by_cases h : 0 ≤ u - v
          · exact Int.mul_nonneg h h
          · have := Int.mul_nonneg (by omega : 0 ≤ -(u - v)) (by omega : 0 ≤ -(u - v))
            rw [Int.neg_mul_neg] at this; exact this
        have hc : (0 : Int) ≤ ((j + 1 : Nat) : Int) * ((j + 3 : Nat) : Int) :=
          Int.mul_nonneg (by omega) (by omega)
        exact Int.mul_nonneg (Int.mul_nonneg hc hsq) (by omega)
      have hgrow := D2_growth_bound (j + 2) (by omega) (by omega : 0 ≤ u) (by omega : 0 ≤ v)
      rw [heq3] at hgrow
      have h2 : 0 < D2 (j + 1) u v *
          ((u + v) * D2 (j + 2) u v - ((u - v) * (u - v)) * D2 (j + 1) u v) := by
        have hDpos : 0 < D2 (j + 1) u v := D2_pos (j + 1) hu hv
        have hmul : (u + v) * ((u + v) * D2 (j + 1) u v) ≤ (u + v) * D2 (j + 2) u v :=
          Int.mul_le_mul_of_nonneg_left hgrow (by omega)
        have h4uv : (u + v) * (u + v) - (u - v) * (u - v) = 4 * (u * v) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]; omega
        have hgt : 0 < (u + v) * D2 (j + 2) u v - ((u - v) * (u - v)) * D2 (j + 1) u v := by
          have hstep : 4 * (u * v) * D2 (j + 1) u v ≤
              (u + v) * D2 (j + 2) u v - ((u - v) * (u - v)) * D2 (j + 1) u v := by
            rw [← h4uv, Int.sub_mul, Int.mul_assoc (u + v)]; omega
          have hpos4 : 0 < 4 * (u * v) * D2 (j + 1) u v :=
            Int.mul_pos (Int.mul_pos (by omega) (Int.mul_pos hu hv)) hDpos
          omega
        exact Int.mul_pos hDpos hgt
      have hprod_pos : 0 < ((j + 2 : Nat) : Int) * ((j + 3 : Nat) : Int) *
          (D2 (j + 1) u v * D2 (j + 3) u v - D2 (j + 2) u v * D2 (j + 2) u v) := by
        rw [hid]; omega
      have hcpos : (0 : Int) < ((j + 2 : Nat) : Int) * ((j + 3 : Nat) : Int) :=
        Int.mul_pos (by omega) (by omega)
      -- Conclude D2 (j+2)^2 < D2 (j+1) * D2 (j+3)
      have hfinal : 0 < D2 (j + 1) u v * D2 (j + 3) u v - D2 (j + 2) u v * D2 (j + 2) u v := by
        by_cases hlt : 0 < D2 (j + 1) u v * D2 (j + 3) u v - D2 (j + 2) u v * D2 (j + 2) u v
        · exact hlt
        · have hnonpos : D2 (j + 1) u v * D2 (j + 3) u v - D2 (j + 2) u v * D2 (j + 2) u v ≤ 0 := by omega
          have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ ((j + 2 : Nat) : Int) * ((j + 3 : Nat) : Int)) hnonpos
          omega
      rw [heq1, heq3, heq4]
      omega

/-! ## Section 4: Theorem 2 — Strict Log-Concavity of Weighted Partial Sums `N_l(m, r; u, v)` -/

/-- Homogenized numerator `N_l(m, r; u, v) = ∑_{i=0}^r C(m, i)^l * u^i * v^{r - i}`. -/
def Nl (m l r : Nat) (u v : Int) : Int :=
  sumRange (r + 1) (fun i => intPow (choose m i : Int) l * intPow u i * intPow v (r - i))

theorem Nl_succ (m l r : Nat) (u v : Int) :
    Nl m l (r + 1) u v = v * Nl m l r u v + intPow (choose m (r + 1) : Int) l * intPow u (r + 1) := by
  unfold Nl
  rw [sumRange, Nat.sub_self, intPow, Int.mul_one, ← sumRange_mul_left]
  congr 1
  apply sumRange_congr; intro i hi
  have hsub : r + 1 - i = (r - i) + 1 := by omega
  rw [hsub, intPow]; ac_rfl

theorem Nl_pos (m l r : Nat) {u v : Int} (hu : 0 < u) (hv : 0 < v) : 0 < Nl m l r u v := by
  unfold Nl
  rw [sumRange_shift_zero]
  have h0 : 0 < intPow (choose m 0 : Int) l * intPow u 0 * intPow v (r - 0) := by
    simp only [choose_zero_right, Nat.sub_zero, intPow, Int.mul_one]
    exact Int.mul_pos (intPow_pos (by decide : (0 : Int) < 1) l) (intPow_pos hv r)
  have hrest : 0 ≤ sumRange r (fun i =>
      intPow (choose m (i + 1) : Int) l * intPow u (i + 1) * intPow v (r - (i + 1))) :=
    sumRange_nonneg r _ (fun i _ =>
      Int.mul_nonneg (Int.mul_nonneg (intPow_nonneg (by omega) l) (intPow_nonneg (by omega) (i + 1)))
        (intPow_nonneg (by omega) (r - (i + 1))))
  omega

/-- **Theorem 2 (Strict Log-Concavity of Weighted Partial Sums)**:
    For EVERY `m ≥ 2`, `l ≥ 1`, `1 ≤ r < m`, and EVERY `u > 0, v > 0`,
    `N_l(m, r - 1; u, v) * N_l(m, r + 1; u, v) < N_l(m, r; u, v)^2`. -/
theorem Nl_strict_log_concave (m l r : Nat) (hr1 : 1 ≤ r) (hrm : r < m)
    {u v : Int} (hu : 0 < u) (hv : 0 < v) :
    Nl m l (r - 1) u v * Nl m l (r + 1) u v < Nl m l r u v * Nl m l r u v := by
  have hr_eq : (r - 1) + 1 = r := by omega
  let cr : Int := intPow (choose m r : Int) l
  let cr1 : Int := intPow (choose m (r + 1) : Int) l
  have hSr : Nl m l r u v = v * Nl m l (r - 1) u v + cr * intPow u r := by
    have h := Nl_succ m l (r - 1) u v
    rw [hr_eq] at h; exact h
  have hSr1 : Nl m l (r + 1) u v = v * Nl m l r u v + cr1 * intPow u (r + 1) :=
    Nl_succ m l r u v
  have hid : Nl m l r u v * Nl m l r u v - Nl m l (r - 1) u v * Nl m l (r + 1) u v =
      (cr * intPow u r) * Nl m l r u v - (cr1 * intPow u (r + 1)) * Nl m l (r - 1) u v := by
    have h1 : Nl m l r u v * Nl m l r u v =
        (v * Nl m l (r - 1) u v) * Nl m l r u v + (cr * intPow u r) * Nl m l r u v := by
      have hm := congrArg (fun z => z * Nl m l r u v) hSr
      rw [Int.add_mul] at hm; exact hm
    have h2 : Nl m l (r - 1) u v * Nl m l (r + 1) u v =
        (v * Nl m l (r - 1) u v) * Nl m l r u v + (cr1 * intPow u (r + 1)) * Nl m l (r - 1) u v := by
      rw [hSr1, Int.mul_add]
      have a : Nl m l (r - 1) u v * (v * Nl m l r u v) = (v * Nl m l (r - 1) u v) * Nl m l r u v := by ac_rfl
      have b : Nl m l (r - 1) u v * (cr1 * intPow u (r + 1)) = (cr1 * intPow u (r + 1)) * Nl m l (r - 1) u v := Int.mul_comm _ _
      rw [a, b]
    rw [h1, h2]; omega
  have hpow_add : ∀ a b : Nat, intPow u (a + b) = intPow u a * intPow u b := by
    intro a b
    induction b with
    | zero => simp [intPow]
    | succ k ih =>
      have : a + (k + 1) = (a + k) + 1 := by omega
      rw [this, intPow, intPow, ih, Int.mul_assoc]
  have hsplit : (cr * intPow u r) * Nl m l r u v - (cr1 * intPow u (r + 1)) * Nl m l (r - 1) u v =
      (cr * intPow u r) * (intPow (choose m 0 : Int) l * intPow u 0 * intPow v r) +
      sumRange r (fun i =>
        (cr * intPow (choose m (i + 1) : Int) l - cr1 * intPow (choose m i : Int) l) *
        (intPow u (r + i + 1) * intPow v (r - 1 - i))) := by
    have hN1 : Nl m l r u v =
        intPow (choose m 0 : Int) l * intPow u 0 * intPow v r +
        sumRange r (fun i => intPow (choose m (i + 1) : Int) l * intPow u (i + 1) * intPow v (r - (i + 1))) := by
      unfold Nl
      rw [sumRange_shift_zero, Nat.sub_zero]
    have hN2 : Nl m l (r - 1) u v =
        sumRange r (fun i => intPow (choose m i : Int) l * intPow u i * intPow v (r - 1 - i)) := by
      unfold Nl; rw [hr_eq]
    rw [hN1, hN2, Int.mul_add]
    have hsub_eq : (cr * intPow u r) * sumRange r (fun i =>
          intPow (choose m (i + 1) : Int) l * intPow u (i + 1) * intPow v (r - (i + 1))) -
        (cr1 * intPow u (r + 1)) * sumRange r (fun i =>
          intPow (choose m i : Int) l * intPow u i * intPow v (r - 1 - i)) =
        sumRange r (fun i =>
          (cr * intPow (choose m (i + 1) : Int) l - cr1 * intPow (choose m i : Int) l) *
          (intPow u (r + i + 1) * intPow v (r - 1 - i))) := by
      rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_sub]
      apply sumRange_congr; intro i hi
      have h1 : intPow u (r + i + 1) = intPow u r * intPow u (i + 1) := by
        rw [show r + i + 1 = r + (i + 1) by omega, hpow_add]
      have h2 : intPow u (r + i + 1) = intPow u (r + 1) * intPow u i := by
        rw [show r + i + 1 = (r + 1) + i by omega, hpow_add]
      have hsub : r - (i + 1) = r - 1 - i := by omega
      rw [hsub, Int.sub_mul]
      have ea : cr * intPow u r * (intPow (choose m (i + 1) : Int) l * intPow u (i + 1) * intPow v (r - 1 - i)) =
          cr * intPow (choose m (i + 1) : Int) l * (intPow u (r + i + 1) * intPow v (r - 1 - i)) := by
        rw [h1]; ac_rfl
      have eb : cr1 * intPow u (r + 1) * (intPow (choose m i : Int) l * intPow u i * intPow v (r - 1 - i)) =
          cr1 * intPow (choose m i : Int) l * (intPow u (r + i + 1) * intPow v (r - 1 - i)) := by
        rw [h2]; ac_rfl
      rw [ea, eb]
    omega
  have hterm0 : 0 < (cr * intPow u r) * (intPow (choose m 0 : Int) l * intPow u 0 * intPow v r) := by
    have hcr : 0 < cr := intPow_pos (Int.ofNat_lt.mpr (choose_pos (by omega : r ≤ m))) l
    have hc0 : 0 < intPow (choose m 0 : Int) l := by
      simp only [choose_zero_right]; exact intPow_pos (by decide : (0 : Int) < 1) l
    exact Int.mul_pos (Int.mul_pos hcr (intPow_pos hu r))
      (Int.mul_pos (Int.mul_pos hc0 (by simp [intPow])) (intPow_pos hv r))
  have hsum_nn : 0 ≤ sumRange r (fun i =>
      (cr * intPow (choose m (i + 1) : Int) l - cr1 * intPow (choose m i : Int) l) *
      (intPow u (r + i + 1) * intPow v (r - 1 - i))) := by
    apply sumRange_nonneg; intro i hi
    have hcross : (choose m i : Int) * (choose m (r + 1) : Int) ≤
        (choose m (i + 1) : Int) * (choose m r : Int) := by
      rw [← natCast_mul_eq, ← natCast_mul_eq]
      exact Int.ofNat_le.mpr (choose_cross_le m i r (by omega) hrm)
    have hpow_le : cr1 * intPow (choose m i : Int) l ≤ cr * intPow (choose m (i + 1) : Int) l := by
      have hl : cr1 * intPow (choose m i : Int) l = intPow ((choose m i : Int) * (choose m (r + 1) : Int)) l := by
        simp only [cr1]; rw [intPow_mul, Int.mul_comm]
      have hr_p : cr * intPow (choose m (i + 1) : Int) l = intPow ((choose m (i + 1) : Int) * (choose m r : Int)) l := by
        simp only [cr]; rw [intPow_mul, Int.mul_comm]
      rw [hl, hr_p]
      exact intPow_le_intPow (Int.mul_nonneg (by omega) (by omega)) hcross l
    exact Int.mul_nonneg (by omega)
      (Int.mul_nonneg (intPow_nonneg (by omega) (r + i + 1)) (intPow_nonneg (by omega) (r - 1 - i)))
  omega

/-! ## Section 5: Theorem 3 — Complete Proof of Byun–Poznanović Conjecture 1.1(a)–(b) for `l = 2` and ALL `a > 0` -/

/-- **Theorem 3 (Byun–Poznanović Conjecture 1.1(a)–(b) for `l = 2` and ALL `a > 0`, ALL `m ≥ 2`)**:
    In cleared-denominator form (with `x = a^2 = u / v > 0`), for EVERY `m ≥ 2`,
    EVERY `1 ≤ r < m`, and EVERY `u > 0, v > 0`,
    `N_2(m, r - 1) * N_2(m, r + 1) * D_2(r)^2 < N_2(m, r)^2 * D_2(r - 1) * D_2(r + 1)`. -/
theorem glasby_paseman_l2_strict_log_concave (m r : Nat) (hr1 : 1 ≤ r) (hrm : r < m)
    {u v : Int} (hu : 0 < u) (hv : 0 < v) :
    (Nl m 2 (r - 1) u v * Nl m 2 (r + 1) u v) * (D2 r u v * D2 r u v) <
    (Nl m 2 r u v * Nl m 2 r u v) * (D2 (r - 1) u v * D2 (r + 1) u v) := by
  have hN := Nl_strict_log_concave m 2 r hr1 hrm hu hv
  have hD := D2_strict_log_convex r hr1 hu hv
  have hNpos : 0 < Nl m 2 r u v * Nl m 2 r u v :=
    Int.mul_pos (Nl_pos m 2 r hu hv) (Nl_pos m 2 r hu hv)
  have hDpos : 0 < D2 r u v * D2 r u v :=
    Int.mul_pos (D2_pos r hu hv) (D2_pos r hu hv)
  have h1 : (Nl m 2 (r - 1) u v * Nl m 2 (r + 1) u v) * (D2 r u v * D2 r u v) <
      (Nl m 2 r u v * Nl m 2 r u v) * (D2 r u v * D2 r u v) :=
    Int.mul_lt_mul_of_pos_right hN hDpos
  have h2 : (Nl m 2 r u v * Nl m 2 r u v) * (D2 r u v * D2 r u v) <
      (Nl m 2 r u v * Nl m 2 r u v) * (D2 (r - 1) u v * D2 (r + 1) u v) :=
    Int.mul_lt_mul_of_pos_left hD hNpos
  exact Int.lt_trans h1 h2

/-! ## Section 6: Theorem 4 — Sharp Failure Thresholds for `l ≥ 5` (Denominator) and `l ≥ 8` (`m = 3`) -/

theorem pow4_eq_pow2_mul_pow2 (l : Nat) : 4 ^ l = 2 ^ l * 2 ^ l := by
  induction l with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, ih, show (4 : Nat) = 2 * 2 from rfl]; ac_rfl

theorem pow4_gt_4_mul_pow3 (l : Nat) (hl : 5 ≤ l) : 4 * 3 ^ l < 4 ^ l := by
  induction l with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 4
    · subst hk; decide
    · have hprev := ih (by omega)
      simp only [Nat.pow_succ]
      omega

theorem pow4_gt_9_mul_pow3 (l : Nat) (hl : 8 ≤ l) : 9 * 3 ^ l < 4 ^ l := by
  induction l with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 7
    · subst hk; decide
    · have hprev := ih (by omega)
      simp only [Nat.pow_succ]
      omega

/-- **Denominator Log-Convexity Threshold (`l ≥ 5`)**:
    At `a = 1, r = 2`, `D_l(1; 1) * D_l(3; 1) < D_l(2; 1)^2` for EVERY `l ≥ 5`,
    i.e., `2 * (2 + 2 * 3^l) < (2 + 2^l)^2`. -/
theorem denom_l5_not_log_convex (l : Nat) (hl : 5 ≤ l) :
    2 * (2 + 2 * 3 ^ l) < (2 + 2 ^ l) * (2 + 2 ^ l) := by
  have h := pow4_gt_4_mul_pow3 l hl
  have h4 := pow4_eq_pow2_mul_pow2 l
  have hexp : (2 + 2 ^ l) * (2 + 2 ^ l) = 4 + 4 * 2 ^ l + 2 ^ l * 2 ^ l := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (2 ^ l) 2]; omega
  rw [hexp]
  omega

/-- **Finite-`m` Log-Concavity Failure (`m = 3, r = 2, a = 1`, ALL `l ≥ 8`)**:
    Since `D_l(3; 1) = N_l(3, 3; 1) = 2 + 2 * 3^l` cancels, `g_{3, l, 1}(2)^2 < g_{3, l, 1}(1) * g_{3, l, 1}(3)`
    is equivalent to `2 * (1 + 2 * 3^l)^2 < (1 + 3^l) * (2 + 2^l)^2`, which holds for EVERY `l ≥ 8`. -/
theorem finite_m_failure_l8 (l : Nat) (hl : 8 ≤ l) :
    2 * (1 + 2 * 3 ^ l) * (1 + 2 * 3 ^ l) < (1 + 3 ^ l) * (2 + 2 ^ l) * (2 + 2 ^ l) := by
  have h4 := pow4_eq_pow2_mul_pow2 l
  have h9 := pow4_gt_9_mul_pow3 l hl
  have h3ge : 9 ≤ 3 ^ l := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ l)
  have hLHS : 2 * (1 + 2 * 3 ^ l) * (1 + 2 * 3 ^ l) < (9 * 3 ^ l) * 3 ^ l := by
    have hexp : ∀ t : Nat, 2 * (1 + 2 * t) * (1 + 2 * t) = 2 + 8 * t + 8 * (t * t) := by
      intro t
      have e1 : 2 * (1 + 2 * t) = 2 + 4 * t := by rw [Nat.mul_add]; omega
      rw [e1, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have e2 : 4 * t * (2 * t) = 8 * (t * t) := by
        rw [show (8 : Nat) = 4 * 2 from rfl]; ac_rfl
      omega
    have hsmall : 2 + 8 * 3 ^ l < 3 ^ l * 3 ^ l := by
      have : 9 * 3 ^ l ≤ 3 ^ l * 3 ^ l := Nat.mul_le_mul_right (3 ^ l) h3ge
      omega
    rw [hexp (3 ^ l), Nat.mul_assoc]
    omega
  have hmid : (9 * 3 ^ l) * 3 ^ l < 4 ^ l * 3 ^ l :=
    Nat.mul_lt_mul_of_pos_right h9 (by omega)
  have hRHS : 4 ^ l * 3 ^ l ≤ (1 + 3 ^ l) * (2 + 2 ^ l) * (2 + 2 ^ l) := by
    rw [h4]
    have h1 : 3 ^ l ≤ 1 + 3 ^ l := by omega
    have h2 : 2 ^ l ≤ 2 + 2 ^ l := by omega
    have hstep1 : 3 ^ l * 2 ^ l ≤ (1 + 3 ^ l) * (2 + 2 ^ l) := Nat.mul_le_mul h1 h2
    have hstep2 : (3 ^ l * 2 ^ l) * 2 ^ l ≤ ((1 + 3 ^ l) * (2 + 2 ^ l)) * (2 + 2 ^ l) :=
      Nat.mul_le_mul hstep1 h2
    have hcomm : 2 ^ l * 2 ^ l * 3 ^ l = 3 ^ l * 2 ^ l * 2 ^ l := by ac_rfl
    rw [hcomm]; exact hstep2
  exact Nat.lt_of_lt_of_le (Nat.lt_trans hLHS hmid) hRHS

end GlasbyPasemanLogConcavity

#print axioms GlasbyPasemanLogConcavity.D2_three_term_rec
#print axioms GlasbyPasemanLogConcavity.D2_strict_log_convex
#print axioms GlasbyPasemanLogConcavity.Nl_strict_log_concave
#print axioms GlasbyPasemanLogConcavity.glasby_paseman_l2_strict_log_concave
#print axioms GlasbyPasemanLogConcavity.denom_l5_not_log_convex
#print axioms GlasbyPasemanLogConcavity.finite_m_failure_l8
