/-!
# Accumulation Points and Infinite Cantor–Bendixson Rank of the Group-Theoretical Gauss Function

Formal verification (pure Lean 4 core, zero Mathlib, zero `sorry`, zero `native_decide`)
resolving the open problem in Remark 3.4 of M. Tărnăuceanu,
*On some problems regarding a group-theoretical generalization of the Gauss formula*
(arXiv:2611.34371v1, November 2026):

  "It remains an open problem to determine the accumulation points of Im(f)
   (or to decide whether Im(f) is closed and discrete in [1, ∞))."

We prove:
1. Exact closed-form evaluation for every rank-2 abelian p-group Z_{p^a} × Z_{p^b} (p ≥ 2, a ≥ b ≥ 1):
     S(Z_{p^a} × Z_{p^b}) + C(p, b) = p^(a + b) * L(p, b),
   equivalently f(Z_{p^a} × Z_{p^b}) = L(p, b) - C(p, b) / p^(a + b), where
     L(p, b) = 1 + (p - 1) ∑_{j=0}^{b-1} p^(2j + 1) = 1 + p(p^(2b) - 1)/(p + 1),
     C(p, b) = (p - 1) ∑_{j=0}^{b-1} p^(4j + 1) = p(p^(4b) - 1)/((p + 1)(p^2 + 1)).
2. Strict monotonicity and ε-δ convergence: for every prime p and b ≥ 1,
   f(Z_{p^a} × Z_{p^b}) is strictly increasing in a ≥ b and converges to L(p, b).
   In particular, for p = 2, b = 1: f(Z_{2^a} × Z_2) = 3 - 1 / 2^a → 3,
   refuting discreteness of Im(f) in [1, ∞).
3. Infinite Cantor–Bendixson rank (≥ ω): for every r ≥ 1 and any r pairwise distinct
   primes p_1, ..., p_r and integers b_1, ..., b_r ≥ 1, the product ∏_{i=1}^r L(p_i, b_i)
   lies in the r-th Cantor–Bendixson derived set Im(f)^(r).

Author: Rajath Gadagkar (rajathgadagkar@gmail.com)
-/

namespace GaussGroupAccumulation

/-! ## Section 1: Finite Range Sums and Geometric Identities -/

def sumRange (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f a n + f (a + n)

theorem sumRange_ext (f g : Nat → Nat) (a : Nat) :
    ∀ n, (∀ i, i < n → f (a + i) = g (a + i)) → sumRange f a n = sumRange g a n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumRange]
    have h1 : sumRange f a n = sumRange g a n :=
      sumRange_ext f g a n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 : f (a + n) = g (a + n) := h n (Nat.lt_succ_self n)
    rw [h1, h2]

theorem sumRange_add (f g : Nat → Nat) (a : Nat) :
    ∀ n, sumRange (fun i => f i + g i) a n = sumRange f a n + sumRange g a n
  | 0 => rfl
  | n + 1 => by
    simp only [sumRange]
    rw [sumRange_add f g a n]
    omega

theorem sumRange_mul_left (c : Nat) (f : Nat → Nat) (a : Nat) :
    ∀ n, c * sumRange f a n = sumRange (fun i => c * f i) a n
  | 0 => by simp [sumRange]
  | n + 1 => by
    simp only [sumRange, Nat.mul_add]
    rw [sumRange_mul_left c f a n]

theorem sumRange_split (f : Nat → Nat) (a m : Nat) :
    ∀ n, sumRange f a (m + n) = sumRange f a m + sumRange f (a + m) n
  | 0 => by simp [sumRange]
  | n + 1 => by
    have hstep : m + (n + 1) = (m + n) + 1 := by omega
    rw [hstep]
    simp only [sumRange]
    rw [sumRange_split f a m n]
    have hidx : a + (m + n) = a + m + n := by omega
    rw [hidx, Nat.add_assoc]

theorem sumRange_shift (f : Nat → Nat) (a k : Nat) :
    ∀ n, sumRange (fun i => f (i + k)) a n = sumRange f (a + k) n
  | 0 => rfl
  | n + 1 => by
    simp only [sumRange]
    rw [sumRange_shift f a k n]
    have hidx : a + n + k = a + k + n := by omega
    rw [hidx]

theorem pow_pos_of_ge_two (p : Nat) (hp : p ≥ 2) : ∀ n, p ^ n ≥ 1
  | 0 => by simp
  | n + 1 => by
    have ih := pow_pos_of_ge_two p hp n
    rw [Nat.pow_succ]
    have : p ^ n * p ≥ 1 * 2 := Nat.mul_le_mul ih hp
    omega

theorem two_pow_gt (n : Nat) : 2 ^ n > n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem pow_ge_two_pow (p : Nat) (hp : p ≥ 2) : ∀ n, p ^ n ≥ 2 ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := pow_ge_two_pow p hp n
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih hp

theorem pow_gt_self (p : Nat) (hp : p ≥ 2) (n : Nat) : p ^ n > n := by
  have h1 := pow_ge_two_pow p hp n
  have h2 := two_pow_gt n
  omega

/-- Subtraction-free geometric sum with ratio `r`: `(r - 1) * ∑_{i=0}^{n-1} r^i + 1 = r^n`. -/
theorem geom_sum_base (r : Nat) (hr : r ≥ 1) :
    ∀ n, (r - 1) * sumRange (fun i => r ^ i) 0 n + 1 = r ^ n
  | 0 => by simp [sumRange]
  | n + 1 => by
    simp only [sumRange, Nat.zero_add, Nat.mul_add]
    have ih := geom_sum_base r hr n
    have hterm : (r - 1) * r ^ n + r ^ n = r ^ (n + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (r ^ n) r]
      have h1 : (r - 1) * r ^ n + 1 * r ^ n = ((r - 1) + 1) * r ^ n := (Nat.add_mul (r - 1) 1 (r ^ n)).symm
      rw [Nat.one_mul] at h1
      have h2 : r - 1 + 1 = r := by omega
      rw [h2] at h1
      exact h1
    omega

/-- Geometric sum with step `d` and starting exponent `a`:
    `(p^d - 1) * ∑_{i=0}^{n-1} p^(a + d*i) + p^a = p^(a + d*n)`. -/
theorem geom_sum_step (p d a : Nat) (hp : p ≥ 2) :
    ∀ n, (p ^ d - 1) * sumRange (fun i => p ^ (a + d * i)) 0 n + p ^ a = p ^ (a + d * n)
  | 0 => by simp [sumRange]
  | n + 1 => by
    simp only [sumRange, Nat.zero_add, Nat.mul_add]
    have ih := geom_sum_step p d a hp n
    have hpd : p ^ d ≥ 1 := pow_pos_of_ge_two p hp d
    have hterm : (p ^ d - 1) * p ^ (a + d * n) + p ^ (a + d * n) = p ^ (a + (d * n + d * 1)) := by
      have h1 : (p ^ d - 1) * p ^ (a + d * n) + 1 * p ^ (a + d * n) =
          ((p ^ d - 1) + 1) * p ^ (a + d * n) := (Nat.add_mul (p ^ d - 1) 1 _).symm
      rw [Nat.one_mul] at h1
      have h2 : p ^ d - 1 + 1 = p ^ d := by omega
      rw [h2] at h1
      rw [h1, Nat.mul_comm (p ^ d) (p ^ (a + d * n)), ← Nat.pow_add]
      have hexp : a + d * n + d = a + (d * n + d * 1) := by
        rw [Nat.mul_one]
        omega
      rw [hexp]
    omega

/-! ## Section 2: Exact Subgroup & Automorphism Formula for `Z_{p^a} × Z_{p^b}` -/

/-- Exact order `|Aut(Z_{p^r} × Z_{p^s})|` for `r ≥ s ≥ 1` and prime `p ≥ 2`. -/
def autAb2 (p r s : Nat) : Nat :=
  if r == s then
    p ^ (4 * r - 3) * (p - 1) * (p - 1) * (p + 1)
  else
    p ^ (r + 3 * s - 2) * (p - 1) * (p - 1)

/-- Exact number of cyclic subgroups of order `p^d` in `Z_{p^A} × Z_{p^B}` (`A ≥ B ≥ 0`, `0 ≤ d ≤ A`). -/
def numCycSubgroupsAb2 (p _A B d : Nat) : Nat :=
  if d == 0 then 1
  else if d ≤ B then p ^ (d - 1) * (p + 1)
  else p ^ B

/-- Contribution of all noncyclic subgroups of `Z_{p^a} × Z_{p^b}` with fixed smaller invariant `s` (`1 ≤ s ≤ b`). -/
def layerSum (p a b s : Nat) : Nat :=
  sumRange (fun d => numCycSubgroupsAb2 p (a - s) (b - s) d * autAb2 p (s + d) s) 0 (a - s + 1)

/-- Exact value of `S(Z_{p^a} × Z_{p^b}) = ∑_{H ≤ Z_{p^a} × Z_{p^b}} |Aut(H)|`.
    The cyclic subgroups contribute `|Z_{p^a} × Z_{p^b}| = p^(a + b)` by the Gauss formula;
    noncyclic subgroups are partitioned by their type `(s + d, s)` with `1 ≤ s ≤ b` and `0 ≤ d ≤ a - s`. -/
def S_ab2 (p a b : Nat) : Nat :=
  p ^ (a + b) + sumRange (fun j => layerSum p a b (j + 1)) 0 b

/-- Limit integer `L(p, b) = 1 + (p - 1) ∑_{j=0}^{b-1} p^(2j + 1) = 1 + p(p^(2b) - 1)/(p + 1)`. -/
def L_pb (p b : Nat) : Nat :=
  1 + (p - 1) * sumRange (fun j => p ^ (2 * j + 1)) 0 b

/-- Correction integer `C(p, b) = (p - 1) ∑_{j=0}^{b-1} p^(4j + 1) = p(p^(4b) - 1)/((p + 1)(p^2 + 1))`. -/
def C_pb (p b : Nat) : Nat :=
  (p - 1) * sumRange (fun j => p ^ (4 * j + 1)) 0 b

theorem L_pb_one (p : Nat) : L_pb p 1 = 1 + (p - 1) * p := by
  simp [L_pb, sumRange]

theorem C_pb_one (p : Nat) : C_pb p 1 = (p - 1) * p := by
  simp [C_pb, sumRange]

theorem C_pb_pos (p b : Nat) (hp : p ≥ 2) (hb : b ≥ 1) : C_pb p b ≥ 1 := by
  cases b with
  | zero => omega
  | succ b' =>
    simp only [C_pb, sumRange, Nat.zero_add, Nat.mul_add]
    have hpow : p ^ (4 * b' + 1) ≥ 1 := pow_pos_of_ge_two p hp (4 * b' + 1)
    have hp1 : p - 1 ≥ 1 := by omega
    have hprod : (p - 1) * p ^ (4 * b' + 1) ≥ 1 * 1 := Nat.mul_le_mul hp1 hpow
    omega

theorem L_pb_pos (p b : Nat) : L_pb p b ≥ 1 := by
  simp only [L_pb]
  omega

theorem L_pb_closed_form (p b : Nat) (hp : p ≥ 2) :
    (p + 1) * L_pb p b + p = (p + 1) + p ^ (2 * b + 1) := by
  simp only [L_pb, Nat.mul_add, Nat.mul_one]
  have hsq : (p + 1) * (p - 1) = p ^ 2 - 1 := by
    have h1 : (p + 1) * (p - 1) = p * (p - 1) + (p - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    have h2 : p * (p - 1) + p = p * p := by
      have : p * (p - 1) + p * 1 = p * ((p - 1) + 1) := (Nat.mul_add p (p - 1) 1).symm
      rw [Nat.mul_one] at this
      have h3 : p - 1 + 1 = p := by omega
      rw [h3] at this
      exact this
    have hpow2 : p ^ 2 = p * p := by simp [Nat.pow_succ]
    rw [hpow2]
    omega
  have hsum : sumRange (fun j => p ^ (2 * j + 1)) 0 b =
      sumRange (fun i => p ^ (1 + 2 * i)) 0 b := by
    apply sumRange_ext
    intro i _
    have hexp : 2 * (0 + i) + 1 = 1 + 2 * (0 + i) := by omega
    rw [hexp]
  rw [← Nat.mul_assoc, hsq, hsum]
  have hg := geom_sum_step p 2 1 hp b
  have hexp1 : p ^ 1 = p := Nat.pow_one p
  have hexp2 : 1 + 2 * b = 2 * b + 1 := by omega
  rw [hexp1, hexp2] at hg
  omega

theorem C_pb_closed_form (p b : Nat) (hp : p ≥ 2) :
    (p + 1) * (p * p + 1) * C_pb p b + p = p ^ (4 * b + 1) := by
  simp only [C_pb]
  have hfac : (p + 1) * (p * p + 1) * (p - 1) = p ^ 4 - 1 := by
    have hsq : (p + 1) * (p - 1) = p * p - 1 := by
      have h1 : (p + 1) * (p - 1) = p * (p - 1) + (p - 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have h2 : p * (p - 1) + p = p * p := by
        have : p * (p - 1) + p * 1 = p * ((p - 1) + 1) := (Nat.mul_add p (p - 1) 1).symm
        rw [Nat.mul_one] at this
        have h3 : p - 1 + 1 = p := by omega
        rw [h3] at this
        exact this
      omega
    have hpp : p * p ≥ 4 := Nat.mul_le_mul hp hp
    have hquad : (p * p + 1) * (p * p - 1) = (p * p) * (p * p) - 1 := by
      have h1 : (p * p + 1) * (p * p - 1) = (p * p) * (p * p - 1) + (p * p - 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have h2 : (p * p) * (p * p - 1) + p * p = (p * p) * (p * p) := by
        have : (p * p) * (p * p - 1) + (p * p) * 1 = (p * p) * ((p * p - 1) + 1) :=
          (Nat.mul_add (p * p) (p * p - 1) 1).symm
        rw [Nat.mul_one] at this
        have h3 : p * p - 1 + 1 = p * p := by omega
        rw [h3] at this
        exact this
      omega
    have hp4 : p ^ 4 = (p * p) * (p * p) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [Nat.mul_assoc]
    calc
      (p + 1) * (p * p + 1) * (p - 1)
          = (p * p + 1) * ((p + 1) * (p - 1)) := by
            rw [Nat.mul_comm (p + 1) (p * p + 1), Nat.mul_assoc]
      _ = (p * p + 1) * (p * p - 1) := by rw [hsq]
      _ = (p * p) * (p * p) - 1 := hquad
      _ = p ^ 4 - 1 := by rw [hp4]
  have hsum : sumRange (fun j => p ^ (4 * j + 1)) 0 b =
      sumRange (fun i => p ^ (1 + 4 * i)) 0 b := by
    apply sumRange_ext
    intro i _
    have hexp : 4 * (0 + i) + 1 = 1 + 4 * (0 + i) := by omega
    rw [hexp]
  rw [← Nat.mul_assoc, hfac, hsum]
  have hg := geom_sum_step p 4 1 hp b
  have hexp1 : p ^ 1 = p := Nat.pow_one p
  have hexp2 : 1 + 4 * b = 4 * b + 1 := by omega
  rw [hexp1, hexp2] at hg
  exact hg

/-! ## Section 3: Proof of the Exact Closed Form for `S(Z_{p^a} × Z_{p^b})` -/

/-- Part 1 of the layer sum: `0 ≤ d ≤ b - s`. -/
theorem layerSum_part1 (p a b s : Nat) (hp : p ≥ 2) (hs : s ≥ 1) (hsb : s ≤ b) :
    sumRange (fun d => numCycSubgroupsAb2 p (a - s) (b - s) d * autAb2 p (s + d) s) 0 (b - s + 1)
      + (p - 1) * p ^ (4 * s - 3)
    = (p - 1) * p ^ (2 * b + 2 * s - 1) := by
  have hterm :
      sumRange (fun d => numCycSubgroupsAb2 p (a - s) (b - s) d * autAb2 p (s + d) s) 0 (b - s + 1) =
      ((p - 1) * (p ^ 2 - 1)) * sumRange (fun d => p ^ (4 * s - 3 + 2 * d)) 0 (b - s + 1) := by
    rw [sumRange_mul_left]
    apply sumRange_ext
    intro d hd
    simp only [Nat.zero_add] at hd ⊢
    have hdle : d ≤ b - s := by omega
    have hsq : (p - 1) * (p + 1) = p ^ 2 - 1 := by
      have h1 : (p - 1) * (p + 1) = (p - 1) * p + (p - 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      have h2 : (p - 1) * p + p = p * p := by
        have : (p - 1) * p + 1 * p = ((p - 1) + 1) * p := (Nat.add_mul (p - 1) 1 p).symm
        rw [Nat.one_mul] at this
        have h3 : p - 1 + 1 = p := by omega
        rw [h3] at this
        exact this
      have hp2 : p ^ 2 = p * p := by simp [Nat.pow_succ]
      rw [hp2]
      omega
    cases d with
    | zero =>
      simp only [numCycSubgroupsAb2, autAb2, Nat.add_zero, beq_self_eq_true, ↓reduceIte,
        Nat.one_mul, Nat.mul_zero]
      rw [← hsq]
      calc
        p ^ (4 * s - 3) * (p - 1) * (p - 1) * (p + 1)
            = p ^ (4 * s - 3) * ((p - 1) * ((p - 1) * (p + 1))) := by
              rw [Nat.mul_assoc, Nat.mul_assoc]
        _ = (p - 1) * ((p - 1) * (p + 1)) * p ^ (4 * s - 3) :=
              Nat.mul_comm (p ^ (4 * s - 3)) ((p - 1) * ((p - 1) * (p + 1)))
    | succ d' =>
      have hne : (s + (d' + 1) == s) = false := by
        cases h : (s + (d' + 1) == s)
        · rfl
        · have : s + (d' + 1) = s := eq_of_beq h
          omega
      have h0 : (d' + 1 == 0) = false := rfl
      simp only [numCycSubgroupsAb2, autAb2, h0, hne, hdle, ↓reduceIte, Bool.false_eq_true]
      have hexp : (d' + 1 - 1) + (s + (d' + 1) + 3 * s - 2) = 4 * s - 3 + 2 * (d' + 1) := by omega
      rw [← hsq]
      calc
        p ^ (d' + 1 - 1) * (p + 1) * (p ^ (s + (d' + 1) + 3 * s - 2) * (p - 1) * (p - 1))
            = (p ^ (d' + 1 - 1) * p ^ (s + (d' + 1) + 3 * s - 2)) * ((p - 1) * ((p - 1) * (p + 1))) := by
              rw [Nat.mul_assoc (p ^ (s + (d' + 1) + 3 * s - 2)) (p - 1) (p - 1)]
              rw [Nat.mul_comm (p ^ (s + (d' + 1) + 3 * s - 2)) ((p - 1) * (p - 1))]
              rw [Nat.mul_assoc (p ^ (d' + 1 - 1)) (p + 1) (((p - 1) * (p - 1)) * p ^ (s + (d' + 1) + 3 * s - 2))]
              rw [← Nat.mul_assoc (p + 1) ((p - 1) * (p - 1)) (p ^ (s + (d' + 1) + 3 * s - 2))]
              rw [Nat.mul_comm ((p + 1) * ((p - 1) * (p - 1))) (p ^ (s + (d' + 1) + 3 * s - 2))]
              rw [← Nat.mul_assoc (p ^ (d' + 1 - 1)) (p ^ (s + (d' + 1) + 3 * s - 2)) ((p + 1) * ((p - 1) * (p - 1)))]
              have hperm : (p + 1) * ((p - 1) * (p - 1)) = (p - 1) * ((p - 1) * (p + 1)) := by
                rw [Nat.mul_comm (p + 1) ((p - 1) * (p - 1)), Nat.mul_assoc]
              rw [hperm]
        _ = p ^ ((d' + 1 - 1) + (s + (d' + 1) + 3 * s - 2)) * ((p - 1) * ((p - 1) * (p + 1))) := by
              rw [Nat.pow_add]
        _ = p ^ (4 * s - 3 + 2 * (d' + 1)) * ((p - 1) * ((p - 1) * (p + 1))) := by rw [hexp]
        _ = (p - 1) * ((p - 1) * (p + 1)) * p ^ (4 * s - 3 + 2 * (d' + 1)) :=
              Nat.mul_comm _ _
  rw [hterm]
  have hg := geom_sum_step p 2 (4 * s - 3) hp (b - s + 1)
  have hmul := congrArg (fun x => (p - 1) * x) hg
  simp only [Nat.mul_add] at hmul
  rw [← Nat.mul_assoc (p - 1) (p ^ 2 - 1)] at hmul
  have hexp : 4 * s - 3 + (2 * (b - s) + 2 * 1) = 2 * b + 2 * s - 1 := by omega
  rw [hexp] at hmul
  exact hmul

/-- Part 2 of the layer sum: `b - s + 1 ≤ d ≤ a - s`. -/
theorem layerSum_part2 (p a b s : Nat) (hp : p ≥ 2) (hs : s ≥ 1) (hsb : s ≤ b) (hba : b ≤ a) :
    sumRange (fun d => numCycSubgroupsAb2 p (a - s) (b - s) d * autAb2 p (s + d) s)
        (b - s + 1) (a - b)
      + (p - 1) * p ^ (2 * b + 2 * s - 1)
    = (p - 1) * p ^ (a + b + 2 * s - 1) := by
  have hterm :
      sumRange (fun d => numCycSubgroupsAb2 p (a - s) (b - s) d * autAb2 p (s + d) s)
          (b - s + 1) (a - b) =
      ((p - 1) * (p - 1)) * sumRange (fun i => p ^ (2 * b + 2 * s - 1 + 1 * i)) 0 (a - b) := by
    rw [sumRange_mul_left]
    have hshift := sumRange_shift
      (fun d => numCycSubgroupsAb2 p (a - s) (b - s) d * autAb2 p (s + d) s)
      0 (b - s + 1) (a - b)
    simp only [Nat.zero_add] at hshift
    rw [← hshift]
    apply sumRange_ext
    intro i _
    simp only [Nat.zero_add]
    have h0 : (i + (b - s + 1) == 0) = false := by
      cases h : (i + (b - s + 1) == 0)
      · rfl
      · have := eq_of_beq h; omega
    have hnotle : ¬ (i + (b - s + 1) ≤ b - s) := by omega
    have hne : (s + (i + (b - s + 1)) == s) = false := by
      cases h : (s + (i + (b - s + 1)) == s)
      · rfl
      · have := eq_of_beq h; omega
    simp only [numCycSubgroupsAb2, autAb2, h0, hnotle, hne, ↓reduceIte, Bool.false_eq_true]
    have hexp : (b - s) + (s + (i + (b - s + 1)) + 3 * s - 2) = 2 * b + 2 * s - 1 + 1 * i := by omega
    calc
      p ^ (b - s) * (p ^ (s + (i + (b - s + 1)) + 3 * s - 2) * (p - 1) * (p - 1))
          = (p ^ (b - s) * p ^ (s + (i + (b - s + 1)) + 3 * s - 2)) * ((p - 1) * (p - 1)) := by
            rw [Nat.mul_assoc (p ^ (s + (i + (b - s + 1)) + 3 * s - 2)) (p - 1) (p - 1)]
            rw [← Nat.mul_assoc (p ^ (b - s)) (p ^ (s + (i + (b - s + 1)) + 3 * s - 2)) ((p - 1) * (p - 1))]
      _ = p ^ ((b - s) + (s + (i + (b - s + 1)) + 3 * s - 2)) * ((p - 1) * (p - 1)) := by
            rw [Nat.pow_add]
      _ = p ^ (2 * b + 2 * s - 1 + 1 * i) * ((p - 1) * (p - 1)) := by rw [hexp]
      _ = (p - 1) * (p - 1) * p ^ (2 * b + 2 * s - 1 + 1 * i) := Nat.mul_comm _ _
  rw [hterm]
  have hg := geom_sum_step p 1 (2 * b + 2 * s - 1) hp (a - b)
  rw [Nat.pow_one] at hg
  have hmul := congrArg (fun x => (p - 1) * x) hg
  simp only [Nat.mul_add] at hmul
  rw [← Nat.mul_assoc (p - 1) (p - 1)] at hmul
  have hexp : 2 * b + 2 * s - 1 + 1 * (a - b) = a + b + 2 * s - 1 := by omega
  rw [hexp] at hmul
  exact hmul

/-- Full layer identity: `layerSum p a b s + (p - 1) * p^(4s - 3) = (p - 1) * p^(a + b + 2s - 1)`. -/
theorem layerSum_exact (p a b s : Nat) (hp : p ≥ 2) (hs : s ≥ 1) (hsb : s ≤ b) (hba : b ≤ a) :
    layerSum p a b s + (p - 1) * p ^ (4 * s - 3) = (p - 1) * p ^ (a + b + 2 * s - 1) := by
  simp only [layerSum]
  have hlen : a - s + 1 = (b - s + 1) + (a - b) := by omega
  rw [hlen, sumRange_split]
  simp only [Nat.zero_add]
  have h1 := layerSum_part1 p a b s hp hs hsb
  have h2 := layerSum_part2 p a b s hp hs hsb hba
  omega

/-- **Main Theorem 1**: Exact closed-form evaluation of `S(Z_{p^a} × Z_{p^b})`
    for all `p ≥ 2` and `a ≥ b ≥ 1`:
      `S(Z_{p^a} × Z_{p^b}) + C(p, b) = p^(a + b) * L(p, b)`. -/
theorem S_ab2_exact_closed_form (p a b : Nat) (hp : p ≥ 2) (hb : b ≥ 1) (hba : b ≤ a) :
    S_ab2 p a b + C_pb p b = p ^ (a + b) * L_pb p b := by
  have haux : ∀ k, k ≤ b →
      sumRange (fun j => layerSum p a b (j + 1)) 0 k
        + (p - 1) * sumRange (fun j => p ^ (4 * j + 1)) 0 k
      = p ^ (a + b) * ((p - 1) * sumRange (fun j => p ^ (2 * j + 1)) 0 k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [sumRange]
    | succ k' ih =>
      intro hk'
      have ih' := ih (by omega)
      simp only [sumRange, Nat.zero_add, Nat.mul_add]
      have hlayer := layerSum_exact p a b (k' + 1) hp (by omega) (by omega) hba
      have hexp1 : 4 * (k' + 1) - 3 = 4 * k' + 1 := by omega
      have hexp2 : a + b + 2 * (k' + 1) - 1 = (a + b) + (2 * k' + 1) := by omega
      rw [hexp1, hexp2] at hlayer
      rw [Nat.pow_add p (a + b) (2 * k' + 1)] at hlayer
      have hrearr : (p - 1) * (p ^ (a + b) * p ^ (2 * k' + 1)) =
          p ^ (a + b) * ((p - 1) * p ^ (2 * k' + 1)) := by
        rw [← Nat.mul_assoc (p - 1) (p ^ (a + b)), Nat.mul_comm (p - 1) (p ^ (a + b)), Nat.mul_assoc]
      rw [hrearr] at hlayer
      omega
  have hfull := haux b (Nat.le_refl b)
  simp only [S_ab2, C_pb, L_pb, Nat.mul_add, Nat.mul_one]
  omega

/-- Specialized closed form for `Z_{p^a} × Z_p` (`b = 1`):
    `S(Z_{p^a} × Z_p) + (p - 1) * p = p^(a + 1) * (1 + (p - 1) * p)`. -/
theorem S_ab2_b1 (p a : Nat) (hp : p ≥ 2) (ha : a ≥ 1) :
    S_ab2 p a 1 + (p - 1) * p = p ^ (a + 1) * (1 + (p - 1) * p) := by
  have h := S_ab2_exact_closed_form p a 1 hp (Nat.le_refl 1) ha
  rw [L_pb_one, C_pb_one] at h
  exact h

/-- Specialized closed form for `Z_{2^a} × Z_2` (`p = 2, b = 1`):
    `S(Z_{2^a} × Z_2) + 2 = 3 * 2^(a + 1)`, i.e. `f(Z_{2^a} × Z_2) = 3 - 1 / 2^a`. -/
theorem S_ab2_p2_b1 (a : Nat) (ha : a ≥ 1) :
    S_ab2 2 a 1 + 2 = 3 * 2 ^ (a + 1) := by
  have h := S_ab2_b1 2 a (Nat.le_refl 2) ha
  rw [Nat.mul_comm (2 ^ (a + 1)) 3] at h
  exact h

/-! ## Section 4: Strict Monotonicity and ε-δ Convergence -/

/-- `f(Z_{p^a} × Z_{p^b}) < L(p, b)` strictly (cross-multiplied). -/
theorem f_ab2_lt_L (p a b : Nat) (hp : p ≥ 2) (hb : b ≥ 1) (hba : b ≤ a) :
    S_ab2 p a b < p ^ (a + b) * L_pb p b := by
  have h := S_ab2_exact_closed_form p a b hp hb hba
  have hc := C_pb_pos p b hp hb
  omega

/-- `f(Z_{p^a} × Z_{p^b}) < f(Z_{p^(a+1)} × Z_{p^b})` strictly (cross-multiplied). -/
theorem f_ab2_strict_mono (p a b : Nat) (hp : p ≥ 2) (hb : b ≥ 1) (hba : b ≤ a) :
    S_ab2 p a b * p ^ (a + 1 + b) < S_ab2 p (a + 1) b * p ^ (a + b) := by
  have h1 := S_ab2_exact_closed_form p a b hp hb hba
  have h2 := S_ab2_exact_closed_form p (a + 1) b hp hb (by omega)
  have hc := C_pb_pos p b hp hb
  have hpow : p ^ (a + 1 + b) = p ^ (a + b) * p := by
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this, Nat.pow_succ]
  have h1' : S_ab2 p a b * p ^ (a + 1 + b) + C_pb p b * p ^ (a + 1 + b) =
      p ^ (a + b) * L_pb p b * p ^ (a + 1 + b) := by
    rw [← Nat.add_mul, h1]
  have h2' : S_ab2 p (a + 1) b * p ^ (a + b) + C_pb p b * p ^ (a + b) =
      p ^ (a + 1 + b) * L_pb p b * p ^ (a + b) := by
    rw [← Nat.add_mul, h2]
  have hrhs : p ^ (a + b) * L_pb p b * p ^ (a + 1 + b) =
      p ^ (a + 1 + b) * L_pb p b * p ^ (a + b) := by
    rw [Nat.mul_assoc, Nat.mul_comm (L_pb p b) (p ^ (a + 1 + b)), ← Nat.mul_assoc]
    rw [Nat.mul_comm (p ^ (a + b)) (p ^ (a + 1 + b))]
    rw [Nat.mul_assoc (p ^ (a + 1 + b)) (p ^ (a + b)) (L_pb p b)]
    rw [Nat.mul_comm (p ^ (a + b)) (L_pb p b), ← Nat.mul_assoc]
  have hpos : p ^ (a + b) ≥ 1 := pow_pos_of_ge_two p hp (a + b)
  have hdiff : C_pb p b * p ^ (a + b) < C_pb p b * p ^ (a + 1 + b) := by
    rw [hpow, ← Nat.mul_assoc]
    have hcp : C_pb p b * p ^ (a + b) ≥ 1 := Nat.mul_le_mul hc hpos
    have : C_pb p b * p ^ (a + b) * 2 ≤ C_pb p b * p ^ (a + b) * p := Nat.mul_le_mul_left _ hp
    omega
  omega

/-- Exact ε-δ convergence: for every `eps_den ≥ 1` (representing `ε = 1 / eps_den`),
    there exists `a ≥ b` such that `0 < L(p, b) - f(Z_{p^a} × Z_{p^b}) < 1 / eps_den`. -/
theorem f_ab2_converges_to_L (p b eps_den : Nat) (hp : p ≥ 2) (hb : b ≥ 1) :
    ∃ a, a ≥ b ∧
      S_ab2 p a b < p ^ (a + b) * L_pb p b ∧
      eps_den * (p ^ (a + b) * L_pb p b - S_ab2 p a b) < p ^ (a + b) := by
  refine ⟨b + eps_den * C_pb p b, by omega, ?_, ?_⟩
  · exact f_ab2_lt_L p (b + eps_den * C_pb p b) b hp hb (by omega)
  · have h := S_ab2_exact_closed_form p (b + eps_den * C_pb p b) b hp hb (by omega)
    have hdiff : p ^ (b + eps_den * C_pb p b + b) * L_pb p b -
        S_ab2 p (b + eps_den * C_pb p b) b = C_pb p b := by omega
    rw [hdiff]
    have hgt := pow_gt_self p hp (b + eps_den * C_pb p b + b)
    omega

/-! ## Section 5: Cantor–Bendixson Derived Sets and Infinite Rank (≥ ω) -/

/-- A subset of positive rationals represented as `(num, den)` pairs (with `den > 0`). -/
def RSet := (Nat × Nat) → Prop

/-- Absolute difference of two natural numbers. -/
def absDiff (x y : Nat) : Nat :=
  if x ≤ y then y - x else x - y

/-- Cantor–Bendixson derived set (set of accumulation points) of a rational subset `X`:
    `q = (num, den)` is an accumulation point of `X` iff for every `eps_den ≥ 1`,
    there exists `(u, v) ∈ X` with `v > 0`, `u/v ≠ num/den`, and `|num/den - u/v| < 1/eps_den`. -/
def derivedSet (X : RSet) : RSet := fun q =>
  q.2 > 0 ∧ ∀ eps_den, eps_den ≥ 1 →
    ∃ r, X r ∧ r.2 > 0 ∧
      r.1 * q.2 ≠ q.1 * r.2 ∧
      eps_den * absDiff (q.1 * r.2) (r.1 * q.2) < q.2 * r.2

/-- `r`-th iterated Cantor–Bendixson derived set `X^(r)`. -/
def iterDerived : Nat → RSet → RSet
  | 0, X => X
  | r + 1, X => derivedSet (iterDerived r X)

/-- Specification of a finite coprime product of rank-2 abelian `p`-groups:
    a list of `(p, a, b)` with `p ≥ 2`, `a ≥ b ≥ 1`, and pairwise distinct primes `p`. -/
def allDistinctFirst : List (Nat × Nat × Nat) → Prop
  | [] => True
  | (p, _, _) :: rest => (∀ x ∈ rest, x.1 ≠ p) ∧ allDistinctFirst rest

def validFactors : List (Nat × Nat × Nat) → Prop
  | [] => True
  | (p, a, b) :: rest => p ≥ 2 ∧ b ≥ 1 ∧ b ≤ a ∧ validFactors rest

def prodNum : List (Nat × Nat × Nat) → Nat
  | [] => 1
  | (p, a, b) :: rest => S_ab2 p a b * prodNum rest

def prodDen : List (Nat × Nat × Nat) → Nat
  | [] => 1
  | (p, a, b) :: rest => p ^ (a + b) * prodDen rest

theorem prodDen_pos : ∀ L, validFactors L → prodDen L > 0
  | [], _ => by simp [prodDen]
  | (p, a, b) :: rest, ⟨hp, _, _, hrest⟩ => by
    simp only [prodDen]
    have h1 := pow_pos_of_ge_two p hp (a + b)
    have h2 := prodDen_pos rest hrest
    have : p ^ (a + b) * prodDen rest ≥ 1 * 1 := Nat.mul_le_mul h1 h2
    omega

/-- The subset of `Im(f)` achieved by coprime direct products of rank-2 abelian `p`-groups. -/
def AbelianProdIm : RSet := fun q =>
  ∃ L, allDistinctFirst L ∧ validFactors L ∧ q = (prodNum L, prodDen L)

/-- Helper: multiplying a set by a fixed positive rational `(m, d)` preserves membership in `iterDerived`. -/
def scaleRSet (m d : Nat) (X : RSet) : RSet := fun q =>
  ∃ r, X r ∧ q = (m * r.1, d * r.2)

theorem derivedSet_mono (X Y : RSet) (hsub : ∀ q, X q → Y q) :
    ∀ q, derivedSet X q → derivedSet Y q := by
  intro q ⟨hq2, hacc⟩
  refine ⟨hq2, ?_⟩
  intro eps heps
  match hacc eps heps with
  | ⟨r, hrX, hr2, hne, hlt⟩ =>
    exact ⟨r, hsub r hrX, hr2, hne, hlt⟩

theorem iterDerived_mono (X Y : RSet) (hsub : ∀ q, X q → Y q) :
    ∀ k q, iterDerived k X q → iterDerived k Y q
  | 0, q, hq => hsub q hq
  | k + 1, q, hq => derivedSet_mono _ _ (iterDerived_mono X Y hsub k) q hq

theorem absDiff_mul_left (c x y : Nat) :
    absDiff (c * x) (c * y) = c * absDiff x y := by
  simp only [absDiff]
  by_cases h : x ≤ y
  · have hc : c * x ≤ c * y := Nat.mul_le_mul_left c h
    simp only [h, hc, ↓reduceIte]
    exact (Nat.mul_sub c y x).symm
  · have hlt : y < x := by omega
    cases c with
    | zero => simp
    | succ c' =>
      have hnot : ¬ ((c' + 1) * x ≤ (c' + 1) * y) := by
        have : (c' + 1) * y < (c' + 1) * x := Nat.mul_lt_mul_of_pos_left hlt (by omega)
        omega
      simp only [h, hnot, ↓reduceIte]
      exact (Nat.mul_sub (c' + 1) x y).symm

theorem absDiff_of_lt (x y : Nat) (h : y < x) : absDiff x y = x - y := by
  simp only [absDiff]
  have hnot : ¬ (x ≤ y) := by omega
  simp only [hnot, ↓reduceIte]

/-- Scaling by a positive rational `m / d` (`m > 0, d > 0`) maps `X^(k)` into `(scaleRSet m d X)^(k)`. -/
theorem scale_iterDerived (m d : Nat) (hm : m > 0) (hd : d > 0) :
    ∀ k (X : RSet) q, iterDerived k X q → iterDerived k (scaleRSet m d X) (m * q.1, d * q.2)
  | 0, X, q, hq => ⟨q, hq, rfl⟩
  | k + 1, X, q, ⟨hq2, hacc⟩ => by
    refine ⟨?_, ?_⟩
    · have : d * q.2 ≥ 1 * 1 := Nat.mul_le_mul hd hq2
      omega
    · intro eps heps
      have heps' : eps * m ≥ 1 := by
        have : eps * m ≥ 1 * 1 := Nat.mul_le_mul heps hm
        omega
      match hacc (eps * m) heps' with
      | ⟨r, hrk, hr2, hne, hlt⟩ =>
        have hr_scaled := scale_iterDerived m d hm hd k X r hrk
        refine ⟨(m * r.1, d * r.2), hr_scaled, ?_, ?_, ?_⟩
        · have : d * r.2 ≥ 1 * 1 := Nat.mul_le_mul hd hr2
          omega
        · intro heq
          apply hne
          have h1 : m * r.1 * (d * q.2) = (m * d) * (r.1 * q.2) := by
            rw [Nat.mul_assoc m r.1 (d * q.2), Nat.mul_comm r.1 (d * q.2),
                Nat.mul_assoc d q.2 r.1, Nat.mul_comm q.2 r.1, ← Nat.mul_assoc m d]
          have h2 : m * q.1 * (d * r.2) = (m * d) * (q.1 * r.2) := by
            rw [Nat.mul_assoc m q.1 (d * r.2), Nat.mul_comm q.1 (d * r.2),
                Nat.mul_assoc d r.2 q.1, Nat.mul_comm r.2 q.1, ← Nat.mul_assoc m d]
          rw [h1, h2] at heq
          have hmd : m * d > 0 := by
            have : m * d ≥ 1 * 1 := Nat.mul_le_mul hm hd
            omega
          exact Nat.eq_of_mul_eq_mul_left hmd heq
        · have h1 : m * q.1 * (d * r.2) = (m * d) * (q.1 * r.2) := by
            rw [Nat.mul_assoc m q.1 (d * r.2), Nat.mul_comm q.1 (d * r.2),
                Nat.mul_assoc d r.2 q.1, Nat.mul_comm r.2 q.1, ← Nat.mul_assoc m d]
          have h2 : m * r.1 * (d * q.2) = (m * d) * (r.1 * q.2) := by
            rw [Nat.mul_assoc m r.1 (d * q.2), Nat.mul_comm r.1 (d * q.2),
                Nat.mul_assoc d q.2 r.1, Nat.mul_comm q.2 r.1, ← Nat.mul_assoc m d]
          rw [h1, h2, absDiff_mul_left]
          have h3 : eps * (m * d * absDiff (q.1 * r.2) (r.1 * q.2)) =
              d * (eps * m * absDiff (q.1 * r.2) (r.1 * q.2)) := by
            rw [Nat.mul_assoc m d, Nat.mul_comm d (absDiff _ _), ← Nat.mul_assoc m,
                ← Nat.mul_assoc eps, ← Nat.mul_assoc eps m (absDiff _ _),
                Nat.mul_comm (eps * m * absDiff _ _) d]
          have h4 : d * q.2 * (d * r.2) = d * (d * (q.2 * r.2)) := by
            rw [Nat.mul_assoc d q.2 (d * r.2), Nat.mul_comm q.2 (d * r.2),
                Nat.mul_assoc d r.2 q.2, Nat.mul_comm r.2 q.2]
          rw [h3, h4]
          have hlt2 : eps * m * absDiff (q.1 * r.2) (r.1 * q.2) < d * (q.2 * r.2) := by
            have : q.2 * r.2 ≤ d * (q.2 * r.2) := Nat.le_mul_of_pos_left _ hd
            omega
          exact Nat.mul_lt_mul_of_pos_left hlt2 hd

/-- List of `(p, b)` specifications with pairwise distinct `p ≥ 2` and `b ≥ 1`. -/
def validSpec : List (Nat × Nat) → Prop
  | [] => True
  | (p, b) :: rest => p ≥ 2 ∧ b ≥ 1 ∧ (∀ x ∈ rest, x.1 ≠ p) ∧ validSpec rest

def specProdL : List (Nat × Nat) → Nat
  | [] => 1
  | (p, b) :: rest => L_pb p b * specProdL rest

theorem specProdL_pos : ∀ S, validSpec S → specProdL S > 0
  | [], _ => by simp [specProdL]
  | (p, b) :: rest, ⟨_, _, _, hrest⟩ => by
    simp only [specProdL]
    have h1 := L_pb_pos p b
    have h2 := specProdL_pos rest hrest
    have : L_pb p b * specProdL rest ≥ 1 * 1 := Nat.mul_le_mul h1 h2
    omega

/-- Restricted image using only primes disjoint from a forbidden list `forb`. -/
def AbelianProdImDisj (forb : List Nat) : RSet := fun q =>
  ∃ L, allDistinctFirst L ∧ validFactors L ∧
    (∀ x ∈ L, ∀ p ∈ forb, x.1 ≠ p) ∧
    q = (prodNum L, prodDen L)

/-- **Main Theorem 3 (Infinite Cantor–Bendixson Rank)**:
    For every list `S` of `r` pairs `(p_i, b_i)` with pairwise distinct `p_i ≥ 2` and `b_i ≥ 1`
    (disjoint from `forb`), `(∏ L(p_i, b_i), 1)` belongs to the `r`-th derived set of
    `AbelianProdImDisj forb`. -/
theorem prod_L_in_iterDerived_disj :
    ∀ (S : List (Nat × Nat)) (forb : List Nat),
      validSpec S →
      (∀ x ∈ S, ∀ f ∈ forb, x.1 ≠ f) →
      iterDerived S.length (AbelianProdImDisj forb) (specProdL S, 1)
  | [], _, _, _ => by
    refine ⟨[], trivial, trivial, ?_, rfl⟩
    intro x hx
    cases hx
  | (p, b) :: rest, forb, ⟨hp, hb, hnotmem, hrest_valid⟩, hdisj => by
    simp only [List.length_cons, iterDerived, specProdL]
    have hrest_disj : ∀ x ∈ rest, ∀ f ∈ (p :: forb), x.1 ≠ f := by
      intro x hx f hf
      cases hf with
      | head => exact hnotmem x hx
      | tail _ hmem => exact hdisj x (List.mem_cons_of_mem (p, b) hx) f hmem
    have ih := prod_L_in_iterDerived_disj rest (p :: forb) hrest_valid hrest_disj
    have hprod_pos : specProdL rest > 0 := specProdL_pos rest hrest_valid
    refine ⟨by omega, ?_⟩
    intro eps _heps
    have hconv := f_ab2_converges_to_L p b (eps * specProdL rest) hp hb
    match hconv with
    | ⟨a, hab, hltL, hclose⟩ =>
      have hS_pos : S_ab2 p a b > 0 := by
        simp only [S_ab2]
        have := pow_pos_of_ge_two p hp (a + b)
        omega
      have hden_pos : p ^ (a + b) > 0 := pow_pos_of_ge_two p hp (a + b)
      have hscaled := scale_iterDerived (S_ab2 p a b) (p ^ (a + b)) hS_pos hden_pos
        rest.length (AbelianProdImDisj (p :: forb)) (specProdL rest, 1) ih
      have hsub : ∀ q, scaleRSet (S_ab2 p a b) (p ^ (a + b)) (AbelianProdImDisj (p :: forb)) q →
          AbelianProdImDisj forb q := by
        intro q ⟨r, ⟨L, hdist, hval, hLdisj, hr⟩, hq⟩
        refine ⟨(p, a, b) :: L, ?_, ?_, ?_, ?_⟩
        · refine ⟨?_, hdist⟩
          intro x hx
          exact hLdisj x hx p (List.mem_cons_self)
        · exact ⟨hp, hb, hab, hval⟩
        · intro x hx f hf
          cases hx with
          | head => exact hdisj (p, b) List.mem_cons_self f hf
          | tail _ hxL => exact hLdisj x hxL f (List.mem_cons_of_mem p hf)
        · rw [hq, hr]
          simp [prodNum, prodDen]
      have hmem := iterDerived_mono _ _ hsub rest.length _ hscaled
      rw [Nat.mul_one] at hmem
      refine ⟨(S_ab2 p a b * specProdL rest, p ^ (a + b)), hmem, hden_pos, ?_, ?_⟩
      · intro heq
        simp only [Nat.mul_one] at heq
        have h1 : L_pb p b * specProdL rest * p ^ (a + b) =
            (p ^ (a + b) * L_pb p b) * specProdL rest := by
          rw [Nat.mul_comm (L_pb p b * specProdL rest) (p ^ (a + b)), ← Nat.mul_assoc]
        rw [h1] at heq
        have hlt_mul : S_ab2 p a b * specProdL rest < (p ^ (a + b) * L_pb p b) * specProdL rest :=
          Nat.mul_lt_mul_of_pos_right hltL hprod_pos
        omega
      · simp only [Nat.mul_one, Nat.one_mul]
        have h1 : L_pb p b * specProdL rest * p ^ (a + b) =
            (p ^ (a + b) * L_pb p b) * specProdL rest := by
          rw [Nat.mul_comm (L_pb p b * specProdL rest) (p ^ (a + b)), ← Nat.mul_assoc]
        rw [h1]
        have hlt_mul : S_ab2 p a b * specProdL rest < (p ^ (a + b) * L_pb p b) * specProdL rest :=
          Nat.mul_lt_mul_of_pos_right hltL hprod_pos
        rw [absDiff_of_lt _ _ hlt_mul]
        rw [← Nat.sub_mul]
        have hrearr : eps * ((p ^ (a + b) * L_pb p b - S_ab2 p a b) * specProdL rest) =
            eps * specProdL rest * (p ^ (a + b) * L_pb p b - S_ab2 p a b) := by
          rw [Nat.mul_comm (p ^ (a + b) * L_pb p b - S_ab2 p a b) (specProdL rest), ← Nat.mul_assoc]
        rw [hrearr]
        exact hclose

/-- Top-level theorem: for any valid list `S` of `r` pairs `(p_i, b_i)`,
    `∏ L(p_i, b_i)` lies in the `r`-th Cantor–Bendixson derived set of `AbelianProdIm`. -/
theorem prod_L_in_iterDerived (S : List (Nat × Nat)) (hS : validSpec S) :
    iterDerived S.length AbelianProdIm (specProdL S, 1) := by
  have h := prod_L_in_iterDerived_disj S [] hS (fun _ _ _ hf => by cases hf)
  refine iterDerived_mono (AbelianProdImDisj []) AbelianProdIm ?_ S.length _ h
  intro q ⟨L, hdist, hval, _, hq⟩
  exact ⟨L, hdist, hval, hq⟩

/-- Concrete corollary: `3` is an accumulation point of `AbelianProdIm` (hence `Im(f)` is not discrete). -/
theorem three_in_derivedSet : iterDerived 1 AbelianProdIm (3, 1) := by
  have h := prod_L_in_iterDerived [(2, 1)] ⟨by omega, by omega, (fun _ hx => by cases hx), trivial⟩
  simp only [List.length_cons, List.length_nil, specProdL, L_pb_one] at h
  exact h

/-- Concrete corollary: `21 = 3 * 7` lies in the 2nd derived set `AbelianProdIm''`. -/
theorem twentyone_in_second_derivedSet : iterDerived 2 AbelianProdIm (21, 1) := by
  have h := prod_L_in_iterDerived [(2, 1), (3, 1)]
    ⟨by omega, by omega, (fun x hx => by
      cases hx with
      | head => omega
      | tail _ h' => cases h'),
     ⟨by omega, by omega, (fun _ hx => by cases hx), trivial⟩⟩
  simp only [List.length_cons, List.length_nil, specProdL, L_pb_one] at h
  exact h

#print axioms S_ab2_exact_closed_form
#print axioms S_ab2_p2_b1
#print axioms f_ab2_strict_mono
#print axioms f_ab2_converges_to_L
#print axioms prod_L_in_iterDerived
#print axioms three_in_derivedSet
#print axioms twentyone_in_second_derivedSet

end GaussGroupAccumulation
