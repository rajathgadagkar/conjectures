/-
  Exact Moment-SOS Relaxation Value for the Cuspidal Disk Problem
  (Baldi & Kocvara, arXiv:2612.07255v1, Section 3.1, Problem 1)

  Author: Rajath Gadagkar
  Toolchain: Pure Lean 4 core (v4.36.0), zero Mathlib dependencies, zero sorry.

  Main formalized results:
  1. Chebyshev-type integer polynomial recurrences C_k(x), S_k(x) (representing
     cos((2k+1)theta)/cos(theta) and sin((2k+1)theta)/sin(theta) at x = sin^2(theta)).
  2. Exact Pell and cross identities for all k >= 0 and x : Int:
       (1 - x) * (C k x)^2 + x * (S k x)^2 = 1
       (1 - x) * C k x * C (k+1) x + x * S k x * S (k+1) x = 1 - 2 * x
  3. Exact polynomial representation (`List Int`) for C_poly k, S_poly k, R_poly m,
     and P_poly m, proving exact divisibility by 2 and by X, and exact degree bounds:
       (R_poly m).length <= m + 1   (deg <= m)
       (P_poly m).length <= m       (deg <= m - 1)
  4. Exact univariate SOS identity for all m >= 1 (relaxation order omega = m + 1 >= 2):
       (4 * m^2 - 1) * x + 1 = x^3 * (eval (P_poly m) x)^2 + (1 - x) * (eval (R_poly m) x)^2
  5. Exact 2D Putinar SOS certificate of order omega = m + 1 for
       min x  s.t.  x^3 - y^2 >= 0,  1 - x^2 - y^2 >= 0:
       2 * (4 * m^2 - 1) * x + 2
         = ((1 - x) * R_m(x))^2 + 2 * (y * P_m(x))^2 + (y * R_m(x))^2
           + 2 * (P_m(x))^2 * (x^3 - y^2) + (R_m(x))^2 * (1 - x^2 - y^2),
     yielding the exact lower bound f_omega >= -1 / ((2*omega - 3)*(2*omega - 1)).
  6. Exact sign change of R_m on (-1, 0) (R_m(0) = 1 > 0 and R_m(-1) < 0 for all m >= 1)
     and weighted Lagrange-Cauchy-Schwarz inequality over Int for nonnegative weights w_j >= 0:
       (sum_j w_j * a_j * b_j)^2 <= (sum_j w_j * a_j^2) * (sum_j w_j * b_j^2).
-/

namespace CuspMomentSOS

/-! ### 1. Integer polynomial arithmetic (`List Int`, low-degree first) -/

def eval : List Int → Int → Int
  | [], _ => 0
  | a :: rest, x => a + x * eval rest x

def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

def polySub : List Int → List Int → List Int
  | [], q => q.map (fun b => -b)
  | p, [] => p
  | a :: ps, b :: qs => (a - b) :: polySub ps qs

def polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: ps => (c * a) :: polyScale c ps

def polyMulX (p : List Int) : List Int := 0 :: p

def polyDiv2 : List Int → List Int
  | [] => []
  | a :: ps => (a / 2) :: polyDiv2 ps

def allEven : List Int → Prop
  | [] => True
  | a :: ps => a % 2 = 0 ∧ allEven ps

theorem eval_polyAdd (p q : List Int) (x : Int) :
    eval (polyAdd p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, eval]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd, eval]
    | cons b qs =>
      simp only [polyAdd, eval, ih qs]
      grind

theorem eval_map_neg (q : List Int) (x : Int) :
    eval (q.map (fun b => -b)) x = -eval q x := by
  induction q with
  | nil => simp [eval]
  | cons b qs ih =>
    simp only [List.map, eval, ih]
    grind

theorem eval_polySub (p q : List Int) (x : Int) :
    eval (polySub p q) x = eval p x - eval q x := by
  induction p generalizing q with
  | nil =>
    simp only [polySub, eval, eval_map_neg]
    grind
  | cons a ps ih =>
    cases q with
    | nil => simp [polySub, eval]
    | cons b qs =>
      simp only [polySub, eval, ih qs]
      grind

theorem eval_polyScale (c : Int) (p : List Int) (x : Int) :
    eval (polyScale c p) x = c * eval p x := by
  induction p with
  | nil => simp [polyScale, eval]
  | cons a ps ih =>
    simp only [polyScale, eval, ih]
    grind

theorem eval_polyMulX (p : List Int) (x : Int) :
    eval (polyMulX p) x = x * eval p x := by
  simp [polyMulX, eval]

theorem eval_polyDiv2 (p : List Int) (hp : allEven p) (x : Int) :
    2 * eval (polyDiv2 p) x = eval p x := by
  induction p with
  | nil => simp [polyDiv2, eval]
  | cons a ps ih =>
    rcases hp with ⟨ha, hps⟩
    simp only [polyDiv2, eval]
    have hdiv : 2 * (a / 2) = a := by omega
    have htail := ih hps
    grind

theorem length_polyAdd (p q : List Int) :
    (polyAdd p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b qs =>
      simp only [polyAdd, List.length]
      have := ih qs
      omega

theorem length_polySub (p q : List Int) :
    (polySub p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polySub]
  | cons a ps ih =>
    cases q with
    | nil => simp [polySub]
    | cons b qs =>
      simp only [polySub, List.length]
      have := ih qs
      omega

theorem length_polyScale (c : Int) (p : List Int) :
    (polyScale c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a ps ih => simp [polyScale, ih]

theorem length_polyDiv2 (p : List Int) :
    (polyDiv2 p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a ps ih => simp [polyDiv2, ih]

/-! ### 2. Chebyshev-type integer polynomials C_k(x), S_k(x) -/

/-- Step operator: `2 * (1 - 2x) * q(x) - p(x) = 2*q(x) - 4*x*q(x) - p(x)`. -/
def chebStep (q p : List Int) : List Int :=
  polySub (polySub (polyScale 2 q) (polyScale 4 (polyMulX q))) p

theorem eval_chebStep (q p : List Int) (x : Int) :
    eval (chebStep q p) x = 2 * (1 - 2 * x) * eval q x - eval p x := by
  simp only [chebStep, eval_polySub, eval_polyScale, eval_polyMulX]
  grind

theorem length_chebStep (q p : List Int) :
    (chebStep q p).length ≤ max (q.length + 1) p.length := by
  unfold chebStep
  have h1 := length_polySub (polySub (polyScale 2 q) (polyScale 4 (polyMulX q))) p
  have h2 := length_polySub (polyScale 2 q) (polyScale 4 (polyMulX q))
  have h3 := length_polyScale 2 q
  have h4 := length_polyScale 4 (polyMulX q)
  have h5 : (polyMulX q).length = q.length + 1 := rfl
  omega

def C_poly : Nat → List Int
  | 0 => [1]
  | 1 => [1, -4]
  | k + 2 => chebStep (C_poly (k + 1)) (C_poly k)

def S_poly : Nat → List Int
  | 0 => [1]
  | 1 => [3, -4]
  | k + 2 => chebStep (S_poly (k + 1)) (S_poly k)

def C (k : Nat) (x : Int) : Int := eval (C_poly k) x
def S (k : Nat) (x : Int) : Int := eval (S_poly k) x

theorem C_zero (x : Int) : C 0 x = 1 := by simp [C, C_poly, eval]
theorem C_one (x : Int) : C 1 x = 1 - 4 * x := by simp [C, C_poly, eval]; grind
theorem C_succ_succ (k : Nat) (x : Int) :
    C (k + 2) x = 2 * (1 - 2 * x) * C (k + 1) x - C k x := by
  simp [C, C_poly, eval_chebStep]

theorem S_zero (x : Int) : S 0 x = 1 := by simp [S, S_poly, eval]
theorem S_one (x : Int) : S 1 x = 3 - 4 * x := by simp [S, S_poly, eval]; grind
theorem S_succ_succ (k : Nat) (x : Int) :
    S (k + 2) x = 2 * (1 - 2 * x) * S (k + 1) x - S k x := by
  simp [S, S_poly, eval_chebStep]

theorem C_poly_length (k : Nat) : (C_poly k).length ≤ k + 1 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [C_poly]
    | 1 => simp [C_poly]
    | k + 2 =>
      simp only [C_poly]
      have hstep := length_chebStep (C_poly (k + 1)) (C_poly k)
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      omega

theorem S_poly_length (k : Nat) : (S_poly k).length ≤ k + 1 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [S_poly]
    | 1 => simp [S_poly]
    | k + 2 =>
      simp only [S_poly]
      have hstep := length_chebStep (S_poly (k + 1)) (S_poly k)
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      omega

/-! ### 3. Exact Pell and cross identities -/

theorem pell_and_cross_triple (k : Nat) (x : Int) :
    ((1 - x) * (C k x) ^ 2 + x * (S k x) ^ 2 = 1) ∧
    ((1 - x) * (C (k + 1) x) ^ 2 + x * (S (k + 1) x) ^ 2 = 1) ∧
    ((1 - x) * C k x * C (k + 1) x + x * S k x * S (k + 1) x = 1 - 2 * x) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [C_zero, S_zero]; grind
    · simp only [Nat.zero_add, C_one, S_one]; grind
    · simp only [Nat.zero_add, C_zero, C_one, S_zero, S_one]; grind
  | succ k ih =>
    rcases ih with ⟨h0, h1, hCross⟩
    have hC := C_succ_succ k x
    have hS := S_succ_succ k x
    refine ⟨h1, ?_, ?_⟩
    · rw [hC, hS]; grind
    · rw [hC, hS]; grind

theorem pell_identity (k : Nat) (x : Int) :
    (1 - x) * (C k x) ^ 2 + x * (S k x) ^ 2 = 1 :=
  (pell_and_cross_triple k x).1

theorem cross_identity (k : Nat) (x : Int) :
    (1 - x) * C k x * C (k + 1) x + x * S k x * S (k + 1) x = 1 - 2 * x :=
  (pell_and_cross_triple k x).2.2

/-! ### 4. Parity and divisibility by 2 and by X -/

def headOddTailEven : List Int → Prop
  | [] => False
  | a :: ps => a % 2 = 1 ∧ allEven ps

theorem allEven_polyAdd {p q : List Int} (hp : allEven p) (hq : allEven q) :
    allEven (polyAdd p q) := by
  induction p generalizing q with
  | nil => simpa [polyAdd] using hq
  | cons a ps ih =>
    cases q with
    | nil => simpa [polyAdd] using hp
    | cons b qs =>
      rcases hp with ⟨ha, hps⟩
      rcases hq with ⟨hb, hqs⟩
      exact ⟨by omega, ih hps hqs⟩

theorem allEven_map_neg {q : List Int} (hq : allEven q) :
    allEven (q.map (fun b => -b)) := by
  induction q with
  | nil => trivial
  | cons b qs ih =>
    rcases hq with ⟨hb, hqs⟩
    exact ⟨by simp only []; omega, ih hqs⟩

theorem allEven_polySub {p q : List Int} (hp : allEven p) (hq : allEven q) :
    allEven (polySub p q) := by
  induction p generalizing q with
  | nil => exact allEven_map_neg hq
  | cons a ps ih =>
    cases q with
    | nil => exact hp
    | cons b qs =>
      rcases hp with ⟨ha, hps⟩
      rcases hq with ⟨hb, hqs⟩
      exact ⟨by omega, ih hps hqs⟩

theorem allEven_polyScale_even {c : Int} (hc : c % 2 = 0) (p : List Int) :
    allEven (polyScale c p) := by
  induction p with
  | nil => trivial
  | cons a ps ih =>
    refine ⟨?_, ih⟩
    rw [Int.mul_emod, hc]; simp

theorem allEven_polyScale (c : Int) {p : List Int} (hp : allEven p) :
    allEven (polyScale c p) := by
  induction p with
  | nil => trivial
  | cons a ps ih =>
    rcases hp with ⟨ha, hps⟩
    refine ⟨?_, ih hps⟩
    rw [Int.mul_emod, ha]; simp

theorem headOddTailEven_chebStep {q p : List Int}
    (hp : headOddTailEven p) : headOddTailEven (chebStep q p) := by
  have he : allEven (polySub (polyScale 2 q) (polyScale 4 (polyMulX q))) :=
    allEven_polySub (allEven_polyScale_even (by omega) q)
      (allEven_polyScale_even (by omega) (polyMulX q))
  unfold chebStep
  cases h : polySub (polyScale 2 q) (polyScale 4 (polyMulX q)) with
  | nil =>
    cases p with
    | nil => cases hp
    | cons b ps =>
      rcases hp with ⟨hb, hps⟩
      exact ⟨by simp only []; omega, allEven_map_neg hps⟩
  | cons a as =>
    rw [h] at he
    rcases he with ⟨ha, has⟩
    cases p with
    | nil => cases hp
    | cons b ps =>
      rcases hp with ⟨hb, hps⟩
      exact ⟨by omega, allEven_polySub has hps⟩

theorem C_poly_parity (k : Nat) : headOddTailEven (C_poly k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => exact ⟨by omega, trivial⟩
    | 1 => exact ⟨by omega, ⟨by omega, trivial⟩⟩
    | k + 2 => exact headOddTailEven_chebStep (ih k (by omega))

theorem S_poly_parity (k : Nat) : headOddTailEven (S_poly k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => exact ⟨by omega, trivial⟩
    | 1 => exact ⟨by omega, ⟨by omega, trivial⟩⟩
    | k + 2 => exact headOddTailEven_chebStep (ih k (by omega))

theorem allEven_odd_diff {p q : List Int} {c1 c2 : Int}
    (hc1 : c1 % 2 = 1) (hc2 : c2 % 2 = 1)
    (hp : headOddTailEven p) (hq : headOddTailEven q) :
    allEven (polySub (polyScale c1 p) (polyScale c2 q)) := by
  cases p with
  | nil => cases hp
  | cons a ps =>
    cases q with
    | nil => cases hq
    | cons b qs =>
      rcases hp with ⟨ha, hps⟩
      rcases hq with ⟨hb, hqs⟩
      refine ⟨?_, allEven_polySub (allEven_polyScale c1 hps) (allEven_polyScale c2 hqs)⟩
      have h1 : (c1 * a) % 2 = 1 := by rw [Int.mul_emod, hc1, ha]; rfl
      have h2 : (c2 * b) % 2 = 1 := by rw [Int.mul_emod, hc2, hb]; rfl
      omega

theorem S_eval_zero (k : Nat) : S k 0 = 2 * (k : Int) + 1 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [S_zero]
    | 1 => simp [S_one]
    | k + 2 =>
      rw [S_succ_succ]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      omega

/-! ### 5. Exact integer polynomials R_poly m and P_poly m -/

def R_num (m : Nat) : List Int :=
  polySub (polyScale (2 * (m : Int) + 1) (C_poly (m - 1)))
          (polyScale (2 * (m : Int) - 1) (C_poly m))

def Q_num (m : Nat) : List Int :=
  polySub (polyScale (2 * (m : Int) + 1) (S_poly (m - 1)))
          (polyScale (2 * (m : Int) - 1) (S_poly m))

def R_poly (m : Nat) : List Int := polyDiv2 (R_num m)
def Q_poly (m : Nat) : List Int := polyDiv2 (Q_num m)
def P_poly (m : Nat) : List Int := (Q_poly m).tail

theorem R_num_allEven (m : Nat) : allEven (R_num m) :=
  allEven_odd_diff (by omega) (by omega) (C_poly_parity (m - 1)) (C_poly_parity m)

theorem Q_num_allEven (m : Nat) : allEven (Q_num m) :=
  allEven_odd_diff (by omega) (by omega) (S_poly_parity (m - 1)) (S_poly_parity m)

theorem R_poly_length (m : Nat) (hm : 1 ≤ m) : (R_poly m).length ≤ m + 1 := by
  unfold R_poly R_num
  rw [length_polyDiv2]
  have hsub := length_polySub (polyScale (2 * (m : Int) + 1) (C_poly (m - 1)))
                              (polyScale (2 * (m : Int) - 1) (C_poly m))
  rw [length_polyScale, length_polyScale] at hsub
  have hc1 := C_poly_length (m - 1)
  have hc2 := C_poly_length m
  omega

theorem P_poly_length (m : Nat) (hm : 1 ≤ m) : (P_poly m).length ≤ m := by
  unfold P_poly Q_poly Q_num
  have htail : (polyDiv2 (polySub (polyScale (2 * (m : Int) + 1) (S_poly (m - 1)))
                                  (polyScale (2 * (m : Int) - 1) (S_poly m)))).tail.length
             = (polyDiv2 (polySub (polyScale (2 * (m : Int) + 1) (S_poly (m - 1)))
                                  (polyScale (2 * (m : Int) - 1) (S_poly m)))).length - 1 := by
    simp [List.length_tail]
  rw [htail, length_polyDiv2]
  have hsub := length_polySub (polyScale (2 * (m : Int) + 1) (S_poly (m - 1)))
                              (polyScale (2 * (m : Int) - 1) (S_poly m))
  rw [length_polyScale, length_polyScale] at hsub
  have hs1 := S_poly_length (m - 1)
  have hs2 := S_poly_length m
  omega

theorem two_mul_eval_R (m : Nat) (x : Int) :
    2 * eval (R_poly m) x = (2 * (m : Int) + 1) * C (m - 1) x - (2 * (m : Int) - 1) * C m x := by
  unfold R_poly
  rw [eval_polyDiv2 (R_num m) (R_num_allEven m) x]
  simp [R_num, C, eval_polySub, eval_polyScale]

theorem two_mul_eval_Q (m : Nat) (x : Int) :
    2 * eval (Q_poly m) x = (2 * (m : Int) + 1) * S (m - 1) x - (2 * (m : Int) - 1) * S m x := by
  unfold Q_poly
  rw [eval_polyDiv2 (Q_num m) (Q_num_allEven m) x]
  simp [Q_num, S, eval_polySub, eval_polyScale]

theorem eval_Q_zero (m : Nat) (hm : 1 ≤ m) : eval (Q_poly m) 0 = 0 := by
  have h := two_mul_eval_Q m 0
  rw [S_eval_zero (m - 1), S_eval_zero m] at h
  have hsub : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
  rw [hsub] at h
  grind

theorem eval_Q_eq_x_mul_P (m : Nat) (hm : 1 ≤ m) (x : Int) :
    eval (Q_poly m) x = x * eval (P_poly m) x := by
  have h0 := eval_Q_zero m hm
  unfold P_poly
  cases hq : Q_poly m with
  | nil => simp [eval]
  | cons a rest =>
    rw [hq] at h0
    simp only [eval] at h0
    have ha : a = 0 := by omega
    simp [eval, ha]

/-! ### 6. Main univariate and 2D Putinar SOS theorems -/

/-- Exact univariate SOS identity for every m >= 1 (order omega = m + 1 >= 2):
      (4 m^2 - 1) x + 1 = x^3 P_m(x)^2 + (1 - x) R_m(x)^2. -/
theorem univariate_sos_identity (m : Nat) (hm : 1 ≤ m) (x : Int) :
    (4 * (m : Int) ^ 2 - 1) * x + 1 =
      x ^ 3 * (eval (P_poly m) x) ^ 2 + (1 - x) * (eval (R_poly m) x) ^ 2 := by
  have hm1 : (m - 1) + 1 = m := by omega
  have hP0 := pell_identity (m - 1) x
  have hP1 := pell_identity m x
  have hCr := cross_identity (m - 1) x
  rw [hm1] at hCr
  have hR := two_mul_eval_R m x
  have hQ := two_mul_eval_Q m x
  have hQP := eval_Q_eq_x_mul_P m hm x
  have h4 : 4 * ((1 - x) * (eval (R_poly m) x) ^ 2 + x * (eval (Q_poly m) x) ^ 2) =
      (2 * (m : Int) + 1) ^ 2 * ((1 - x) * (C (m - 1) x) ^ 2 + x * (S (m - 1) x) ^ 2)
      + (2 * (m : Int) - 1) ^ 2 * ((1 - x) * (C m x) ^ 2 + x * (S m x) ^ 2)
      - 2 * (4 * (m : Int) ^ 2 - 1) * ((1 - x) * C (m - 1) x * C m x + x * S (m - 1) x * S m x) := by
    have hstep : 4 * ((1 - x) * (eval (R_poly m) x) ^ 2 + x * (eval (Q_poly m) x) ^ 2) =
        (1 - x) * (2 * eval (R_poly m) x) ^ 2 + x * (2 * eval (Q_poly m) x) ^ 2 := by grind
    rw [hstep, hR, hQ]
    grind
  rw [hP0, hP1, hCr] at h4
  have hdiv : (1 - x) * (eval (R_poly m) x) ^ 2 + x * (eval (Q_poly m) x) ^ 2 =
      (4 * (m : Int) ^ 2 - 1) * x + 1 := by grind
  have hQsq : x * (eval (Q_poly m) x) ^ 2 = x ^ 3 * (eval (P_poly m) x) ^ 2 := by
    rw [hQP]; grind
  omega

/-- Exact 2D Putinar SOS certificate of order omega = m + 1 for Problem 1 of
    Baldi & Kocvara (arXiv:2612.07255v1, Section 3.1):
      min x  s.t.  x^3 - y^2 >= 0,  1 - x^2 - y^2 >= 0.
    Dividing by 2 * (4 m^2 - 1) = 2 * (2 omega - 3) * (2 omega - 1) yields
      x + 1 / ((2 omega - 3) * (2 omega - 1)) = sigma_0 + sigma_1 (x^3 - y^2) + sigma_2 (1 - x^2 - y^2)
    with deg(sigma_0) <= 2*omega, deg(sigma_1) <= 2*omega - 4, deg(sigma_2) <= 2*omega - 2. -/
theorem putinar_sos_certificate (m : Nat) (hm : 1 ≤ m) (x y : Int) :
    2 * (4 * (m : Int) ^ 2 - 1) * x + 2 =
      ((1 - x) * eval (R_poly m) x) ^ 2
        + 2 * (y * eval (P_poly m) x) ^ 2
        + (y * eval (R_poly m) x) ^ 2
        + 2 * (eval (P_poly m) x) ^ 2 * (x ^ 3 - y ^ 2)
        + (eval (R_poly m) x) ^ 2 * (1 - x ^ 2 - y ^ 2) := by
  have hu := univariate_sos_identity m hm x
  grind

/-! ### 7. Sign change of R_m on (-1, 0) and weighted Cauchy-Schwarz for the dual -/

theorem C_eval_zero (k : Nat) : C k 0 = 1 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [C_zero]
    | 1 => simp [C_one]
    | k + 2 =>
      rw [C_succ_succ]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      omega

theorem R_eval_zero (m : Nat) : eval (R_poly m) 0 = 1 := by
  have h := two_mul_eval_R m 0
  rw [C_eval_zero (m - 1), C_eval_zero m] at h
  omega

theorem C_neg_one_growth (k : Nat) : 1 ≤ C k (-1) ∧ 5 * C k (-1) ≤ C (k + 1) (-1) := by
  induction k with
  | zero =>
    simp only [C_zero, Nat.zero_add, C_one]
    omega
  | succ k ih =>
    rcases ih with ⟨hpos, hgrow⟩
    have hrec := C_succ_succ k (-1)
    refine ⟨by omega, ?_⟩
    grind

theorem R_eval_neg_one_neg (m : Nat) (hm : 1 ≤ m) : eval (R_poly m) (-1) < 0 := by
  have hm1 : (m - 1) + 1 = m := by omega
  have hR := two_mul_eval_R m (-1)
  have ⟨hpos, hgrow⟩ := C_neg_one_growth (m - 1)
  rw [hm1] at hgrow
  have hmul : (2 * (m : Int) - 1) * (5 * C (m - 1) (-1)) ≤ (2 * (m : Int) - 1) * C m (-1) :=
    Int.mul_le_mul_of_nonneg_left hgrow (by omega)
  have hlin : (2 * (m : Int) + 1) * C (m - 1) (-1) < (2 * (m : Int) - 1) * (5 * C (m - 1) (-1)) := by
    have hdiff : (2 * (m : Int) - 1) * (5 * C (m - 1) (-1)) - (2 * (m : Int) + 1) * C (m - 1) (-1)
        = (8 * (m : Int) - 6) * C (m - 1) (-1) := by grind
    have hpos_prod : 0 < (8 * (m : Int) - 6) * C (m - 1) (-1) :=
      Int.mul_pos (by omega) (by omega)
    omega
  omega

def wSumProd : List (Int × Int × Int) → Int
  | [] => 0
  | (w, a, b) :: rest => w * a * b + wSumProd rest

def wSumA2 : List (Int × Int × Int) → Int
  | [] => 0
  | (w, a, _) :: rest => w * a * a + wSumA2 rest

def wSumB2 : List (Int × Int × Int) → Int
  | [] => 0
  | (w, _, b) :: rest => w * b * b + wSumB2 rest

def allNonnegW : List (Int × Int × Int) → Prop
  | [] => True
  | (w, _, _) :: rest => 0 ≤ w ∧ allNonnegW rest

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  cases Int.le_total 0 z with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -z := by omega
    have heq : (-z) * (-z) = z * z := by grind
    rw [← heq]
    exact Int.mul_nonneg hn hn

private theorem cross_sum_nonneg (w a b : Int) (hw : 0 ≤ w)
    (rest : List (Int × Int × Int)) (hrest : allNonnegW rest) :
    0 ≤ w * a * a * wSumB2 rest + w * b * b * wSumA2 rest - 2 * w * a * b * wSumProd rest := by
  induction rest with
  | nil => simp [wSumA2, wSumB2, wSumProd]
  | cons y ys ih =>
    rcases y with ⟨w', a', b'⟩
    rcases hrest with ⟨hw', hys⟩
    have hrec := ih hys
    simp only [wSumA2, wSumB2, wSumProd]
    have hsq : 0 ≤ (w * w') * ((a * b' - b * a') * (a * b' - b * a')) :=
      Int.mul_nonneg (Int.mul_nonneg hw hw') (int_sq_nonneg (a * b' - b * a'))
    grind

/-- Exact weighted Lagrange-Cauchy-Schwarz inequality over `Int`:
      (sum_j w_j a_j b_j)^2 <= (sum_j w_j a_j^2) * (sum_j w_j b_j^2)
    whenever every weight w_j >= 0. -/
theorem weighted_cauchy_schwarz (xs : List (Int × Int × Int)) (hw : allNonnegW xs) :
    (wSumProd xs) ^ 2 ≤ (wSumA2 xs) * (wSumB2 xs) := by
  induction xs with
  | nil => simp [wSumProd, wSumA2, wSumB2]
  | cons x rest ih =>
    rcases x with ⟨w, a, b⟩
    rcases hw with ⟨hw0, hrest⟩
    have hIH := ih hrest
    have hcross := cross_sum_nonneg w a b hw0 rest hrest
    simp only [wSumProd, wSumA2, wSumB2]
    grind

#print axioms pell_identity
#print axioms cross_identity
#print axioms R_poly_length
#print axioms P_poly_length
#print axioms univariate_sos_identity
#print axioms putinar_sos_certificate
#print axioms R_eval_zero
#print axioms R_eval_neg_one_neg
#print axioms weighted_cauchy_schwarz

end CuspMomentSOS
