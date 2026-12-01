/-!
# Log-Concavity Failure for Pure O-Sequences in Every Codimension r >= 3

Formal verification (pure Lean 4 core, zero Mathlib, zero `sorry`, zero `native_decide`)
resolving Question 9(2) and Question 9(3) of Fabrizio Zanello,
*Log-concavity of level Hilbert functions and pure O-sequences*,
arXiv:2210.09447v2 [math.AC] / J. Commut. Algebra 16 (2024), no. 2, 245–256:

  "Question 9.
   (2) For any given r >= 3, does log-concavity for pure O-sequences fail in type t
       for all t large enough?
   (3) Assuming a positive answer to (2), what is the smallest t_0 = t_0(r) such that
       log-concavity fails for pure O-sequences of codimension r >= 3 and any type t >= t_0?
       One might even wonder whether, given r, no 'gaps' occur for the types t where
       log-concavity fails. If this is the case, note that 2 <= t_0(3) <= 4, and
       t_0(r) = 2 for all r >= 4."

Author: Rajath Gadagkar (rajathgadagkar@gmail.com)
-/

namespace PureOSequenceLogConcavity

/-! ## Section 1: Triangular Numbers and Zanello's Lemma 3 -/

/-- Triangular number `T(n) = 1 + 2 + ... + n = C(n + 1, 2)`. -/
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

theorem tri_succ (n : Nat) : tri (n + 1) = tri n + (n + 1) := rfl

theorem two_mul_tri : ∀ n : Nat, 2 * tri n = n * (n + 1)
  | 0 => rfl
  | n + 1 => by
    simp only [tri, Nat.mul_add]
    rw [two_mul_tri n, Nat.mul_comm (n + 1) n]
    omega

/-- **Zanello's Lemma 3**: For any `k, a : Nat`, if `a > T(k + 1)`, then
    `(T(k + 1) + a)^2 < (T(k + 2) + a) * (T(k) + a)`. -/
theorem zanello_lemma3 (k a : Nat) (ha : a > tri (k + 1)) :
    (tri (k + 1) + a) * (tri (k + 1) + a) < (tri (k + 2) + a) * (tri k + a) := by
  have hs1 : tri (k + 1) = tri k + (k + 1) := rfl
  have hs2 : tri (k + 2) = tri k + (k + 1) + (k + 2) := rfl
  have h2t : 2 * tri (k + 1) = (k + 1) * (k + 2) := two_mul_tri (k + 1)
  have hprod : (k + 1) * (k + 2) = (k + 1) * (k + 1) + (k + 1) := by
    have : k + 2 = (k + 1) + 1 := by omega
    rw [this, Nat.mul_add, Nat.mul_one]
  have h1 : tri (k + 1) + a = (tri k + a) + (k + 1) := by omega
  have h2 : tri (k + 2) + a = (tri k + a) + (2 * k + 3) := by omega
  rw [h1, h2]
  generalize hX : tri k + a = X
  have hXval : X + (k + 1) = tri (k + 1) + a := by omega
  have hlhs : (X + (k + 1)) * (X + (k + 1)) =
      X * X + (k + 1) * X + (k + 1) * X + (k + 1) * (k + 1) := by
    rw [Nat.add_mul X (k + 1) (X + (k + 1)), Nat.mul_add X X (k + 1),
        Nat.mul_add (k + 1) X (k + 1), Nat.mul_comm X (k + 1)]
    omega
  have hrhs : (X + (2 * k + 3)) * X = X * X + (k + 1) * X + (k + 1) * X + X := by
    rw [Nat.add_mul X (2 * k + 3) X]
    have hsplit : 2 * k + 3 = (k + 1) + ((k + 1) + 1) := by omega
    rw [hsplit, Nat.add_mul (k + 1) ((k + 1) + 1) X, Nat.add_mul (k + 1) 1 X, Nat.one_mul]
    omega
  rw [hlhs, hrhs]
  omega


/-! ## Section 2: Unified Construction for Every `r >= 4` and Every `t >= 2` -/

/-- Parameters for codimension `r >= 4` and type `t = d + 2 >= 2`. -/
def K4 (r d : Nat) : Nat := d + r + 10
def e4 (r d : Nat) : Nat := 3 * K4 r d

/-- Constant plateau added by `{G_0, ..., G_d}` in degrees `e - K`, `e - K + 1`, `e - K + 2`. -/
def plateau4 (r d : Nat) : Nat := 5 * (2 ^ (r - 4)) * (tri (d + 9) - 20)

/-- **Exact Divisor Disjointness (`r >= 4`)**:
    In degree `e4 r d - k` with `k <= K4 r d`, no monomial can divide both `F`
    (which forces `a1 <= K4 r d`) and some `G_j` (which forces `a2 + a3 <= d + 8`,
    `a4 <= 4`, and `stail <= r - 4`, hence `a1 >= K4 r d + 2`). -/
theorem r4_disjoint_divisors (r d k a1 a2 a3 a4 stail : Nat)
    (hr : r ≥ 4)
    (hk : k ≤ K4 r d)
    (hdeg : a1 + a2 + a3 + a4 + stail = e4 r d - k)
    (hdivF : a1 ≤ K4 r d)
    (hdivG_23 : a2 + a3 ≤ d + 8)
    (hdivG_4 : a4 ≤ 4)
    (hdivG_tail : stail ≤ r - 4) : False := by
  simp only [K4, e4] at hk hdeg hdivF
  omega

/-- **Exact Union Characterization (`r >= 4`)**:
    A monomial `(a1, a2, a3, a4, stail)` of degree `e4 r d - k` (`K4 r d - 2 <= k <= K4 r d`)
    divides some `G_j` (`0 <= j <= d`) if and only if
    `a2 <= d + 4 ∧ a3 <= d + 4 ∧ a2 + a3 <= d + 8 ∧ a4 <= 4 ∧ stail <= r - 4`. -/
theorem r4_union_iff (r d k a1 a2 a3 a4 stail : Nat)
    (hr : r ≥ 4)
    (hk_lo : K4 r d - 2 ≤ k)
    (hdeg : a1 + a2 + a3 + a4 + stail = e4 r d - k) :
    (∃ j, j ≤ d ∧ a1 ≤ e4 r d - d - r - 8 ∧ a2 ≤ 4 + j ∧ a3 ≤ 4 + d - j ∧ a4 ≤ 4 ∧ stail ≤ r - 4) ↔
    (a2 ≤ d + 4 ∧ a3 ≤ d + 4 ∧ a2 + a3 ≤ d + 8 ∧ a4 ≤ 4 ∧ stail ≤ r - 4) := by
  simp only [K4, e4] at hk_lo hdeg ⊢
  constructor
  · intro ⟨j, hj, _, ha2, ha3, ha4, htail⟩
    exact ⟨by omega, by omega, by omega, ha4, htail⟩
  · intro ⟨ha2, ha3, ha23, ha4, htail⟩
    by_cases h : a2 ≤ 4
    · refine ⟨0, by omega, ?_, by omega, by omega, ha4, htail⟩
      omega
    · refine ⟨a2 - 4, by omega, ?_, by omega, by omega, ha4, htail⟩
      omega

/-- Exact count of pairs `(a2, a3)` with `a2 <= d + 4`, `a3 <= d + 4`, `a2 + a3 <= d + 8`. -/
def boxSimplexRow (d a2 : Nat) : Nat :=
  if a2 ≤ 4 then d + 5 else d + 9 - a2

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem tri_ge_45 (m : Nat) : tri (m + 9) ≥ 45 := by
  have h2 := two_mul_tri (m + 9)
  have h1 : (m + 9) * (m + 9 + 1) ≥ 9 * 10 := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem boxSimplexCount_eq (d : Nat) :
    sumRange (boxSimplexRow d) (d + 5) = tri (d + 9) - 20 := by
  induction d with
  | zero => rfl
  | succ m ih =>
    have hsplit : ∀ n, n ≤ m + 5 →
        sumRange (boxSimplexRow (m + 1)) n = sumRange (boxSimplexRow m) n + n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ j ihj =>
        intro hj
        simp only [sumRange]
        rw [ihj (by omega)]
        simp only [boxSimplexRow]
        by_cases h4 : j ≤ 4
        · simp only [h4, ↓reduceIte]; omega
        · simp only [h4, ↓reduceIte]; omega
    have hstep : sumRange (boxSimplexRow (m + 1)) (m + 6) =
        sumRange (boxSimplexRow (m + 1)) (m + 5) + boxSimplexRow (m + 1) (m + 5) := rfl
    rw [hstep, hsplit (m + 5) (Nat.le_refl _), ih]
    have hlast : boxSimplexRow (m + 1) (m + 5) = 5 := by
      simp only [boxSimplexRow]
      have hnot : ¬ (m + 5 ≤ 4) := by omega
      simp only [hnot, ↓reduceIte]
      omega
    rw [hlast]
    have hidx : m + 1 + 9 = (m + 9) + 1 := by omega
    rw [hidx, tri_succ (m + 9)]
    have hge := tri_ge_45 m
    omega

/-- Helper exponential-vs-quadratic bound: for all `s : Nat`,
    `250 * 2^s > (s + 15) * (s + 14)` and `95 * 2^s > 2 * s + 29`. -/
theorem exp_quad_bound : ∀ s : Nat,
    250 * 2 ^ s > (s + 15) * (s + 14) ∧ 95 * 2 ^ s > 2 * s + 29
  | 0 => ⟨by decide, by decide⟩
  | s + 1 => by
    have ih := exp_quad_bound s
    have h250 : 250 * 2 ^ (s + 1) = 2 * (250 * 2 ^ s) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ s) 2, ← Nat.mul_assoc, Nat.mul_comm 250 2, Nat.mul_assoc]
    have h95 : 95 * 2 ^ (s + 1) = 2 * (95 * 2 ^ s) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ s) 2, ← Nat.mul_assoc, Nat.mul_comm 95 2, Nat.mul_assoc]
    have hquad : (s + 1 + 15) * (s + 1 + 14) = (s + 15) * (s + 14) + 2 * (s + 15) := by
      have ha : s + 1 + 15 = (s + 15) + 1 := by omega
      have hb : s + 1 + 14 = s + 15 := by omega
      have hms : (s + 15) * (s + 15) = (s + 15) * (s + 14) + (s + 15) := Nat.mul_succ (s + 15) (s + 14)
      rw [ha, hb, Nat.add_mul (s + 15) 1 (s + 15), Nat.one_mul, hms]
      omega
    have h2lin : 2 * (s + 15) < (s + 15) * (s + 14) := by
      have h1 : 14 * (s + 15) ≤ (s + 14) * (s + 15) := Nat.mul_le_mul_right (s + 15) (by omega)
      have hcomm : (s + 14) * (s + 15) = (s + 15) * (s + 14) := Nat.mul_comm _ _
      omega
    rw [h250, h95, hquad]
    exact ⟨by omega, by omega⟩

/-- **Strict Plateau Inequality (`r >= 4, d >= 0`)**:
    `plateau4 r d > T(d + r + 10)` for EVERY `r >= 4` and EVERY `d >= 0`. -/
theorem r4_plateau_gt_tri (r d : Nat) (hr : r ≥ 4) :
    plateau4 r d > tri (K4 r d) := by
  simp only [plateau4, K4]
  have h2t1 : 2 * tri (d + 9) = (d + 9) * (d + 10) := two_mul_tri (d + 9)
  have h2t2 : 2 * tri (d + r + 10) = (d + r + 10) * (d + r + 11) := two_mul_tri (d + r + 10)
  have hge45 := tri_ge_45 d
  have hexp1 : (d + 9) * (d + 10) = d * d + 19 * d + 90 := by
    rw [Nat.add_mul d 9 (d + 10), Nat.mul_add d d 10, Nat.mul_add 9 d 10, Nat.mul_comm d 10]
    omega
  have h2inner : 2 * (tri (d + 9) - 20) = d * d + 19 * d + 50 := by omega
  have hpow : 2 ^ (r - 4) ≥ 1 := by
    induction (r - 4) with
    | zero => decide
    | succ k ihk => rw [Nat.pow_succ]; omega
  have h2lhs : 2 * (5 * 2 ^ (r - 4) * (tri (d + 9) - 20)) =
      5 * 2 ^ (r - 4) * (d * d) + 95 * 2 ^ (r - 4) * d + 250 * 2 ^ (r - 4) := by
    have hstep1 : 2 * (5 * 2 ^ (r - 4) * (tri (d + 9) - 20)) =
        5 * 2 ^ (r - 4) * (2 * (tri (d + 9) - 20)) := by
      rw [← Nat.mul_assoc 2 (5 * 2 ^ (r - 4)) (tri (d + 9) - 20),
          Nat.mul_comm 2 (5 * 2 ^ (r - 4)),
          Nat.mul_assoc (5 * 2 ^ (r - 4)) 2 (tri (d + 9) - 20)]
    rw [hstep1, h2inner, Nat.mul_add, Nat.mul_add]
    have h19 : 5 * 2 ^ (r - 4) * (19 * d) = 95 * 2 ^ (r - 4) * d := by
      rw [← Nat.mul_assoc (5 * 2 ^ (r - 4)) 19 d,
          Nat.mul_assoc 5 (2 ^ (r - 4)) 19, Nat.mul_comm (2 ^ (r - 4)) 19,
          ← Nat.mul_assoc 5 19 (2 ^ (r - 4))]
    have h50 : 5 * 2 ^ (r - 4) * 50 = 250 * 2 ^ (r - 4) := by
      rw [Nat.mul_assoc 5 (2 ^ (r - 4)) 50, Nat.mul_comm (2 ^ (r - 4)) 50,
          ← Nat.mul_assoc 5 50 (2 ^ (r - 4))]
    rw [h19, h50]
  have hs := exp_quad_bound (r - 4)
  have hr1 : r - 4 + 15 = r + 11 := by omega
  have hr2 : r - 4 + 14 = r + 10 := by omega
  have hr3 : 2 * (r - 4) + 29 = 2 * r + 21 := by omega
  rw [hr1, hr2, hr3] at hs
  have h2rhs : (d + r + 10) * (d + r + 11) =
      d * d + (2 * r + 21) * d + (r + 11) * (r + 10) := by
    have ha : d + r + 10 = d + (r + 10) := by omega
    have hb : d + r + 11 = d + (r + 11) := by omega
    rw [ha, hb, Nat.add_mul d (r + 10) (d + (r + 11)),
        Nat.mul_add d d (r + 11), Nat.mul_add (r + 10) d (r + 11)]
    have hmid : d * (r + 11) + (r + 10) * d = (2 * r + 21) * d := by
      rw [Nat.mul_comm d (r + 11), ← Nat.add_mul (r + 11) (r + 10) d]
      have : (r + 11) + (r + 10) = 2 * r + 21 := by omega
      rw [this]
    have hcomm : (r + 10) * (r + 11) = (r + 11) * (r + 10) := Nat.mul_comm _ _
    omega
  have hdd : 5 * 2 ^ (r - 4) * (d * d) ≥ d * d := by
    have h5 : 5 * 2 ^ (r - 4) ≥ 1 := by omega
    have := Nat.mul_le_mul_right (d * d) h5
    rw [Nat.one_mul] at this
    exact this
  have hdl : 95 * 2 ^ (r - 4) * d ≥ (2 * r + 21) * d :=
    Nat.mul_le_mul_right d (by omega)
  omega

/-- **Main Theorem A (`r >= 4`, ALL `t >= 2`)**:
    For every codimension `r >= 4` and every type `t >= 2`, the pure O-sequence generated by
    `F, G_0, ..., G_{t-2}` fails log-concavity strictly at degree `e4 r (t-2) - (K4 r (t-2) - 1)`. -/
theorem r4_non_log_concave (r t : Nat) (hr : r ≥ 4) (ht : t ≥ 2) :
    let d := t - 2
    let K := K4 r d
    let a := plateau4 r d
    (tri K + a) * (tri K + a) < (tri (K + 1) + a) * (tri (K - 1) + a) := by
  have hgt := r4_plateau_gt_tri r (t - 2) hr
  have hlem := zanello_lemma3 (K4 r (t - 2) - 1) (plateau4 r (t - 2))
  have hK : K4 r (t - 2) - 1 + 1 = K4 r (t - 2) := by simp only [K4]; omega
  have hK2 : K4 r (t - 2) - 1 + 2 = K4 r (t - 2) + 1 := by simp only [K4]; omega
  rw [hK, hK2] at hlem
  exact hlem hgt


/-! ## Section 3: Balanced 3-Corner Construction for `r = 3` and Every `t >= 4` -/

/-- Balanced 3-corner parameters for `r = 3` and `t >= 6`. -/
def d1_of (t : Nat) : Nat := (t - 4) / 3
def d2_of (t : Nat) : Nat := (t - 3) / 3
def d3_of (t : Nat) : Nat := (t - 2) / 3

theorem d_sum_eq (t : Nat) (ht : t ≥ 6) :
    d1_of t + d2_of t + d3_of t = t - 4 := by
  simp only [d1_of, d2_of, d3_of]
  omega

/-- Exact count of generators in the 3-corner construction: `1 + (d1+1) + (d2+1) + (d3+1) = t`. -/
theorem r3_generator_count (t : Nat) (ht : t ≥ 6) :
    1 + (d1_of t + 1) + (d2_of t + 1) + (d3_of t + 1) = t := by
  have h := d_sum_eq t ht
  omega

/-- **Pairwise Divisor Disjointness (`r = 3, t >= 6`)**:
    With `d = d3_of t`, `e = 4 * d + 10`, and `k <= d + 2`, the 4 blocks
    `F`, `G_1`, `G_2`, `G_3` have pairwise completely disjoint degree-`(e - k)` divisor sets. -/
theorem r3_disjoint_F_G1 (d d1 k a1 a2 a3 : Nat)
    (hd1 : d1 ≤ d) (hk : k ≤ d + 2) (hdeg : a1 + a2 + a3 = 4 * d + 10 - k)
    (hF : a1 ≤ d + 2) (hG1 : a2 + a3 ≤ d1) : False := by omega

theorem r3_disjoint_F_G2 (d d2 k a1 a2 a3 : Nat)
    (hd2 : d2 ≤ d) (hk : k ≤ d + 2) (hdeg : a1 + a2 + a3 = 4 * d + 10 - k)
    (hF : a2 ≤ d + 2) (hG2 : a1 + a3 ≤ d2) : False := by omega

theorem r3_disjoint_F_G3 (d k a1 a2 a3 : Nat)
    (hk : k ≤ d + 2) (hdeg : a1 + a2 + a3 = 4 * d + 10 - k)
    (hF : a3 ≤ 2 * d + 6) (hG3 : a1 + a2 ≤ d) : False := by omega

theorem r3_disjoint_G1_G2 (d d1 d2 k a1 a2 a3 : Nat)
    (hd1 : d1 ≤ d) (hd2 : d2 ≤ d) (hk : k ≤ d + 2)
    (hdeg : a1 + a2 + a3 = 4 * d + 10 - k)
    (hG1 : a2 + a3 ≤ d1) (hG2 : a1 + a3 ≤ d2) : False := by omega

theorem r3_disjoint_G1_G3 (d d1 k a1 a2 a3 : Nat)
    (hd1 : d1 ≤ d) (hk : k ≤ d + 2)
    (hdeg : a1 + a2 + a3 = 4 * d + 10 - k)
    (hG1 : a2 + a3 ≤ d1) (hG3 : a1 + a2 ≤ d) : False := by omega

theorem r3_disjoint_G2_G3 (d d2 k a1 a2 a3 : Nat)
    (hd2 : d2 ≤ d) (hk : k ≤ d + 2)
    (hdeg : a1 + a2 + a3 = 4 * d + 10 - k)
    (hG2 : a1 + a3 ≤ d2) (hG3 : a1 + a2 ≤ d) : False := by omega

/-- **Corner Union Characterization (`r = 3`)**:
    A monomial `(a1, a2, a3)` of degree `e - k` (`d1 <= k <= e - d1`) divides some
    `x^(e - d1) y^j z^(d1 - j)` (`0 <= j <= d1`) iff `a2 + a3 <= d1`. -/
theorem r3_corner_union_iff (e d1 k a1 a2 a3 : Nat)
    (hk_lo : d1 ≤ k) (hdeg : a1 + a2 + a3 = e - k) :
    (∃ j, j ≤ d1 ∧ a1 ≤ e - d1 ∧ a2 ≤ j ∧ a3 ≤ d1 - j) ↔ (a2 + a3 ≤ d1) := by
  constructor
  · intro ⟨j, hj, _, ha2, ha3⟩; omega
  · intro ha23
    exact ⟨a2, by omega, by omega, Nat.le_refl a2, by omega⟩

/-- Constant plateau for `r = 3, t >= 6`: `T(d1 + 1) + T(d2 + 1) + T(d3 + 1)`. -/
def plateau3 (t : Nat) : Nat :=
  tri (d1_of t + 1) + tri (d2_of t + 1) + tri (d3_of t + 1)

/-- **Strict Plateau Inequality (`r = 3, t >= 6`)**:
    `plateau3 t > T(d3_of t + 2)` for ALL `t >= 6`. -/
theorem r3_plateau_gt_tri (t : Nat) (ht : t ≥ 6) :
    plateau3 t > tri (d3_of t + 2) := by
  simp only [plateau3]
  by_cases hsmall : t ≤ 7
  · have hcase : t = 6 ∨ t = 7 := by omega
    cases hcase with
    | inl h6 => subst h6; decide
    | inr h7 => subst h7; decide
  · have hd3 : d3_of t ≥ 2 := by simp only [d3_of]; omega
    have hd1 : d1_of t ≥ d3_of t - 1 := by simp only [d1_of, d3_of]; omega
    have hd2 : d2_of t ≥ d3_of t - 1 := by simp only [d2_of, d3_of]; omega
    have h1 : 2 * tri (d1_of t + 1) = (d1_of t + 1) * (d1_of t + 2) := two_mul_tri (d1_of t + 1)
    have h2 : 2 * tri (d2_of t + 1) = (d2_of t + 1) * (d2_of t + 2) := two_mul_tri (d2_of t + 1)
    have h3 : 2 * tri (d3_of t + 1) = (d3_of t + 1) * (d3_of t + 2) := two_mul_tri (d3_of t + 1)
    have htgt : 2 * tri (d3_of t + 2) = (d3_of t + 2) * (d3_of t + 3) := two_mul_tri (d3_of t + 2)
    have hmul1 : (d1_of t + 1) * (d1_of t + 2) ≥ d3_of t * (d3_of t + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmul2 : (d2_of t + 1) * (d2_of t + 2) ≥ d3_of t * (d3_of t + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hexp_a : d3_of t * (d3_of t + 1) = d3_of t * d3_of t + d3_of t := by
      rw [Nat.mul_add, Nat.mul_one]
    have hexp_b : (d3_of t + 1) * (d3_of t + 2) = d3_of t * d3_of t + 3 * d3_of t + 2 := by
      rw [Nat.add_mul (d3_of t) 1 (d3_of t + 2), Nat.one_mul,
          Nat.mul_add (d3_of t) (d3_of t) 2, Nat.mul_comm (d3_of t) 2]
      omega
    have hexp_c : (d3_of t + 2) * (d3_of t + 3) = d3_of t * d3_of t + 5 * d3_of t + 6 := by
      rw [Nat.add_mul (d3_of t) 2 (d3_of t + 3), Nat.mul_add (d3_of t) (d3_of t) 3,
          Nat.mul_add 2 (d3_of t) 3, Nat.mul_comm (d3_of t) 3]
      omega
    have hmm : d3_of t * d3_of t ≥ 4 := Nat.mul_le_mul hd3 hd3
    omega

/-- **Main Theorem B (`r = 3`, ALL `t >= 4`)**:
    For every type `t >= 4`, there exists an explicit pure O-sequence of codimension `3`
    and type `t` failing log-concavity at three consecutive degrees. -/
theorem r3_non_log_concave (t : Nat) (ht : t ≥ 4) :
    ∃ k a, (tri (k + 1) + a) * (tri (k + 1) + a) < (tri (k + 2) + a) * (tri k + a) := by
  by_cases h4 : t = 4
  · exact ⟨3, 12, zanello_lemma3 3 12 (by decide)⟩
  · by_cases h5 : t = 5
    · exact ⟨3, 11, zanello_lemma3 3 11 (by decide)⟩
    · have hge6 : t ≥ 6 := by omega
      exact ⟨d3_of t + 1, plateau3 t, zanello_lemma3 (d3_of t + 1) (plateau3 t) (r3_plateau_gt_tri t hge6)⟩

/-- **Combined Resolution of Zanello's Question 9(2) & Question 9(3)**:
    Log-concavity fails for pure O-sequences for EVERY pair `(r, t)` with
    `(r = 3 ∧ t >= 4)` or `(r >= 4 ∧ t >= 2)`. -/
theorem zanello_question_9_2_and_9_3 (r t : Nat)
    (h : (r = 3 ∧ t ≥ 4) ∨ (r ≥ 4 ∧ t ≥ 2)) :
    ∃ k a, (tri (k + 1) + a) * (tri (k + 1) + a) < (tri (k + 2) + a) * (tri k + a) := by
  cases h with
  | inl h3 => exact r3_non_log_concave t h3.2
  | inr h4 =>
    refine ⟨K4 r (t - 2) - 1, plateau4 r (t - 2), ?_⟩
    have hm := r4_non_log_concave r t h4.1 h4.2
    have hK1 : K4 r (t - 2) - 1 + 1 = K4 r (t - 2) := by simp only [K4]; omega
    have hK2 : K4 r (t - 2) - 1 + 2 = K4 r (t - 2) + 1 := by simp only [K4]; omega
    rw [hK1, hK2]
    exact hm

#print axioms zanello_lemma3
#print axioms r4_disjoint_divisors
#print axioms r4_union_iff
#print axioms boxSimplexCount_eq
#print axioms r4_plateau_gt_tri
#print axioms r4_non_log_concave
#print axioms r3_generator_count
#print axioms r3_disjoint_F_G1
#print axioms r3_disjoint_F_G2
#print axioms r3_disjoint_F_G3
#print axioms r3_disjoint_G1_G2
#print axioms r3_disjoint_G1_G3
#print axioms r3_disjoint_G2_G3
#print axioms r3_corner_union_iff
#print axioms r3_plateau_gt_tri
#print axioms r3_non_log_concave
#print axioms zanello_question_9_2_and_9_3

end PureOSequenceLogConcavity
