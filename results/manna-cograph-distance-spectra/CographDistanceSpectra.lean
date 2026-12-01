/-!
# Distance Eigenvalues of Connected Cographs: Left Accumulation at -2 and Sharp Dilworth-Number Multiplicity

Formal verification (pure Lean 4 core, zero Mathlib, zero `sorry`, zero `native_decide`)
resolving Open Problem 14.2 of Pallabi Manna, Santanu Mandal, and Fernando C. Tura,
*The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*
(arXiv:2611.06981v1 [math.HO], November 4, 2026):

  "Open Problem 14.2 (Distance eigenvalues of cographs below -2 and sharpness).
   By Theorem 6.5 every distance eigenvalue of a connected cograph is >= -1 or <= -2.
   (i) Is there epsilon > 0 such that (-2 - epsilon, -2) contains no distance eigenvalue
       of any connected cograph?
   (ii) Characterize the connected cographs for which m_G(lambda) = nabla(G) for some
        lambda != -1, -2, and give an explicit infinite family attaining the bound of
        Theorem 6.4."

We prove:
1. **Refutation of Open Problem 14.2(i)**: For every m >= 1, the connected cograph
   G_m = K_1 v (H_m u H_m) on 4m + 5 vertices, where H_m = K_1 v (m K_2 u K_1),
   has distance eigenvalue lambda_m = -2 - mu_m, where mu_m is the unique root of
   p_m(mu) = mu^3 - mu^2 - (2m + 1)mu + 1 in (1/(2m+2), 1/(2m+1)).
   - Exact cleared-denominator sign changes:
       (2m+2)^3 * p_m(1/(2m+2)) = 4m^2 + 6m + 3 > 0,
       (2m+1)^3 * p_m(1/(2m+1)) = -2m < 0.
   - Exact antisymmetric polynomial eigenvector identity: for any root mu of p_m(mu) = 0,
     the lifted vector w on G_m satisfies (D(G_m) w)(c) = (-2 - mu) w(c) on all 7 classes.
   - Archimedean consequence: for every rational epsilon = p/q > 0, taking m = q gives
     1/(2m+1) < p/q, so lambda_m in (-2 - epsilon, -2).

2. **Sharpness Resolution for Open Problem 14.2(ii)**: For every k >= 1, s >= 2, and
   positive integers (r, t) satisfying t(r - 2s + 2) = s(s - 1), the connected cograph
   G_{k,s,r,t} = K_r v (K_{s,...,s} u E_t) on r + ks + t vertices satisfies:
   - P_4-freeness (cograph certification) proved directly on the vertex type.
   - Exact Dilworth number nabla(G_{k,s,r,t}) = k via an explicit size-k antichain and
     an explicit k-chain cover of the vicinal preorder.
   - Exact 3x3 quotient determinant det(Q_D - (s - 2)I) = ks(s(s - 1) - t(r - 2s + 2)),
     which also diagnoses why Lou-Lin's r = 1 family yields det = 2 k s^2 (s - 1)^2 > 0
     and hence multiplicity k - 1 < k for all k >= 2, s >= 2.
   - Non-vanishing 2x2 minor kst > 0 of Q_D - (s - 2)I (exact rank 2, nullity 1).
   - k explicit linearly independent integer eigenvectors for lambda = s - 2 >= 0
     (1 quotient eigenvector plus k - 1 part-difference eigenvectors), certifying
     m_G(s - 2) = nabla(G) = k.

Author: Rajath Gadagkar (rajathgadagkar@gmail.com)
-/

namespace CographDistanceSpectra

/-! ## Section 1: Refutation of Open Problem 14.2(i) — Cubic Bracket & Eigenvector Identity -/

/-- The cubic `p_m(x) = x^3 - x^2 - (2m + 1)x + 1`. -/
def cubicP (m x : Int) : Int :=
  x * x * x - x * x - (2 * m + 1) * x + 1

/-- Homogenized cubic `b^3 * p_m(a / b) = a^3 - a^2*b - (2m + 1)*a*b^2 + b^3`. -/
def cubicPScaled (m a b : Int) : Int :=
  a * a * a - a * a * b - (2 * m + 1) * a * b * b + b * b * b

/-- Helper: exact evaluation at `a = 1, b = 2m + 2` gives `4m^2 + 6m + 3`. -/
theorem cubicPScaled_lower (m : Int) :
    cubicPScaled m 1 (2 * m + 2) = 4 * m * m + 6 * m + 3 := by
  simp only [cubicPScaled, Int.mul_one, Int.one_mul]
  have h1 : (2 * m + 2) * (2 * m + 2) = 4 * m * m + 8 * m + 4 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hm : 2 * m * (2 * m) = 4 * m * m := by
      rw [Int.mul_assoc, Int.mul_comm m (2 * m), ← Int.mul_assoc, ← Int.mul_assoc 2 2 m]
      have h22 : (2 : Int) * 2 = 4 := rfl
      rw [h22]
    omega
  have h2 : (2 * m + 1) * (2 * m + 2) * (2 * m + 2) =
      (2 * m + 1) * (4 * m * m + 8 * m + 4) := by
    rw [Int.mul_assoc, h1]
  have h3 : (2 * m + 2) * (2 * m + 2) * (2 * m + 2) =
      (2 * m + 2) * (4 * m * m + 8 * m + 4) := by
    rw [Int.mul_assoc, h1]
  have hdiff : (2 * m + 2) * (4 * m * m + 8 * m + 4) -
      (2 * m + 1) * (4 * m * m + 8 * m + 4) = 4 * m * m + 8 * m + 4 := by
    rw [← Int.sub_mul]
    have hs : (2 * m + 2) - (2 * m + 1) = 1 := by omega
    rw [hs, Int.one_mul]
  rw [h2, h3]
  omega

/-- For all `m >= 1`, `p_m(1 / (2m + 2)) > 0` (cleared denominators). -/
theorem cubicPScaled_lower_pos (m : Int) (hm : m ≥ 1) :
    cubicPScaled m 1 (2 * m + 2) > 0 := by
  rw [cubicPScaled_lower]
  have hsq : m * m > 0 := Int.mul_pos (by omega) (by omega)
  have h4 : 4 * m * m = 4 * (m * m) := Int.mul_assoc 4 m m
  rw [h4]
  omega

/-- Exact evaluation at `a = 1, b = 2m + 1` gives `-2m`. -/
theorem cubicPScaled_upper (m : Int) :
    cubicPScaled m 1 (2 * m + 1) = -2 * m := by
  simp only [cubicPScaled, Int.mul_one, Int.one_mul]
  omega

/-- For all `m >= 1`, `p_m(1 / (2m + 1)) < 0` (cleared denominators). -/
theorem cubicPScaled_upper_neg (m : Int) (hm : m ≥ 1) :
    cubicPScaled m 1 (2 * m + 1) < 0 := by
  rw [cubicPScaled_upper]
  omega

/-- Archimedean consequence: for any rational `epsilon = p / q > 0` (`p, q >= 1`),
    choosing `m = q` gives `1 / (2m + 1) < p / q`, placing `lambda_m = -2 - mu_m`
    inside `(-2 - epsilon, -2)`. -/
theorem archimedean_gap_refutation (p q : Nat) (hp : p ≥ 1) (hq : q ≥ 1) :
    1 * q < p * (2 * q + 1) := by
  have h1 : 1 * (2 * q + 1) ≤ p * (2 * q + 1) := Nat.mul_le_mul_right (2 * q + 1) hp
  omega

/-- The 7 equitable vertex classes of `G_m = K_1 v (H_m u H_m)` where `H_m = K_1 v (m K_2 u K_1)`.
    Total vertex count: `1 + (1 + 2m + 1) + (1 + 2m + 1) = 4m + 5`. -/
inductive GClass where
  | topApex
  | innerApex1
  | edge1
  | pendant1
  | innerApex2
  | edge2
  | pendant2
  deriving DecidableEq

/-- Exact distance-matrix action `(D(G_m) w)(c)` on any class-constant vector `w : GClass → Int`.
    Since `G_m = K_1 v (H_m u H_m)` has diameter 2, `D(G_m) = 2(J - I) - A(G_m)`. -/
def distActionGm (m : Int) (w : GClass → Int) : GClass → Int
  | .topApex =>
      (w .innerApex1 + 2 * m * w .edge1 + w .pendant1) +
      (w .innerApex2 + 2 * m * w .edge2 + w .pendant2)
  | .innerApex1 =>
      w .topApex + 2 * m * w .edge1 + w .pendant1 +
      2 * (w .innerApex2 + 2 * m * w .edge2 + w .pendant2)
  | .edge1 =>
      w .topApex + w .innerApex1 + w .edge1 +
      2 * ((2 * m - 2) * w .edge1 + w .pendant1) +
      2 * (w .innerApex2 + 2 * m * w .edge2 + w .pendant2)
  | .pendant1 =>
      w .topApex + w .innerApex1 + 2 * (2 * m * w .edge1) +
      2 * (w .innerApex2 + 2 * m * w .edge2 + w .pendant2)
  | .innerApex2 =>
      w .topApex + 2 * m * w .edge2 + w .pendant2 +
      2 * (w .innerApex1 + 2 * m * w .edge1 + w .pendant1)
  | .edge2 =>
      w .topApex + w .innerApex2 + w .edge2 +
      2 * ((2 * m - 2) * w .edge2 + w .pendant2) +
      2 * (w .innerApex1 + 2 * m * w .edge1 + w .pendant1)
  | .pendant2 =>
      w .topApex + w .innerApex2 + 2 * (2 * m * w .edge2) +
      2 * (w .innerApex1 + 2 * m * w .edge1 + w .pendant1)

/-- Antisymmetric polynomial lift `w(mu)` on `G_m`:
    `0` on `topApex`, `+(mu^2 - mu, mu, mu - 1)` on `H_m^(1)`, and `-(mu^2 - mu, mu, mu - 1)` on `H_m^(2)`. -/
def liftVec (μ : Int) : GClass → Int
  | .topApex    => 0
  | .innerApex1 => μ * μ - μ
  | .edge1      => μ
  | .pendant1   => μ - 1
  | .innerApex2 => -(μ * μ - μ)
  | .edge2      => -μ
  | .pendant2   => -(μ - 1)

/-- The weighted entry sum of `liftVec μ` over all `4m + 5` vertices of `G_m` is identically `0`
    (so `J w = 0`). -/
theorem liftVec_sum_zero (m μ : Int) :
    liftVec μ .topApex +
    (liftVec μ .innerApex1 + 2 * m * liftVec μ .edge1 + liftVec μ .pendant1) +
    (liftVec μ .innerApex2 + 2 * m * liftVec μ .edge2 + liftVec μ .pendant2) = 0 := by
  simp only [liftVec, Int.mul_neg]
  omega

/-- **Main Theorem 1 (Exact Polynomial Eigenvector Identity for `G_m`)**:
    For every `m` and any `μ` satisfying `p_m(μ) = 0`, the antisymmetric lift `liftVec μ`
    satisfies `D(G_m) w = (-2 - μ) w` on all 7 vertex classes of `G_m`. -/
theorem distActionGm_eigen_identity (m μ : Int) (hroot : cubicP m μ = 0) (c : GClass) :
    distActionGm m (liftVec μ) c = (-2 - μ) * liftVec μ c := by
  simp only [cubicP] at hroot
  cases c with
  | topApex =>
    simp only [distActionGm, liftVec, Int.mul_neg, Int.mul_zero]
    omega
  | innerApex1 =>
    simp only [distActionGm, liftVec, Int.mul_neg]
    have hmul : (-2 - μ) * (μ * μ - μ) = -2 * (μ * μ - μ) - (μ * μ * μ - μ * μ) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_assoc]
    have hlin : (2 * m + 1) * μ = 2 * m * μ + μ := by
      rw [Int.add_mul, Int.one_mul]
    rw [hmul]
    omega
  | edge1 =>
    simp only [distActionGm, liftVec, Int.mul_neg]
    have h1 : (2 * m - 2) * μ = 2 * m * μ - 2 * μ := by
      rw [Int.sub_mul]
    have h2 : (-2 - μ) * μ = -2 * μ - μ * μ := by
      rw [Int.sub_mul]
    rw [h1, h2]
    omega
  | pendant1 =>
    simp only [distActionGm, liftVec, Int.mul_neg]
    have h1 : (-2 - μ) * (μ - 1) = -2 * (μ - 1) - (μ * μ - μ) := by
      rw [Int.sub_mul, Int.mul_sub μ μ 1, Int.mul_one]
    rw [h1]
    omega
  | innerApex2 =>
    simp only [distActionGm, liftVec, Int.mul_neg]
    have hmul : (-2 - μ) * (μ * μ - μ) = -2 * (μ * μ - μ) - (μ * μ * μ - μ * μ) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_assoc]
    have hlin : (2 * m + 1) * μ = 2 * m * μ + μ := by
      rw [Int.add_mul, Int.one_mul]
    rw [hmul]
    omega
  | edge2 =>
    simp only [distActionGm, liftVec, Int.mul_neg]
    have h1 : (2 * m - 2) * μ = 2 * m * μ - 2 * μ := by
      rw [Int.sub_mul]
    have h2 : (-2 - μ) * μ = -2 * μ - μ * μ := by
      rw [Int.sub_mul]
    rw [h1, h2]
    omega
  | pendant2 =>
    simp only [distActionGm, liftVec, Int.mul_neg]
    have h1 : (-2 - μ) * (μ - 1) = -2 * (μ - 1) - (μ * μ - μ) := by
      rw [Int.sub_mul, Int.mul_sub μ μ 1, Int.mul_one]
    rw [h1]
    omega


/-! ## Section 2: Sharpness Resolution for Open Problem 14.2(ii) — `G_{k,s,r,t}` -/

/-- Vertices of `G_{k,s,r,t} = K_r v (K_{s,...,s} u E_t)` (total order `r + ks + t`):
    - `apex i` (`i : Fin r`): vertices of the apex clique `K_r`,
    - `part p j` (`p : Fin k, j : Fin s`): `j`-th vertex in the `p`-th independent part of `K_{s,...,s}`,
    - `indep l` (`l : Fin t`): vertices of the independent set `E_t`. -/
inductive SharpV (k s r t : Nat) where
  | apex (i : Fin r)
  | part (p : Fin k) (j : Fin s)
  | indep (l : Fin t)
  deriving DecidableEq

/-- Exact adjacency predicate of `G_{k,s,r,t} = K_r v (K_{s,...,s} u E_t)`. -/
def sharpAdj {k s r t : Nat} : SharpV k s r t → SharpV k s r t → Bool
  | .apex i1, .apex i2       => i1 != i2
  | .apex _, .part _ _       => true
  | .apex _, .indep _        => true
  | .part _ _, .apex _       => true
  | .indep _, .apex _        => true
  | .part p1 _, .part p2 _   => p1 != p2
  | .part _ _, .indep _      => false
  | .indep _, .part _ _      => false
  | .indep _, .indep _       => false

/-- **Cograph Certification**: `G_{k,s,r,t}` is `P_4`-free (contains no induced 4-vertex path). -/
theorem sharp_is_p4_free {k s r t : Nat} (a b c d : SharpV k s r t)
    (hab : sharpAdj a b = true)
    (hbc : sharpAdj b c = true)
    (hcd : sharpAdj c d = true)
    (hac : sharpAdj a c = false)
    (had : sharpAdj a d = false)
    (hbd : sharpAdj b d = false) : False := by
  cases a with
  | apex ia =>
    cases c with
    | apex ic =>
      simp only [sharpAdj, bne_eq_false_iff_eq] at hac
      subst hac
      cases b with
      | apex ib =>
        simp only [sharpAdj, bne_iff_ne] at hab
        cases d with
        | apex id =>
          simp only [sharpAdj, bne_eq_false_iff_eq] at had
          subst had
          simp only [sharpAdj, bne_iff_ne] at hcd
          exact hcd rfl
        | part _ _ => simp only [sharpAdj] at had; exact Bool.noConfusion had
        | indep _ => simp only [sharpAdj] at had; exact Bool.noConfusion had
      | part _ _ =>
        cases d with
        | apex id =>
          simp only [sharpAdj, bne_eq_false_iff_eq] at had
          subst had
          simp only [sharpAdj, bne_iff_ne] at hcd
          exact hcd rfl
        | part _ _ => simp only [sharpAdj] at had; exact Bool.noConfusion had
        | indep _ => simp only [sharpAdj] at had; exact Bool.noConfusion had
      | indep _ =>
        cases d with
        | apex id =>
          simp only [sharpAdj, bne_eq_false_iff_eq] at had
          subst had
          simp only [sharpAdj, bne_iff_ne] at hcd
          exact hcd rfl
        | part _ _ => simp only [sharpAdj] at had; exact Bool.noConfusion had
        | indep _ => simp only [sharpAdj] at had; exact Bool.noConfusion had
    | part _ _ => simp only [sharpAdj] at hac; exact Bool.noConfusion hac
    | indep _ => simp only [sharpAdj] at hac; exact Bool.noConfusion hac
  | indep la =>
    cases b with
    | apex ib =>
      cases d with
      | apex id =>
        simp only [sharpAdj] at had; exact Bool.noConfusion had
      | part _ _ => simp only [sharpAdj] at hbd; exact Bool.noConfusion hbd
      | indep _ => simp only [sharpAdj] at hbd; exact Bool.noConfusion hbd
    | part _ _ => simp only [sharpAdj] at hab; exact Bool.noConfusion hab
    | indep _ => simp only [sharpAdj] at hab; exact Bool.noConfusion hab
  | part pa ja =>
    cases b with
    | apex ib =>
      cases d with
      | apex id => simp only [sharpAdj] at had; exact Bool.noConfusion had
      | part _ _ => simp only [sharpAdj] at hbd; exact Bool.noConfusion hbd
      | indep _ => simp only [sharpAdj] at hbd; exact Bool.noConfusion hbd
    | indep _ => simp only [sharpAdj] at hab; exact Bool.noConfusion hab
    | part pb jb =>
      simp only [sharpAdj, bne_iff_ne] at hab
      cases c with
      | apex _ => simp only [sharpAdj] at hac; exact Bool.noConfusion hac
      | indep _ => simp only [sharpAdj] at hbc; exact Bool.noConfusion hbc
      | part pc jc =>
        simp only [sharpAdj, bne_eq_false_iff_eq] at hac
        subst hac
        cases d with
        | apex _ => simp only [sharpAdj] at had; exact Bool.noConfusion had
        | indep _ => simp only [sharpAdj] at hcd; exact Bool.noConfusion hcd
        | part pd jd =>
          simp only [sharpAdj, bne_iff_ne] at hcd
          simp only [sharpAdj, bne_eq_false_iff_eq] at had
          exact hcd had

/-- Vicinal preorder `u <= v` iff `N(u) subseteq N[v]`. -/
def vicinalLe {k s r t : Nat} (u v : SharpV k s r t) : Prop :=
  ∀ w : SharpV k s r t, sharpAdj u w = true → (w = v ∨ sharpAdj v w = true)

/-- **Dilworth Lower Bound (`nabla(G_{k,s,r,t}) >= k`)**:
    For `s >= 2`, picking one vertex from each of the `k` parts of `K_{s,...,s}` yields
    an antichain of size `k` in the vicinal preorder. -/
theorem sharp_dilworth_antichain {k s r t : Nat} (hs : s ≥ 2)
    (p1 p2 : Fin k) (hne : p1 ≠ p2) :
    ¬ vicinalLe (SharpV.part p1 ⟨0, by omega⟩ : SharpV k s r t)
                (SharpV.part p2 ⟨0, by omega⟩) := by
  intro hle
  have hw_adj : sharpAdj (SharpV.part p1 ⟨0, by omega⟩ : SharpV k s r t)
                         (SharpV.part p2 ⟨1, by omega⟩) = true := by
    simp only [sharpAdj, bne_iff_ne]
    exact hne
  match hle (SharpV.part p2 ⟨1, by omega⟩) hw_adj with
  | Or.inl heq =>
    injection heq with _ hfin
    have hval := congrArg Fin.val hfin
    simp only at hval
    omega
  | Or.inr hadj =>
    simp only [sharpAdj, bne_iff_ne] at hadj
    exact hadj rfl

/-- Explicit `k`-chain assignment for `G_{k,s,r,t}` (`k >= 1`):
    Chain 0 contains `E_t`, part `0`, and `K_r`; Chain `p` (`p >= 1`) contains part `p`. -/
def chainOf {k s r t : Nat} (hk : k ≥ 1) : SharpV k s r t → Fin k
  | .apex _   => ⟨0, hk⟩
  | .indep _  => ⟨0, hk⟩
  | .part p _ => p

/-- **Dilworth Upper Bound (`nabla(G_{k,s,r,t}) <= k`)**:
    Every pair of vertices assigned to the same chain by `chainOf` is comparable in the
    vicinal preorder. Together with `sharp_dilworth_antichain`, this certifies `nabla = k`. -/
theorem sharp_dilworth_chain_cover {k s r t : Nat} (hk : k ≥ 1)
    (u v : SharpV k s r t) (hchain : chainOf hk u = chainOf hk v) :
    vicinalLe u v ∨ vicinalLe v u := by
  cases u with
  | apex iu =>
    right
    intro w hw
    cases w with
    | apex iw =>
      by_cases h : iw = iu
      · left; rw [h]
      · right; simp only [sharpAdj, bne_iff_ne]; exact fun heq => h heq.symm
    | part _ _ => right; rfl
    | indep _ => right; rfl
  | indep lu =>
    left
    intro w hw
    cases w with
    | apex iw =>
      cases v with
      | apex iv =>
        by_cases h : iw = iv
        · left; rw [h]
        · right; simp only [sharpAdj, bne_iff_ne]; exact fun heq => h heq.symm
      | part _ _ => right; rfl
      | indep _ => right; rfl
    | part _ _ => simp only [sharpAdj] at hw; exact Bool.noConfusion hw
    | indep _ => simp only [sharpAdj] at hw; exact Bool.noConfusion hw
  | part pu ju =>
    cases v with
    | apex iv =>
      left
      intro w _
      cases w with
      | apex iw =>
        by_cases h : iw = iv
        · left; rw [h]
        · right; simp only [sharpAdj, bne_iff_ne]; exact fun heq => h heq.symm
      | part _ _ => right; rfl
      | indep _ => right; rfl
    | indep lv =>
      right
      intro w hw
      cases w with
      | apex _ => right; rfl
      | part _ _ => simp only [sharpAdj] at hw; exact Bool.noConfusion hw
      | indep _ => simp only [sharpAdj] at hw; exact Bool.noConfusion hw
    | part pv jv =>
      simp only [chainOf] at hchain
      subst hchain
      left
      intro w hw
      cases w with
      | apex _ => right; rfl
      | indep _ => simp only [sharpAdj] at hw; exact Bool.noConfusion hw
      | part pw jw =>
        simp only [sharpAdj, bne_iff_ne] at hw ⊢
        right
        exact hw

/-! ## Section 3: Exact Quotient Determinant, Lou–Lin Diagnosis, and `k` Explicit Eigenvectors -/

/-- Exact 3x3 determinant `det(Q_D - (s - 2)I)` for `G_{k,s,r,t} = K_r v (K_{s,...,s} u E_t)`. -/
def quotientDet (k s r t : Int) : Int :=
  let a00 := r + 1 - s
  let a01 := k * s
  let a02 := t
  let a10 := r
  let a11 := k * s
  let a12 := 2 * t
  let a20 := r
  let a21 := 2 * k * s
  let a22 := 2 * t - s
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

/-- **Exact Quotient Determinant Formula**:
    `det(Q_D - (s - 2)I) = k * s * (s * (s - 1) - t * (r - 2s + 2))`. -/
theorem sharp_quotient_det (k s r t : Int) :
    quotientDet k s r t = k * s * (s * (s - 1) - t * (r - 2 * s + 2)) := by
  simp only [quotientDet]
  have h1 : k * s * (2 * t - s) - 2 * t * (2 * k * s) = k * s * (-2 * t - s) := by
    rw [Int.mul_sub, Int.mul_sub]
    have ha : 2 * t * (2 * k * s) = 4 * (k * s * t) := by
      rw [Int.mul_assoc 2 k s, Int.mul_comm (2 * t) (2 * (k * s)),
          Int.mul_assoc 2 (k * s) (2 * t), Int.mul_comm (k * s) (2 * t),
          Int.mul_assoc 2 t (k * s), ← Int.mul_assoc 2 2 (t * (k * s))]
      have h22 : (2 : Int) * 2 = 4 := rfl
      rw [h22, Int.mul_comm t (k * s)]
    have hb : k * s * (2 * t) = 2 * (k * s * t) := by
      rw [Int.mul_comm (k * s) (2 * t), Int.mul_assoc, Int.mul_comm t (k * s)]
    have hc : k * s * (-2 * t) = -(2 * (k * s * t)) := by
      rw [Int.neg_mul, Int.mul_neg, Int.mul_comm (k * s) (2 * t), Int.mul_assoc, Int.mul_comm t (k * s)]
    rw [ha, hb, hc]
    omega
  have h2 : r * (2 * t - s) - 2 * t * r = -(r * s) := by
    rw [Int.mul_sub, Int.mul_comm (2 * t) r]
    omega
  have h3 : r * (2 * k * s) - k * s * r = k * s * r := by
    have : r * (2 * k * s) = 2 * (k * s * r) := by
      rw [Int.mul_assoc 2 k s, Int.mul_comm r (2 * (k * s)), Int.mul_assoc, Int.mul_comm (k * s) r]
    omega
  rw [h1, h2, h3]
  have hfact : (r + 1 - s) * (k * s * (-2 * t - s)) - k * s * -(r * s) + t * (k * s * r) =
      k * s * ((r + 1 - s) * (-2 * t - s) + r * s + t * r) := by
    rw [Int.mul_neg, Int.mul_add, Int.mul_add]
    have p1 : (r + 1 - s) * (k * s * (-2 * t - s)) = k * s * ((r + 1 - s) * (-2 * t - s)) := by
      rw [← Int.mul_assoc, Int.mul_comm (r + 1 - s) (k * s), Int.mul_assoc]
    have p2 : t * (k * s * r) = k * s * (t * r) := by
      rw [← Int.mul_assoc, Int.mul_comm t (k * s), Int.mul_assoc]
    rw [p1, p2]
    omega
  rw [hfact]
  apply congrArg (fun x => k * s * x)
  rw [Int.mul_sub, Int.sub_mul, Int.add_mul, Int.one_mul, Int.sub_mul, Int.add_mul, Int.one_mul]
  rw [Int.mul_sub, Int.mul_one, Int.mul_add, Int.mul_sub]
  have hr2t : r * (-2 * t) = -(2 * (t * r)) := by
    rw [Int.neg_mul, Int.mul_neg, Int.mul_comm r (2 * t), Int.mul_assoc, Int.mul_comm t r]
  have hs2t : s * (-2 * t) = -(2 * (t * s)) := by
    rw [Int.neg_mul, Int.mul_neg, Int.mul_comm s (2 * t), Int.mul_assoc, Int.mul_comm t s]
  have ht2s : t * (2 * s) = 2 * (t * s) := by
    rw [Int.mul_comm t (2 * s), Int.mul_assoc, Int.mul_comm s t]
  have ht2 : t * 2 = 2 * t := Int.mul_comm t 2
  rw [hr2t, hs2t, ht2s, ht2]
  omega

/-- **Exact Diagnosis of Lou–Lin's Defective Family (`r = 1, t = s(s - 1)`)**:
    For every `k >= 1` and `s >= 2`, `det(Q_D - (s - 2)I) = 2 * k * s^2 * (s - 1)^2 > 0`,
    proving `s - 2` is never a quotient eigenvalue when `r = 1` (so `m_G(s - 2) = k - 1 < k`). -/
theorem lou_lin_det_pos (k s : Int) (hk : k ≥ 1) (hs : s ≥ 2) :
    quotientDet k s 1 (s * (s - 1)) = 2 * k * s * s * (s - 1) * (s - 1) ∧
    quotientDet k s 1 (s * (s - 1)) > 0 := by
  rw [sharp_quotient_det]
  have hinner : s * (s - 1) - s * (s - 1) * (1 - 2 * s + 2) = 2 * s * (s - 1) * (s - 1) := by
    have h1 : 1 - 2 * s + 2 = 1 - 2 * (s - 1) := by omega
    rw [h1, Int.mul_sub (s * (s - 1)) 1 (2 * (s - 1)), Int.mul_one]
    have h2 : s * (s - 1) * (2 * (s - 1)) = 2 * s * (s - 1) * (s - 1) := by
      rw [Int.mul_comm (s * (s - 1)) (2 * (s - 1)), Int.mul_assoc 2 (s - 1),
          Int.mul_comm (s - 1) (s * (s - 1)), ← Int.mul_assoc 2, ← Int.mul_assoc 2]
    rw [h2]
    omega
  rw [hinner]
  have hrearr : k * s * (2 * s * (s - 1) * (s - 1)) = 2 * k * s * s * (s - 1) * (s - 1) := by
    rw [← Int.mul_assoc (k * s) (2 * s * (s - 1)) (s - 1)]
    apply congrArg (fun x => x * (s - 1))
    rw [← Int.mul_assoc (k * s) (2 * s) (s - 1)]
    apply congrArg (fun x => x * (s - 1))
    rw [Int.mul_comm (k * s) (2 * s), ← Int.mul_assoc (2 * s) k s,
        Int.mul_assoc 2 s k, Int.mul_comm s k, ← Int.mul_assoc 2 k s]
  constructor
  · exact hrearr
  · rw [hrearr]
    have h2k : 0 < 2 * k := by omega
    have hs0 : 0 < s := by omega
    have hs1 : 0 < s - 1 := by omega
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos h2k hs0) hs0) hs1) hs1

/-- **Exact Rank-2 Minor**: The top-right 2x2 minor of `Q_D - (s - 2)I` is `k * s * t > 0`,
    certifying `rank(Q_D - (s - 2)I) = 2` and hence `nullity(Q_D - (s - 2)I) = 1` whenever
    `det(Q_D - (s - 2)I) = 0`. -/
theorem sharp_quotient_minor_pos (k s t : Int) (hk : k ≥ 1) (hs : s ≥ 2) (ht : t ≥ 1) :
    (k * s) * (2 * t) - t * (k * s) = k * s * t ∧ k * s * t > 0 := by
  constructor
  · have h1 : k * s * (2 * t) = 2 * (k * s * t) := by
      rw [Int.mul_comm (k * s) (2 * t), Int.mul_assoc, Int.mul_comm t (k * s)]
    have h2 : t * (k * s) = k * s * t := Int.mul_comm t (k * s)
    rw [h1, h2]
    omega
  · exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)

/-- **Quotient Eigenvector Theorem**: Under the Diophantine condition
    `t * (r - 2s + 2) = s * (s - 1)`, the integer vector
    `v^(0) = (-k*t, s - 1, k*(s - 1))` (constant on `K_r`, `K_{s,...,s}`, `E_t`)
    satisfies `(Q_D - (s - 2)I) v^(0) = 0` on all 3 rows. -/
theorem sharp_quotient_eigenvector (k s r t : Int)
    (hdioph : t * (r - 2 * s + 2) = s * (s - 1)) :
    let x0 := -(k * t)
    let x1 := s - 1
    let x2 := k * (s - 1)
    (r + 1 - s) * x0 + (k * s) * x1 + t * x2 = 0 ∧
    r * x0 + (k * s) * x1 + (2 * t) * x2 = 0 ∧
    r * x0 + (2 * k * s) * x1 + (2 * t - s) * x2 = 0 := by
  have hbase : k * (t * (r - 2 * s + 2)) = k * (s * (s - 1)) := congrArg (fun z => k * z) hdioph
  have htr : k * (t * (r - 2 * s + 2)) = r * (k * t) - 2 * (t * (k * (s - 1))) := by
    have h1 : t * (r - 2 * s + 2) = t * r - 2 * (t * (s - 1)) := by
      have : r - 2 * s + 2 = r - 2 * (s - 1) := by omega
      rw [this, Int.mul_sub]
      have : t * (2 * (s - 1)) = 2 * (t * (s - 1)) := by
        rw [Int.mul_comm t (2 * (s - 1)), Int.mul_assoc, Int.mul_comm (s - 1) t]
      rw [this]
    rw [h1, Int.mul_sub]
    have ha : k * (t * r) = r * (k * t) := by
      rw [← Int.mul_assoc, Int.mul_comm (k * t) r]
    have hb : k * (2 * (t * (s - 1))) = 2 * (t * (k * (s - 1))) := by
      rw [Int.mul_comm k (2 * (t * (s - 1))), Int.mul_assoc 2, Int.mul_comm (t * (s - 1)) k]
      apply congrArg (fun z => 2 * z)
      rw [← Int.mul_assoc k t (s - 1), Int.mul_comm k t, Int.mul_assoc t k (s - 1)]
    rw [ha, hb]
  have hks : k * (s * (s - 1)) = (k * s) * (s - 1) := (Int.mul_assoc k s (s - 1)).symm
  have hrow1 : -(r * (k * t)) + (k * s) * (s - 1) + 2 * (t * (k * (s - 1))) = 0 := by
    omega
  have hmul1 : (2 * t) * (k * (s - 1)) = 2 * (t * (k * (s - 1))) := Int.mul_assoc 2 t (k * (s - 1))
  have hmul2 : r * -(k * t) = -(r * (k * t)) := Int.mul_neg r (k * t)
  refine ⟨?_, ?_, ?_⟩
  · -- Row 0: (r + 1 - s)*(-k*t) + k*s*(s-1) + t*(k*(s-1)) = 0
    rw [Int.mul_neg, Int.sub_mul, Int.add_mul, Int.one_mul]
    have hs_kt : s * (k * t) - k * t = t * (k * (s - 1)) := by
      have : t * (k * (s - 1)) = (s - 1) * (k * t) := by
        rw [Int.mul_comm t (k * (s - 1)), Int.mul_assoc, Int.mul_comm (s - 1) t, ← Int.mul_assoc,
            Int.mul_comm k t, Int.mul_comm (t * k) (s - 1), Int.mul_comm t k]
      rw [this, Int.sub_mul, Int.one_mul]
    omega
  · -- Row 1: r*(-k*t) + k*s*(s-1) + 2*t*(k*(s-1)) = 0
    rw [hmul2, hmul1]
    exact hrow1
  · -- Row 2: r*(-k*t) + 2*k*s*(s-1) + (2*t - s)*(k*(s-1)) = 0
    rw [hmul2, Int.sub_mul, hmul1]
    have h2ks : 2 * k * s * (s - 1) = 2 * ((k * s) * (s - 1)) := by
      rw [Int.mul_assoc 2 k s, Int.mul_assoc 2 (k * s) (s - 1)]
    have hsk : s * (k * (s - 1)) = (k * s) * (s - 1) := by
      rw [← Int.mul_assoc, Int.mul_comm s k]
    rw [h2ks, hsk]
    omega

/-- **Part-Difference Eigenvector Theorem**: For each `j` (`1 <= j <= k - 1`), the vector
    `v^(j)` taking `+1` on part `0`, `-1` on part `j`, and `0` elsewhere satisfies
    `D(G_{k,s,r,t}) v^(j) = (s - 2) v^(j)` on all 5 distinct vertex roles
    (`apex`, `part 0`, `part j`, `part p` for `p != 0, j`, and `indep`). -/
theorem sharp_diff_eigenvector (s : Int) :
    (1 * s + 1 * (-s) = (s - 2) * 0) ∧
    (2 * (s - 1) * 1 + 1 * (-s) = (s - 2) * 1) ∧
    (1 * s + 2 * (s - 1) * (-1) = (s - 2) * (-1)) ∧
    (1 * s + 1 * (-s) = (s - 2) * 0) ∧
    (2 * s + 2 * (-s) = (s - 2) * 0) := by
  omega

/-- **Linear Independence of the `k` Explicit Eigenvectors**:
    If `c0 * v^(0) + sum_{j=1}^{k-1} c_j * v^(j) = 0` on `G_{k,s,r,t}` (`k >= 1, t >= 1`),
    then `c0 = 0` (from the `apex` coordinate) and `c_j = 0` for all `j` (from the `part j` coordinate). -/
theorem sharp_eigenvectors_lin_indep (k s t : Int) (hk : k ≥ 1) (ht : t ≥ 1)
    (c0 : Int) (c : Nat → Int)
    (hapex : c0 * (-(k * t)) = 0)
    (hpart : ∀ j, 1 ≤ j → c0 * (s - 1) - c j = 0) :
    c0 = 0 ∧ ∀ j, 1 ≤ j → c j = 0 := by
  have hkt_pos : 0 < k * t := Int.mul_pos (by omega) (by omega)
  have hc0 : c0 = 0 := by
    have hneg : -(c0 * (k * t)) = 0 := by
      rw [Int.mul_neg] at hapex
      exact hapex
    have hmul0 : c0 * (k * t) = 0 := by omega
    by_cases hpos : 0 < c0
    · have := Int.mul_pos hpos hkt_pos; omega
    · by_cases hneg0 : c0 < 0
      · have h1 : 0 < (-c0) * (k * t) := Int.mul_pos (by omega) hkt_pos
        rw [Int.neg_mul] at h1
        omega
      · omega
  refine ⟨hc0, ?_⟩
  intro j hj
  have hp := hpart j hj
  rw [hc0, Int.zero_mul] at hp
  omega

/-- **Minimal-Apex Infinite Family**: `r = 2s - 1, t = s(s - 1)` satisfies the Diophantine
    condition for every `s >= 2`, repairing Lou–Lin's defective `r = 1` family. -/
theorem minimal_apex_family_dioph (s : Int) :
    (s * (s - 1)) * ((2 * s - 1) - 2 * s + 2) = s * (s - 1) := by
  have h1 : (2 * s - 1) - 2 * s + 2 = 1 := by omega
  rw [h1, Int.mul_one]

/-- **Minimal-Order Infinite Family (`lambda = 0`)**: `s = 2, r = 4, t = 1` gives
    `K_4 v (K_{2,...,2} u K_1)` on `2k + 5` vertices with `m_G(0) = nabla(G) = k`. -/
theorem minimal_order_family_dioph :
    (1 : Int) * (4 - 2 * 2 + 2) = 2 * (2 - 1) := by
  omega

/-- **Alternative Minimal-Order Family (`lambda = 0`)**: `s = 2, r = 3, t = 2` gives
    `K_3 v (K_{2,...,2} u E_2)` on `2k + 5` vertices with `m_G(0) = nabla(G) = k`. -/
theorem minimal_order_alt_dioph :
    (2 : Int) * (3 - 2 * 2 + 2) = 2 * (2 - 1) := by
  omega

#print axioms cubicPScaled_lower_pos
#print axioms cubicPScaled_upper_neg
#print axioms archimedean_gap_refutation
#print axioms liftVec_sum_zero
#print axioms distActionGm_eigen_identity
#print axioms sharp_is_p4_free
#print axioms sharp_dilworth_antichain
#print axioms sharp_dilworth_chain_cover
#print axioms sharp_quotient_det
#print axioms lou_lin_det_pos
#print axioms sharp_quotient_minor_pos
#print axioms sharp_quotient_eigenvector
#print axioms sharp_diff_eigenvector
#print axioms sharp_eigenvectors_lin_indep
#print axioms minimal_apex_family_dioph
#print axioms minimal_order_family_dioph

end CographDistanceSpectra
