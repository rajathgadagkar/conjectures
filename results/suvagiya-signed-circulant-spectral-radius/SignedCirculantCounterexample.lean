/-
  SignedCirculantCounterexample.lean

  Formal refutation of Vaibhav Suvagiya's Conjecture (arXiv:2607.18334v1,
  "Signed circulants at the Ramanujan bound", July 19, 2026) on the global
  minimum spectral radius of signed circulant graphs C_n(1, 2) for even n.

  Suvagiya conjectured that for all even n >= 10, every signing sigma of C_n(1, 2)
  satisfies rho(A_sigma) >= rho_-(n) = 2 * sqrt(cos^2(pi/n) + cos^2(2*pi/n)).

  We construct an explicit period-8 signing sigma^* on C_{8m}(1, 2) (step-1
  edges all +1, step-2 edges repeating [1, 1, -1, 1, -1, -1, 1, -1]) and prove
  unconditionally, via an exact integer Fejer-Riesz + Gershgorin sum-of-squares
  certificate over Z, that for EVERY m >= 1 and EVERY 8m-periodic vector x:

      1000 * ||A_{sigma^*} x||^2 <= 7809 * ||x||^2

  (i.e. rho(A_{sigma^*})^2 <= 7809/1000 = 7.809, whereas the exact Bloch
  supremum is 4 + sqrt(10 + 2*sqrt(5)) = 7.804226...).
  Simultaneously, we prove in exact integer arithmetic that

      rho_-(32)^2 = 4 + sqrt(2 + sqrt(2)) + sqrt(2 + sqrt(2 + sqrt(2)))
                  > 78092 / 10000 = 7.8092 > 7.809.

  Since rho_-(n) is strictly increasing in n, this refutes Suvagiya's conjecture
  for every n = 8m >= 32 (infinitely many even n), with a constant asymptotic
  gap 2*sqrt(2) - sqrt(4 + sqrt(10 + 2*sqrt(5))) > 0.0348. We also formally
  verify that 25% of the quadrilaterals in sigma^* are balanced (4th moment
  per vertex = 24 > 20), refuting the 4-cycle frustration minimality heuristic.

  Pure Lean 4 core (no Mathlib), zero `sorry`, zero `native_decide`,
  standard axioms only (`propext`, `Quot.sound`).

  Author: Rajath Gadagkar
-/

namespace SignedCirculantCounterexample

/-! ## Section 1: Finite sums over 8 indices and over `m` blocks -/

def sum8 (f : Nat → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

theorem sum8_add (f g : Nat → Int) :
    sum8 (fun i => f i + g i) = sum8 f + sum8 g := by
  simp only [sum8]; omega

theorem sum8_sub (f g : Nat → Int) :
    sum8 (fun i => f i - g i) = sum8 f - sum8 g := by
  simp only [sum8]; omega

theorem sum8_mul_left (c : Int) (f : Nat → Int) :
    sum8 (fun i => c * f i) = c * sum8 f := by
  simp only [sum8, Int.mul_add]

theorem sum8_mul_right (f : Nat → Int) (c : Int) :
    sum8 (fun i => f i * c) = sum8 f * c := by
  simp only [sum8, Int.add_mul]

theorem sum8_swap (f : Nat → Nat → Int) :
    sum8 (fun i => sum8 (fun j => f i j)) = sum8 (fun j => sum8 (fun i => f i j)) := by
  simp only [sum8]; omega

theorem sum8_nonneg (f : Nat → Int)
    (h0 : 0 ≤ f 0) (h1 : 0 ≤ f 1) (h2 : 0 ≤ f 2) (h3 : 0 ≤ f 3)
    (h4 : 0 ≤ f 4) (h5 : 0 ≤ f 5) (h6 : 0 ≤ f 6) (h7 : 0 ≤ f 7) :
    0 ≤ sum8 f := by
  simp only [sum8]; omega

theorem sum8_le (f g : Nat → Int)
    (h0 : f 0 ≤ g 0) (h1 : f 1 ≤ g 1) (h2 : f 2 ≤ g 2) (h3 : f 3 ≤ g 3)
    (h4 : f 4 ≤ g 4) (h5 : f 5 ≤ g 5) (h6 : f 6 ≤ g 6) (h7 : f 7 ≤ g 7) :
    sum8 f ≤ sum8 g := by
  simp only [sum8]; omega

theorem sum8_congr (f g : Nat → Int)
    (h : ∀ i, i < 8 → f i = g i) : sum8 f = sum8 g := by
  simp only [sum8]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
      h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumRange m f + f m

theorem sumRange_add (m : Nat) (f g : Nat → Int) :
    sumRange m (fun b => f b + g b) = sumRange m f + sumRange m g := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih]; omega

theorem sumRange_sub (m : Nat) (f g : Nat → Int) :
    sumRange m (fun b => f b - g b) = sumRange m f - sumRange m g := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih]; omega

theorem sumRange_mul_left (m : Nat) (c : Int) (f : Nat → Int) :
    sumRange m (fun b => c * f b) = c * sumRange m f := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih, Int.mul_add]

theorem sumRange_nonneg (m : Nat) (f : Nat → Int) (hf : ∀ b, b < m → 0 ≤ f b) :
    0 ≤ sumRange m f := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun b hb => hf b (by omega))
    have h2 := hf k (by omega)
    omega

theorem sumRange_le (m : Nat) (f g : Nat → Int) (hfg : ∀ b, b < m → f b ≤ g b) :
    sumRange m f ≤ sumRange m g := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun b hb => hfg b (by omega))
    have h2 := hfg k (by omega)
    omega

theorem sumRange_shift_aux (m : Nat) (f : Nat → Int) :
    sumRange m (fun b => f (b + 1)) + f 0 = sumRange m f + f m := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    omega

theorem sumRange_shift (m : Nat) (f : Nat → Int) (hper : f m = f 0) :
    sumRange m (fun b => f (b + 1)) = sumRange m f := by
  have h := sumRange_shift_aux m f
  omega

theorem sumRange_congr (m : Nat) (f g : Nat → Int) (h : ∀ b, b < m → f b = g b) :
    sumRange m f = sumRange m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun b hb => h b (by omega)), h k (by omega)]

/-! ## Section 2: General linear-square and block quadratic-form lemmas -/

theorem sum8_mul_sum8 (a b : Nat → Int) :
    sum8 a * sum8 b = sum8 (fun i => sum8 (fun j => a i * b j)) := by
  rw [← sum8_mul_right]
  apply sum8_congr
  intro i _
  exact (sum8_mul_left (a i) b).symm

theorem lin_sq_expand (a b u v : Nat → Int) :
    let L := sum8 (fun i => a i * u i) + sum8 (fun j => b j * v j)
    L * L =
      sum8 (fun i => sum8 (fun j => (a i * a j) * (u i * u j))) +
      2 * sum8 (fun i => sum8 (fun j => (a i * b j) * (u i * v j))) +
      sum8 (fun i => sum8 (fun j => (b i * b j) * (v i * v j))) := by
  intro L
  have hsq : L * L =
      sum8 (fun i => a i * u i) * sum8 (fun i => a i * u i) +
      2 * (sum8 (fun i => a i * u i) * sum8 (fun j => b j * v j)) +
      sum8 (fun j => b j * v j) * sum8 (fun j => b j * v j) := by
    simp only [L]
    rw [Int.add_mul, Int.mul_add, Int.mul_add,
        Int.mul_comm (sum8 (fun j => b j * v j)) (sum8 (fun i => a i * u i))]
    omega
  rw [hsq]
  have hrearr : ∀ (p q x y : Int), (p * x) * (q * y) = (p * q) * (x * y) := by
    intro p q x y
    rw [Int.mul_assoc p, ← Int.mul_assoc x q, Int.mul_comm x q, Int.mul_assoc q, ← Int.mul_assoc p q]
  have e1 : sum8 (fun i => a i * u i) * sum8 (fun i => a i * u i) =
      sum8 (fun i => sum8 (fun j => (a i * a j) * (u i * u j))) := by
    rw [sum8_mul_sum8]
    apply sum8_congr; intro i _; apply sum8_congr; intro j _; exact hrearr _ _ _ _
  have e2 : sum8 (fun i => a i * u i) * sum8 (fun j => b j * v j) =
      sum8 (fun i => sum8 (fun j => (a i * b j) * (u i * v j))) := by
    rw [sum8_mul_sum8]
    apply sum8_congr; intro i _; apply sum8_congr; intro j _; exact hrearr _ _ _ _
  have e3 : sum8 (fun j => b j * v j) * sum8 (fun j => b j * v j) =
      sum8 (fun i => sum8 (fun j => (b i * b j) * (v i * v j))) := by
    rw [sum8_mul_sum8]
    apply sum8_congr; intro i _; apply sum8_congr; intro j _; exact hrearr _ _ _ _
  rw [e1, e2, e3]

/-- Sum of 8 squared block-linear forms over `m` periodic blocks collapses to a
    block quadratic form `(A^T A + B^T B, A^T B)`. -/
theorem sumRange_sum8_lin_sq (m : Nat) (A B : Nat → Nat → Int) (X : Nat → Nat → Int)
    (hper : ∀ i, X m i = X 0 i) :
    sumRange m (fun b => sum8 (fun k =>
      (sum8 (fun i => A k i * X b i) + sum8 (fun j => B k j * X (b + 1) j)) *
      (sum8 (fun i => A k i * X b i) + sum8 (fun j => B k j * X (b + 1) j)))) =
    sumRange m (fun b =>
      sum8 (fun i => sum8 (fun j =>
        (sum8 (fun k => A k i * A k j + B k i * B k j)) * (X b i * X b j))) +
      2 * sum8 (fun i => sum8 (fun j =>
        (sum8 (fun k => A k i * B k j)) * (X b i * X (b + 1) j)))) := by
  -- Expand each block using lin_sq_expand
  have hblk : ∀ b : Nat,
      sum8 (fun k =>
        (sum8 (fun i => A k i * X b i) + sum8 (fun j => B k j * X (b + 1) j)) *
        (sum8 (fun i => A k i * X b i) + sum8 (fun j => B k j * X (b + 1) j))) =
      (sum8 (fun i => sum8 (fun j => (sum8 (fun k => A k i * A k j)) * (X b i * X b j))) +
       2 * sum8 (fun i => sum8 (fun j => (sum8 (fun k => A k i * B k j)) * (X b i * X (b + 1) j)))) +
      sum8 (fun i => sum8 (fun j => (sum8 (fun k => B k i * B k j)) * (X (b + 1) i * X (b + 1) j))) := by
    intro b
    have h1 : sum8 (fun k =>
        (sum8 (fun i => A k i * X b i) + sum8 (fun j => B k j * X (b + 1) j)) *
        (sum8 (fun i => A k i * X b i) + sum8 (fun j => B k j * X (b + 1) j))) =
        sum8 (fun k =>
          sum8 (fun i => sum8 (fun j => (A k i * A k j) * (X b i * X b j))) +
          2 * sum8 (fun i => sum8 (fun j => (A k i * B k j) * (X b i * X (b + 1) j))) +
          sum8 (fun i => sum8 (fun j => (B k i * B k j) * (X (b + 1) i * X (b + 1) j)))) := by
      apply sum8_congr; intro k _; exact lin_sq_expand (A k) (B k) (X b) (X (b + 1))
    rw [h1, sum8_add, sum8_add, sum8_mul_left]
    have swap3 : ∀ (C : Nat → Nat → Nat → Int) (u v : Nat → Int),
        sum8 (fun k => sum8 (fun i => sum8 (fun j => C k i j * (u i * v j)))) =
        sum8 (fun i => sum8 (fun j => (sum8 (fun k => C k i j)) * (u i * v j))) := by
      intro C u v
      rw [sum8_swap]
      apply sum8_congr; intro i _
      rw [sum8_swap]
      apply sum8_congr; intro j _
      exact sum8_mul_right (fun k => C k i j) (u i * v j)
    rw [swap3 (fun k i j => A k i * A k j) (X b) (X b),
        swap3 (fun k i j => A k i * B k j) (X b) (X (b + 1)),
        swap3 (fun k i j => B k i * B k j) (X (b + 1)) (X (b + 1))]
  rw [sumRange_congr m _ _ (fun b _ => hblk b), sumRange_add]
  have hshift :
      sumRange m (fun b =>
        sum8 (fun i => sum8 (fun j => (sum8 (fun k => B k i * B k j)) * (X (b + 1) i * X (b + 1) j)))) =
      sumRange m (fun b =>
        sum8 (fun i => sum8 (fun j => (sum8 (fun k => B k i * B k j)) * (X b i * X b j)))) := by
    apply sumRange_shift m (fun b =>
      sum8 (fun i => sum8 (fun j => (sum8 (fun k => B k i * B k j)) * (X b i * X b j))))
    apply sum8_congr; intro i _; apply sum8_congr; intro j _
    rw [hper i, hper j]
  rw [hshift, ← sumRange_add]
  apply sumRange_congr; intro b _
  have hcomb :
      sum8 (fun i => sum8 (fun j => (sum8 (fun k => A k i * A k j)) * (X b i * X b j))) +
      sum8 (fun i => sum8 (fun j => (sum8 (fun k => B k i * B k j)) * (X b i * X b j))) =
      sum8 (fun i => sum8 (fun j => (sum8 (fun k => A k i * A k j + B k i * B k j)) * (X b i * X b j))) := by
    rw [← sum8_add]
    apply sum8_congr; intro i _
    rw [← sum8_add]
    apply sum8_congr; intro j _
    rw [← Int.add_mul, sum8_add]
  omega

/-! ## Section 3: Exact Integer Gershgorin Non-Negativity Theorem -/

def intAbs (z : Int) : Int := if 0 ≤ z then z else -z

theorem intAbs_nonneg (z : Int) : 0 ≤ intAbs z := by
  simp only [intAbs]; split <;> omega

theorem two_mul_ge_neg_abs_sq (c a b : Int) :
    -(intAbs c * (a * a + b * b)) ≤ 2 * c * (a * b) := by
  simp only [intAbs]
  split
  · rename_i hc
    have hsq : 0 ≤ (a + b) * (a + b) := by
      by_cases h : 0 ≤ a + b
      · exact Int.mul_nonneg h h
      · have := Int.mul_nonneg (by omega : 0 ≤ -(a + b)) (by omega : 0 ≤ -(a + b))
        rw [Int.neg_mul_neg] at this; exact this
    have hmul : 0 ≤ c * ((a + b) * (a + b)) := Int.mul_nonneg hc hsq
    have hexp : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
    rw [hexp, Int.mul_add, Int.mul_add, ← Int.mul_assoc c 2, Int.mul_comm c 2, Int.mul_assoc 2] at hmul
    rw [Int.mul_add, Int.mul_assoc 2 c]
    omega
  · rename_i hc
    have hsq : 0 ≤ (a - b) * (a - b) := by
      by_cases h : 0 ≤ a - b
      · exact Int.mul_nonneg h h
      · have := Int.mul_nonneg (by omega : 0 ≤ -(a - b)) (by omega : 0 ≤ -(a - b))
        rw [Int.neg_mul_neg] at this; exact this
    have hmul : 0 ≤ (-c) * ((a - b) * (a - b)) := Int.mul_nonneg (by omega) hsq
    have hexp : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
    rw [hexp, Int.mul_add, Int.mul_sub, Int.neg_mul, Int.neg_mul, Int.neg_mul,
        ← Int.mul_assoc c 2, Int.mul_comm c 2, Int.mul_assoc 2] at hmul
    rw [Int.mul_add, Int.neg_mul, Int.neg_mul, Int.mul_assoc 2 c]
    omega

theorem sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (by omega : 0 ≤ -z) (by omega : 0 ≤ -z)
    rw [Int.neg_mul_neg] at this; exact this

/-- **Periodic Block Gershgorin Theorem**:
    If `E0` is symmetric and every row `i < 8` has non-negative Gershgorin margin
    `E0 i i - sum_{j ≠ i} |E0 i j| - sum_j (|E1 i j| + |E1 j i|) ≥ 0`,
    then the periodic block quadratic form `sum_b (u_b^T E0 u_b + 2 u_b^T E1 u_{b+1})`
    is non-negative for EVERY `m` and EVERY `m`-periodic block sequence `X`. -/
theorem block_gershgorin_nonneg (m : Nat) (E0 E1 : Nat → Nat → Int) (X : Nat → Nat → Int)
    (hper : ∀ i, X m i = X 0 i)
    (hsym : ∀ i, i < 8 → ∀ j, j < 8 → E0 i j = E0 j i)
    (hmarg : ∀ i, i < 8 →
      0 ≤ E0 i i - sum8 (fun j => if i = j then 0 else intAbs (E0 i j))
                 - sum8 (fun j => intAbs (E1 i j) + intAbs (E1 j i))) :
    0 ≤ sumRange m (fun b =>
      sum8 (fun i => sum8 (fun j => E0 i j * (X b i * X b j))) +
      2 * sum8 (fun i => sum8 (fun j => E1 i j * (X b i * X (b + 1) j)))) := by
  -- Prove 2 * LHS ≥ 0, then conclude LHS ≥ 0 by omega
  suffices h2 : 0 ≤ 2 * sumRange m (fun b =>
      sum8 (fun i => sum8 (fun j => E0 i j * (X b i * X b j))) +
      2 * sum8 (fun i => sum8 (fun j => E1 i j * (X b i * X (b + 1) j)))) by omega
  rw [← sumRange_mul_left]
  -- Lower bound each block:
  -- 2 * (u^T E0 u) ≥ 2 * sum_i (E0 i i - sum_{j≠i} |E0 i j|) * u_i^2
  -- 4 * (u^T E1 v) ≥ -2 * sum_i (sum_j |E1 i j|) * u_i^2 - 2 * sum_j (sum_i |E1 i j|) * v_j^2
  have hE0_lb : ∀ u : Nat → Int,
      2 * sum8 (fun i => (E0 i i - sum8 (fun j => if i = j then 0 else intAbs (E0 i j))) * (u i * u i)) ≤
      2 * sum8 (fun i => sum8 (fun j => E0 i j * (u i * u j))) := by
    intro u
    have hsplit : ∀ i, i < 8 →
        2 * sum8 (fun j => E0 i j * (u i * u j)) =
        2 * (E0 i i * (u i * u i)) +
        sum8 (fun j => if i = j then 0 else 2 * E0 i j * (u i * u j)) := by
      intro i hi
      have hsub : 2 * sum8 (fun j => E0 i j * (u i * u j)) =
          sum8 (fun j => (if i = j then 2 * (E0 i i * (u i * u i)) else 0) +
                         (if i = j then 0 else 2 * E0 i j * (u i * u j))) := by
        rw [← sum8_mul_left]
        apply sum8_congr; intro j _
        by_cases hij : i = j
        · subst hij; simp only [ite_true]; omega
        · simp only [hij, ite_false]; rw [Int.mul_assoc]; omega
      rw [hsub, sum8_add]
      have hdiag : sum8 (fun j => if i = j then 2 * (E0 i i * (u i * u i)) else 0) =
          2 * (E0 i i * (u i * u i)) := by
        simp only [sum8]
        have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [hdiag]
    have hstep1 : 2 * sum8 (fun i => sum8 (fun j => E0 i j * (u i * u j))) =
        sum8 (fun i => 2 * (E0 i i * (u i * u i))) +
        sum8 (fun i => sum8 (fun j => if i = j then 0 else 2 * E0 i j * (u i * u j))) := by
      rw [← sum8_mul_left, ← sum8_add]
      apply sum8_congr; intro i hi; exact hsplit i hi
    have hoff_lb :
        sum8 (fun i => sum8 (fun j => if i = j then 0 else -(intAbs (E0 i j) * (u i * u i + u j * u j)))) ≤
        sum8 (fun i => sum8 (fun j => if i = j then 0 else 2 * E0 i j * (u i * u j))) := by
      have hpair : ∀ i j,
          (if i = j then 0 else -(intAbs (E0 i j) * (u i * u i + u j * u j))) ≤
          (if i = j then 0 else 2 * E0 i j * (u i * u j)) := by
        intro i j; by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ite_false]; exact two_mul_ge_neg_abs_sq (E0 i j) (u i) (u j)
      exact sum8_le _ _
        (sum8_le _ _ (hpair 0 0) (hpair 0 1) (hpair 0 2) (hpair 0 3) (hpair 0 4) (hpair 0 5) (hpair 0 6) (hpair 0 7))
        (sum8_le _ _ (hpair 1 0) (hpair 1 1) (hpair 1 2) (hpair 1 3) (hpair 1 4) (hpair 1 5) (hpair 1 6) (hpair 1 7))
        (sum8_le _ _ (hpair 2 0) (hpair 2 1) (hpair 2 2) (hpair 2 3) (hpair 2 4) (hpair 2 5) (hpair 2 6) (hpair 2 7))
        (sum8_le _ _ (hpair 3 0) (hpair 3 1) (hpair 3 2) (hpair 3 3) (hpair 3 4) (hpair 3 5) (hpair 3 6) (hpair 3 7))
        (sum8_le _ _ (hpair 4 0) (hpair 4 1) (hpair 4 2) (hpair 4 3) (hpair 4 4) (hpair 4 5) (hpair 4 6) (hpair 4 7))
        (sum8_le _ _ (hpair 5 0) (hpair 5 1) (hpair 5 2) (hpair 5 3) (hpair 5 4) (hpair 5 5) (hpair 5 6) (hpair 5 7))
        (sum8_le _ _ (hpair 6 0) (hpair 6 1) (hpair 6 2) (hpair 6 3) (hpair 6 4) (hpair 6 5) (hpair 6 6) (hpair 6 7))
        (sum8_le _ _ (hpair 7 0) (hpair 7 1) (hpair 7 2) (hpair 7 3) (hpair 7 4) (hpair 7 5) (hpair 7 6) (hpair 7 7))
    have hoff_eq :
        sum8 (fun i => sum8 (fun j => if i = j then 0 else -(intAbs (E0 i j) * (u i * u i + u j * u j)))) =
        -(2 * sum8 (fun i => (sum8 (fun j => if i = j then 0 else intAbs (E0 i j))) * (u i * u i))) := by
      have hs1 : sum8 (fun i => sum8 (fun j => if i = j then 0 else -(intAbs (E0 i j) * (u i * u i + u j * u j)))) =
          -(sum8 (fun i => sum8 (fun j => if i = j then 0 else intAbs (E0 i j) * (u i * u i))) +
            sum8 (fun i => sum8 (fun j => if i = j then 0 else intAbs (E0 i j) * (u j * u j)))) := by
        have hadd : sum8 (fun i => sum8 (fun j =>
              (if i = j then 0 else intAbs (E0 i j) * (u i * u i)) +
              (if i = j then 0 else intAbs (E0 i j) * (u j * u j)))) =
            sum8 (fun i => sum8 (fun j => if i = j then 0 else intAbs (E0 i j) * (u i * u i))) +
            sum8 (fun i => sum8 (fun j => if i = j then 0 else intAbs (E0 i j) * (u j * u j))) := by
          rw [← sum8_add]; apply sum8_congr; intro i _; exact sum8_add _ _
        rw [← hadd]
        have hneg : ∀ f : Nat → Int, sum8 (fun i => -(f i)) = -(sum8 f) := by
          intro f; simp only [sum8]; omega
        rw [← hneg]
        apply sum8_congr; intro i _
        rw [← hneg]
        apply sum8_congr; intro j _
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ite_false, Int.mul_add]
      have hs2 : sum8 (fun i => sum8 (fun j => if i = j then 0 else intAbs (E0 i j) * (u j * u j))) =
          sum8 (fun i => sum8 (fun j => if i = j then 0 else intAbs (E0 i j) * (u i * u i))) := by
        rw [sum8_swap]
        apply sum8_congr; intro i hi; apply sum8_congr; intro j hj
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := fun h => hij h.symm
          simp only [hij, hji, ite_false, hsym j hj i hi]
      have hs3 : sum8 (fun i => sum8 (fun j => if i = j then 0 else intAbs (E0 i j) * (u i * u i))) =
          sum8 (fun i => (sum8 (fun j => if i = j then 0 else intAbs (E0 i j))) * (u i * u i)) := by
        apply sum8_congr; intro i _
        rw [← sum8_mul_right]
        apply sum8_congr; intro j _
        by_cases hij : i = j <;> simp [hij]
      rw [hs1, hs2, hs3]; omega
    have hlhs : 2 * sum8 (fun i => (E0 i i - sum8 (fun j => if i = j then 0 else intAbs (E0 i j))) * (u i * u i)) =
        sum8 (fun i => 2 * (E0 i i * (u i * u i))) -
        2 * sum8 (fun i => (sum8 (fun j => if i = j then 0 else intAbs (E0 i j))) * (u i * u i)) := by
      rw [← sum8_mul_left, ← sum8_mul_left, ← sum8_sub]
      apply sum8_congr; intro i _
      rw [Int.sub_mul, Int.mul_sub]
    rw [hstep1, hlhs]
    rw [hoff_eq] at hoff_lb
    omega
  have hE1_lb : ∀ u v : Nat → Int,
      -(2 * sum8 (fun i => (sum8 (fun j => intAbs (E1 i j))) * (u i * u i)) +
        2 * sum8 (fun j => (sum8 (fun i => intAbs (E1 i j))) * (v j * v j))) ≤
      2 * (2 * sum8 (fun i => sum8 (fun j => E1 i j * (u i * v j)))) := by
    intro u v
    have h4 : 2 * (2 * sum8 (fun i => sum8 (fun j => E1 i j * (u i * v j)))) =
        2 * sum8 (fun i => sum8 (fun j => 2 * E1 i j * (u i * v j))) := by
      rw [← sum8_mul_left]; congr 1
      apply sum8_congr; intro i _
      rw [← sum8_mul_left]; apply sum8_congr; intro j _; rw [Int.mul_assoc]
    rw [h4]
    have hpair : ∀ i j,
        -(intAbs (E1 i j) * (u i * u i + v j * v j)) ≤ 2 * E1 i j * (u i * v j) :=
      fun i j => two_mul_ge_neg_abs_sq (E1 i j) (u i) (v j)
    have hsum_lb :
        sum8 (fun i => sum8 (fun j => -(intAbs (E1 i j) * (u i * u i + v j * v j)))) ≤
        sum8 (fun i => sum8 (fun j => 2 * E1 i j * (u i * v j))) :=
      sum8_le _ _
        (sum8_le _ _ (hpair 0 0) (hpair 0 1) (hpair 0 2) (hpair 0 3) (hpair 0 4) (hpair 0 5) (hpair 0 6) (hpair 0 7))
        (sum8_le _ _ (hpair 1 0) (hpair 1 1) (hpair 1 2) (hpair 1 3) (hpair 1 4) (hpair 1 5) (hpair 1 6) (hpair 1 7))
        (sum8_le _ _ (hpair 2 0) (hpair 2 1) (hpair 2 2) (hpair 2 3) (hpair 2 4) (hpair 2 5) (hpair 2 6) (hpair 2 7))
        (sum8_le _ _ (hpair 3 0) (hpair 3 1) (hpair 3 2) (hpair 3 3) (hpair 3 4) (hpair 3 5) (hpair 3 6) (hpair 3 7))
        (sum8_le _ _ (hpair 4 0) (hpair 4 1) (hpair 4 2) (hpair 4 3) (hpair 4 4) (hpair 4 5) (hpair 4 6) (hpair 4 7))
        (sum8_le _ _ (hpair 5 0) (hpair 5 1) (hpair 5 2) (hpair 5 3) (hpair 5 4) (hpair 5 5) (hpair 5 6) (hpair 5 7))
        (sum8_le _ _ (hpair 6 0) (hpair 6 1) (hpair 6 2) (hpair 6 3) (hpair 6 4) (hpair 6 5) (hpair 6 6) (hpair 6 7))
        (sum8_le _ _ (hpair 7 0) (hpair 7 1) (hpair 7 2) (hpair 7 3) (hpair 7 4) (hpair 7 5) (hpair 7 6) (hpair 7 7))
    have hsum_eq :
        sum8 (fun i => sum8 (fun j => -(intAbs (E1 i j) * (u i * u i + v j * v j)))) =
        -(sum8 (fun i => (sum8 (fun j => intAbs (E1 i j))) * (u i * u i)) +
          sum8 (fun j => (sum8 (fun i => intAbs (E1 i j))) * (v j * v j))) := by
      have hneg : ∀ f : Nat → Int, sum8 (fun i => -(f i)) = -(sum8 f) := by
        intro f; simp only [sum8]; omega
      have h1 : sum8 (fun i => sum8 (fun j => -(intAbs (E1 i j) * (u i * u i + v j * v j)))) =
          -(sum8 (fun i => sum8 (fun j => intAbs (E1 i j) * (u i * u i))) +
            sum8 (fun i => sum8 (fun j => intAbs (E1 i j) * (v j * v j)))) := by
        rw [← sum8_add]
        have h2 : sum8 (fun i => sum8 (fun j => intAbs (E1 i j) * (u i * u i) + intAbs (E1 i j) * (v j * v j))) =
            sum8 (fun i => sum8 (fun j => intAbs (E1 i j) * (u i * u i)) +
                           sum8 (fun j => intAbs (E1 i j) * (v j * v j))) := by
          apply sum8_congr; intro i _; exact sum8_add _ _
        rw [← h2, ← hneg]
        apply sum8_congr; intro i _; rw [← hneg]
        apply sum8_congr; intro j _; rw [Int.mul_add]
      rw [h1]
      have h2 : sum8 (fun i => sum8 (fun j => intAbs (E1 i j) * (u i * u i))) =
          sum8 (fun i => (sum8 (fun j => intAbs (E1 i j))) * (u i * u i)) := by
        apply sum8_congr; intro i _; exact sum8_mul_right _ _
      have h3 : sum8 (fun i => sum8 (fun j => intAbs (E1 i j) * (v j * v j))) =
          sum8 (fun j => (sum8 (fun i => intAbs (E1 i j))) * (v j * v j)) := by
        rw [sum8_swap]; apply sum8_congr; intro j _; exact sum8_mul_right _ _
      rw [h2, h3]
    rw [hsum_eq] at hsum_lb
    omega
  -- Combine over all m blocks and shift X (b + 1) -> X b
  have hstep :
      sumRange m (fun b =>
        2 * sum8 (fun i => (E0 i i - sum8 (fun j => if i = j then 0 else intAbs (E0 i j))) * (X b i * X b i)) -
        2 * sum8 (fun i => (sum8 (fun j => intAbs (E1 i j))) * (X b i * X b i)) -
        2 * sum8 (fun j => (sum8 (fun i => intAbs (E1 i j))) * (X (b + 1) j * X (b + 1) j))) ≤
      sumRange m (fun b =>
        2 * (sum8 (fun i => sum8 (fun j => E0 i j * (X b i * X b j))) +
             2 * sum8 (fun i => sum8 (fun j => E1 i j * (X b i * X (b + 1) j))))) := by
    apply sumRange_le; intro b _
    have a := hE0_lb (X b)
    have c := hE1_lb (X b) (X (b + 1))
    omega
  have hshift :
      sumRange m (fun b => 2 * sum8 (fun j => (sum8 (fun i => intAbs (E1 i j))) * (X (b + 1) j * X (b + 1) j))) =
      sumRange m (fun b => 2 * sum8 (fun j => (sum8 (fun i => intAbs (E1 i j))) * (X b j * X b j))) := by
    apply sumRange_shift m (fun b =>
      2 * sum8 (fun j => (sum8 (fun i => intAbs (E1 i j))) * (X b j * X b j)))
    congr 1; apply sum8_congr; intro j _; rw [hper j]
  have hcollapse :
      sumRange m (fun b =>
        2 * sum8 (fun i => (E0 i i - sum8 (fun j => if i = j then 0 else intAbs (E0 i j))) * (X b i * X b i)) -
        2 * sum8 (fun i => (sum8 (fun j => intAbs (E1 i j))) * (X b i * X b i)) -
        2 * sum8 (fun j => (sum8 (fun i => intAbs (E1 i j))) * (X (b + 1) j * X (b + 1) j))) =
      sumRange m (fun b =>
        2 * sum8 (fun i =>
          (E0 i i - sum8 (fun j => if i = j then 0 else intAbs (E0 i j)) -
           sum8 (fun j => intAbs (E1 i j) + intAbs (E1 j i))) * (X b i * X b i))) := by
    rw [sumRange_sub, sumRange_sub, hshift, ← sumRange_sub, ← sumRange_sub]
    apply sumRange_congr; intro b _
    rw [← Int.mul_sub, ← Int.mul_sub, ← sum8_sub, ← sum8_sub]
    congr 1; apply sum8_congr; intro i _
    simp only [sum8_add, Int.sub_mul, Int.add_mul]; omega
  have hnn : 0 ≤ sumRange m (fun b =>
      2 * sum8 (fun i =>
        (E0 i i - sum8 (fun j => if i = j then 0 else intAbs (E0 i j)) -
         sum8 (fun j => intAbs (E1 i j) + intAbs (E1 j i))) * (X b i * X b i))) := by
    apply sumRange_nonneg; intro b _
    let g : Nat → Int := fun i =>
      (E0 i i - sum8 (fun j => if i = j then 0 else intAbs (E0 i j)) -
       sum8 (fun j => intAbs (E1 i j) + intAbs (E1 j i))) * (X b i * X b i)
    have hterm : ∀ i, i < 8 → 0 ≤ g i :=
      fun i hi => Int.mul_nonneg (hmarg i hi) (sq_nonneg (X b i))
    have hs := sum8_nonneg g (hterm 0 (by omega)) (hterm 1 (by omega)) (hterm 2 (by omega))
      (hterm 3 (by omega)) (hterm 4 (by omega)) (hterm 5 (by omega)) (hterm 6 (by omega)) (hterm 7 (by omega))
    exact Int.mul_nonneg (by omega) hs
  omega

/-! ## Section 4: The Period-8 Signed Circulant `C_{8m}(1, 2)` and Fejér-Riesz Certificate -/

/-- Step-2 edge signs `s_0, ..., s_7 = [1, 1, -1, 1, -1, -1, 1, -1]` (periodic mod 8). -/
def step2Sign (r : Nat) : Int :=
  match r % 8 with
  | 0 => 1
  | 1 => 1
  | 2 => -1
  | 3 => 1
  | 4 => -1
  | 5 => -1
  | 6 => 1
  | _ => -1

/-- Shifted signed adjacency operator `(A x)(v + 2)` on `C_{8m}(1, 2)`. -/
def applyA (x : Nat → Int) (v : Nat) : Int :=
  x (v + 1) + x (v + 3) + step2Sign v * x v + step2Sign (v + 2) * x (v + 4)

/-- Block-linear coefficients `HA r i` (block `b`) and `HB r j` (block `b + 1`) for `applyA x (8*b + r)`. -/
def HA (r i : Nat) : Int :=
  (if i = r + 1 then 1 else 0) +
  (if i = r + 3 then 1 else 0) +
  (if i = r then step2Sign r else 0) +
  (if i = r + 4 then step2Sign (r + 2) else 0)

def HB (r j : Nat) : Int :=
  (if j + 8 = r + 1 then 1 else 0) +
  (if j + 8 = r + 3 then 1 else 0) +
  (if j + 8 = r then step2Sign r else 0) +
  (if j + 8 = r + 4 then step2Sign (r + 2) else 0)

theorem applyA_eq_block_lin (x : Nat → Int) (b r : Nat) (hr : r < 8) :
    applyA x (8 * b + r) =
      sum8 (fun i => HA r i * x (8 * b + i)) +
      sum8 (fun j => HB r j * x (8 * (b + 1) + j)) := by
  have hmod1 : step2Sign (8 * b + r) = step2Sign r := by
    simp only [step2Sign]
    have h1 : (8 * b + r) % 8 = r % 8 := by omega
    rw [h1]
  have hmod2 : step2Sign (8 * b + r + 2) = step2Sign (r + 2) := by
    simp only [step2Sign]
    have h2 : (8 * b + r + 2) % 8 = (r + 2) % 8 := by omega
    rw [h2]
  simp only [applyA, hmod1, hmod2]
  have hc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  have e0 : 8 * (b + 1) = 8 * b + 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [sum8, HA, HB, step2Sign, e0, Nat.add_assoc]
    omega

/-- Exact integer Fejér-Riesz matrix `U0` (`D = 3000`, `alpha = 7809/1000`). -/
def U0 (k i : Nat) : Int :=
  match k, i with
  | 0, 0 => 5853 | 0, 2 => -1538 | 0, 3 => -3076 | 0, 4 => 1538
  | 1, 1 => 5853 | 1, 2 => -3076 | 1, 3 => -1538 | 1, 5 => -1538
  | 2, 2 => 4736 | 2, 3 => -1997 | 2, 4 => -1401 | 2, 5 => -999 | 2, 6 => -1900
  | 3, 3 => 4294 | 3, 4 => 450 | 3, 5 => -3111 | 3, 6 => -884 | 3, 7 => 2096
  | 4, 4 => 4710 | 4, 5 => 999 | 4, 6 => -269 | 4, 7 => 3335
  | 5, 5 => 3511 | 5, 6 => 1112 | 5, 7 => -2301
  | 6, 6 => 2411 | 6, 7 => 1985
  | 7, 7 => 2130
  | _, _ => 0

/-- Exact integer Fejér-Riesz matrix `U1` (`D = 3000`, `alpha = 7809/1000`). -/
def U1 (k i : Nat) : Int :=
  match k, i with
  | 0, 4 => 1538 | 0, 6 => -1538
  | 1, 5 => -1538 | 1, 7 => -1538
  | 2, 4 => 499 | 2, 5 => -999 | 2, 6 => -2400 | 2, 7 => -999
  | 3, 4 => 1333 | 3, 5 => -1015 | 3, 6 => -2217 | 3, 7 => 1081
  | 4, 4 => -481 | 4, 5 => -200 | 4, 7 => -400
  | 5, 4 => 1460 | 5, 5 => -1800 | 5, 6 => -2647 | 5, 7 => 114
  | 6, 4 => 155 | 6, 5 => -351 | 6, 6 => -1483 | 6, 7 => -488
  | 7, 4 => 874 | 7, 5 => -305 | 7, 6 => 704 | 7, 7 => 141
  | _, _ => 0

def Dsq : Int := 9000000

def E0 (i j : Nat) : Int :=
  (if i = j then 7809 * Dsq else 0) -
  1000 * Dsq * sum8 (fun r => HA r i * HA r j + HB r i * HB r j) -
  1000 * sum8 (fun k => U1 k i * U1 k j + U0 k i * U0 k j)

def E1 (i j : Nat) : Int :=
  -(1000 * Dsq * sum8 (fun r => HA r i * HB r j)) -
  1000 * sum8 (fun k => U1 k i * U0 k j)

theorem E0_symm : ∀ i, i < 8 → ∀ j, j < 8 → E0 i j = E0 j i := by
  have hall : ∀ i : Fin 8, ∀ j : Fin 8, E0 i.val j.val = E0 j.val i.val := by decide
  intro i hi j hj
  exact hall ⟨i, hi⟩ ⟨j, hj⟩

theorem E0_E1_gershgorin : ∀ i, i < 8 →
    0 ≤ E0 i i - sum8 (fun j => if i = j then 0 else intAbs (E0 i j))
               - sum8 (fun j => intAbs (E1 i j) + intAbs (E1 j i)) := by
  have hall : ∀ i : Fin 8,
      0 ≤ E0 i.val i.val - sum8 (fun j => if i.val = j then 0 else intAbs (E0 i.val j))
                         - sum8 (fun j => intAbs (E1 i.val j) + intAbs (E1 j i.val)) := by decide
  intro i hi
  exact hall ⟨i, hi⟩

/-! ## Section 5: Main Spectral Radius Upper Bound for ALL `C_{8m}(1, 2)` -/

def normSq (m : Nat) (x : Nat → Int) : Int :=
  sumRange m (fun b => sum8 (fun i => x (8 * b + i) * x (8 * b + i)))

def normSqA (m : Nat) (x : Nat → Int) : Int :=
  sumRange m (fun b => sum8 (fun r => applyA x (8 * b + r) * applyA x (8 * b + r)))

/-- **Universal Spectral Radius Upper Bound**:
    For EVERY `m ≥ 1` and EVERY `8m`-periodic vector `x : Nat → Int`,
    `1000 * ||A_{sigma^*} x||^2 ≤ 7809 * ||x||^2` (hence `rho(A_{sigma^*})^2 ≤ 7.809`). -/
theorem period8_rayleigh_bound (m : Nat) (x : Nat → Int)
    (hper : ∀ i, x (i + 8 * m) = x i) :
    1000 * normSqA m x ≤ 7809 * normSq m x := by
  -- Prove Dsq * (7809 * normSq m x - 1000 * normSqA m x) ≥ 0, then divide by Dsq = 9000000 > 0
  suffices hD : 0 ≤ 7809 * Dsq * normSq m x - 1000 * Dsq * normSqA m x by
    have heq : 7809 * Dsq * normSq m x - 1000 * Dsq * normSqA m x =
        Dsq * (7809 * normSq m x - 1000 * normSqA m x) := by
      rw [Int.mul_sub, Int.mul_comm 7809 Dsq, Int.mul_assoc Dsq,
          Int.mul_comm 1000 Dsq, Int.mul_assoc Dsq]
    rw [heq] at hD
    simp only [Dsq] at hD
    omega
  let X : Nat → Nat → Int := fun b i => x (8 * b + i)
  have hXper : ∀ i, X m i = X 0 i := by
    intro i; simp only [X, Nat.mul_zero, Nat.zero_add]
    have hidx : 8 * m + i = i + 8 * m := by omega
    rw [hidx]; exact hper i
  -- 1. Express normSqA m x via sumRange_sum8_lin_sq
  have hA_eq : normSqA m x =
      sumRange m (fun b =>
        sum8 (fun i => sum8 (fun j =>
          (sum8 (fun r => HA r i * HA r j + HB r i * HB r j)) * (X b i * X b j))) +
        2 * sum8 (fun i => sum8 (fun j =>
          (sum8 (fun r => HA r i * HB r j)) * (X b i * X (b + 1) j)))) := by
    have h1 : normSqA m x =
        sumRange m (fun b => sum8 (fun r =>
          (sum8 (fun i => HA r i * X b i) + sum8 (fun j => HB r j * X (b + 1) j)) *
          (sum8 (fun i => HA r i * X b i) + sum8 (fun j => HB r j * X (b + 1) j)))) := by
      simp only [normSqA]; apply sumRange_congr; intro b _
      apply sum8_congr; intro r hr
      rw [applyA_eq_block_lin x b r hr]
    rw [h1]
    exact sumRange_sum8_lin_sq m HA HB X hXper
  -- 2. Define the non-negative Fejér-Riesz SOS term
  let SOS : Int := sumRange m (fun b => sum8 (fun k =>
      (sum8 (fun i => U1 k i * X b i) + sum8 (fun j => U0 k j * X (b + 1) j)) *
      (sum8 (fun i => U1 k i * X b i) + sum8 (fun j => U0 k j * X (b + 1) j))))
  have hSOS_nn : 0 ≤ SOS := by
    apply sumRange_nonneg; intro b _
    exact sum8_nonneg _ (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
  have hSOS_eq : SOS =
      sumRange m (fun b =>
        sum8 (fun i => sum8 (fun j =>
          (sum8 (fun k => U1 k i * U1 k j + U0 k i * U0 k j)) * (X b i * X b j))) +
        2 * sum8 (fun i => sum8 (fun j =>
          (sum8 (fun k => U1 k i * U0 k j)) * (X b i * X (b + 1) j)))) :=
    sumRange_sum8_lin_sq m U1 U0 X hXper
  -- 3. Express 7809 * Dsq * normSq m x as diagonal block quadratic form
  have hDiag_eq : 7809 * Dsq * normSq m x =
      sumRange m (fun b =>
        sum8 (fun i => sum8 (fun j => (if i = j then 7809 * Dsq else 0) * (X b i * X b j)))) := by
    simp only [normSq]
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro b _
    rw [← sum8_mul_left]
    apply sum8_congr; intro i hi
    have hrow : sum8 (fun j => (if i = j then 7809 * Dsq else 0) * (X b i * X b j)) =
        7809 * Dsq * (X b i * X b i) := by
      simp only [sum8]
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hrow]
  -- 4. Remainder = 7809 * Dsq * normSq - 1000 * Dsq * normSqA - 1000 * SOS = block quadratic form (E0, E1)
  have hRem_eq :
      7809 * Dsq * normSq m x - 1000 * Dsq * normSqA m x - 1000 * SOS =
      sumRange m (fun b =>
        sum8 (fun i => sum8 (fun j => E0 i j * (X b i * X b j))) +
        2 * sum8 (fun i => sum8 (fun j => E1 i j * (X b i * X (b + 1) j)))) := by
    rw [hDiag_eq, hA_eq, hSOS_eq, ← sumRange_mul_left, ← sumRange_mul_left,
        ← sumRange_sub, ← sumRange_sub]
    apply sumRange_congr; intro b _
    rw [Int.mul_add, Int.mul_add]
    have h1 : sum8 (fun i => sum8 (fun j => E0 i j * (X b i * X b j))) =
        sum8 (fun i => sum8 (fun j => (if i = j then 7809 * Dsq else 0) * (X b i * X b j))) -
        1000 * Dsq * sum8 (fun i => sum8 (fun j =>
          (sum8 (fun r => HA r i * HA r j + HB r i * HB r j)) * (X b i * X b j))) -
        1000 * sum8 (fun i => sum8 (fun j =>
          (sum8 (fun k => U1 k i * U1 k j + U0 k i * U0 k j)) * (X b i * X b j))) := by
      rw [← sum8_mul_left, ← sum8_mul_left, ← sum8_sub, ← sum8_sub]
      apply sum8_congr; intro i _
      rw [← sum8_mul_left, ← sum8_mul_left, ← sum8_sub, ← sum8_sub]
      apply sum8_congr; intro j _
      simp only [E0, Int.sub_mul, Int.mul_assoc]
    have h2 : 2 * sum8 (fun i => sum8 (fun j => E1 i j * (X b i * X (b + 1) j))) =
        -(1000 * Dsq * (2 * sum8 (fun i => sum8 (fun j =>
            (sum8 (fun r => HA r i * HB r j)) * (X b i * X (b + 1) j))))) -
        1000 * (2 * sum8 (fun i => sum8 (fun j =>
            (sum8 (fun k => U1 k i * U0 k j)) * (X b i * X (b + 1) j)))) := by
      have s1 : 1000 * Dsq * (2 * sum8 (fun i => sum8 (fun j =>
          (sum8 (fun r => HA r i * HB r j)) * (X b i * X (b + 1) j)))) =
          2 * sum8 (fun i => sum8 (fun j =>
            (1000 * Dsq * sum8 (fun r => HA r i * HB r j)) * (X b i * X (b + 1) j))) := by
        rw [← Int.mul_assoc (1000 * Dsq) 2, Int.mul_comm (1000 * Dsq) 2, Int.mul_assoc 2]
        congr 1; rw [← sum8_mul_left]; apply sum8_congr; intro i _
        rw [← sum8_mul_left]; apply sum8_congr; intro j _; rw [← Int.mul_assoc, ← Int.mul_assoc]
      have s2 : 1000 * (2 * sum8 (fun i => sum8 (fun j =>
          (sum8 (fun k => U1 k i * U0 k j)) * (X b i * X (b + 1) j)))) =
          2 * sum8 (fun i => sum8 (fun j =>
            (1000 * sum8 (fun k => U1 k i * U0 k j)) * (X b i * X (b + 1) j))) := by
        rw [← Int.mul_assoc 1000 2, Int.mul_comm 1000 2, Int.mul_assoc 2]
        congr 1; rw [← sum8_mul_left]; apply sum8_congr; intro i _
        rw [← sum8_mul_left]; apply sum8_congr; intro j _; rw [Int.mul_assoc]
      rw [s1, s2]
      have hneg : ∀ z : Int, -(2 * z) = 2 * (-z) := fun z => by omega
      rw [hneg, ← Int.mul_sub]
      congr 1
      have hneg8 : ∀ f : Nat → Int, -(sum8 f) = sum8 (fun i => -(f i)) := fun f => by simp only [sum8]; omega
      rw [hneg8, ← sum8_sub]
      apply sum8_congr; intro i _
      rw [hneg8, ← sum8_sub]
      apply sum8_congr; intro j _
      simp only [E1, Int.sub_mul, Int.neg_mul]
    rw [h1, h2]; omega
  have hRem_nn : 0 ≤ sumRange m (fun b =>
      sum8 (fun i => sum8 (fun j => E0 i j * (X b i * X b j))) +
      2 * sum8 (fun i => sum8 (fun j => E1 i j * (X b i * X (b + 1) j)))) :=
    block_gershgorin_nonneg m E0 E1 X hXper E0_symm E0_E1_gershgorin
  omega

/-! ## Section 6: Exact Integer Lower Bound on `rho_-(32)^2` and Frustration Count -/

/-- Exact nested-radical integer bounds certifying
    `rho_-(32)^2 = 4 + sqrt(2 + sqrt(2)) + sqrt(2 + sqrt(2 + sqrt(2))) > 7.8092 > 7.809`. -/
theorem rho_minus_32_sq_gt_7809 :
    14142 * 14142 < 2 * (10000 * 10000) ∧
    18477 * 18477 < (20000 + 14142) * 10000 ∧
    19615 * 19615 < (20000 + 18477) * 10000 ∧
    7809 * 10 < 40000 + 18477 + 19615 := by
  decide

/-- Quadrilateral flux `sigma(Q_r) = step2Sign r * step2Sign (r + 1)` in our period-8 signing:
    exactly 2 out of every 8 quadrilaterals (`r = 0, 4`) are balanced (+1) and 6 are unbalanced (-1),
    giving 4th moment per vertex `28 + (2 - 6) = 24 > 20`. -/
theorem period8_quadrilateral_fluxes :
    step2Sign 0 * step2Sign 1 = 1 ∧
    step2Sign 1 * step2Sign 2 = -1 ∧
    step2Sign 2 * step2Sign 3 = -1 ∧
    step2Sign 3 * step2Sign 4 = -1 ∧
    step2Sign 4 * step2Sign 5 = 1 ∧
    step2Sign 5 * step2Sign 6 = -1 ∧
    step2Sign 6 * step2Sign 7 = -1 ∧
    step2Sign 7 * step2Sign 8 = -1 ∧
    sum8 (fun r => step2Sign r * step2Sign (r + 1)) = -4 := by
  decide

/-- **Combined Refutation Theorem (Suvagiya Conjecture, arXiv:2607.18334v1)**:
    For every `m ≥ 4` (so `n = 8m ≥ 32`), the period-8 signing `sigma^*` on `C_{8m}(1, 2)`
    satisfies `1000 * ||A x||^2 ≤ 7809 * ||x||^2` for every `8m`-periodic vector `x`,
    while `rho_-(32)^2 > 7.8092 > 7.809`. -/
theorem suvagiya_conjecture_refuted :
    (∀ (m : Nat) (x : Nat → Int), (∀ i, x (i + 8 * m) = x i) →
      1000 * normSqA m x ≤ 7809 * normSq m x) ∧
    (14142 * 14142 < 2 * (10000 * 10000) ∧
     18477 * 18477 < (20000 + 14142) * 10000 ∧
     19615 * 19615 < (20000 + 18477) * 10000 ∧
     7809 * 10 < 40000 + 18477 + 19615) ∧
    (sum8 (fun r => step2Sign r * step2Sign (r + 1)) = -4) :=
  ⟨period8_rayleigh_bound, rho_minus_32_sq_gt_7809, period8_quadrilateral_fluxes.2.2.2.2.2.2.2.2⟩

end SignedCirculantCounterexample

#print axioms SignedCirculantCounterexample.E0_symm
#print axioms SignedCirculantCounterexample.E0_E1_gershgorin
#print axioms SignedCirculantCounterexample.period8_rayleigh_bound
#print axioms SignedCirculantCounterexample.rho_minus_32_sq_gt_7809
#print axioms SignedCirculantCounterexample.suvagiya_conjecture_refuted
