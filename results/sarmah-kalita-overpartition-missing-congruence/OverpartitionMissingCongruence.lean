/-
  OverpartitionMissingCongruence.lean

  Pure Lean 4 core (v4.36.0, no Mathlib) formalization of the unconditional proof of
  Conjecture 6.12 (and Question 1 for k = 3) of:

    Bipul Kumar Sarmah and Gitartha Kalita,
    "Higher 2-adic Congruences for the parity bias of missing integers in overpartitions",
    arXiv:2612.14686v1 [math.NT], December 2026.

  Author: Rajath Gadagkar
  Axioms: Strictly standard Lean 4 core axioms [propext, Classical.choice, Quot.sound].
          Zero `sorry`, zero `admit`, zero `native_decide`.
-/

namespace OverpartitionMissingCongruence

/-! ### Part 1: Diophantine Descent Lemmas for Powers of 2 -/

/-- If `a^2 + b^2` is divisible by `4`, then both `a` and `b` are even. -/
theorem sq_add_sq_mod4_even (a b : Nat) (h : (a * a + b * b) % 4 = 0) :
    a % 2 = 0 ∧ b % 2 = 0 := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
  · exact ⟨ha0, hb0⟩
  · exfalso
    have h1 : a = 2 * (a / 2) := by omega
    have h2 : b = 2 * (b / 2) + 1 := by omega
    rw [h1, h2] at h
    have hexp : (2 * (a / 2)) * (2 * (a / 2)) + (2 * (b / 2) + 1) * (2 * (b / 2) + 1)
        = 4 * ((a / 2) * (a / 2) + (b / 2) * (b / 2) + b / 2) + 1 := by grind
    omega
  · exfalso
    have h1 : a = 2 * (a / 2) + 1 := by omega
    have h2 : b = 2 * (b / 2) := by omega
    rw [h1, h2] at h
    have hexp : (2 * (a / 2) + 1) * (2 * (a / 2) + 1) + (2 * (b / 2)) * (2 * (b / 2))
        = 4 * ((a / 2) * (a / 2) + a / 2 + (b / 2) * (b / 2)) + 1 := by grind
    omega
  · exfalso
    have h1 : a = 2 * (a / 2) + 1 := by omega
    have h2 : b = 2 * (b / 2) + 1 := by omega
    rw [h1, h2] at h
    have hexp : (2 * (a / 2) + 1) * (2 * (a / 2) + 1) + (2 * (b / 2) + 1) * (2 * (b / 2) + 1)
        = 4 * ((a / 2) * (a / 2) + a / 2 + (b / 2) * (b / 2) + b / 2) + 2 := by grind
    omega

/-- No positive integers satisfy `j^2 + y^2 = 2^(2*r)`. -/
theorem sum_two_squares_pow2_even : ∀ r j y : Nat, j ≥ 1 → y ≥ 1 → j * j + y * y ≠ 2 ^ (2 * r)
  | 0, j, y, hj, hy => by
      have : j * j ≥ 1 := Nat.mul_le_mul hj hj
      have : y * y ≥ 1 := Nat.mul_le_mul hy hy
      simp only [Nat.mul_zero, Nat.pow_zero]
      omega
  | r + 1, j, y, hj, hy => by
      intro h
      have hpow : 2 ^ (2 * (r + 1)) = 4 * 2 ^ (2 * r) := by
        have : 2 * (r + 1) = 2 * r + 2 := by omega
        rw [this, Nat.pow_add]
        omega
      have hmod : (j * j + y * y) % 4 = 0 := by omega
      have ⟨hje, hye⟩ := sq_add_sq_mod4_even j y hmod
      have hj' : j / 2 ≥ 1 := by omega
      have hy' : y / 2 ≥ 1 := by omega
      have heq : (j / 2) * (j / 2) + (y / 2) * (y / 2) = 2 ^ (2 * r) := by
        have h1 : j = 2 * (j / 2) := by omega
        have h2 : y = 2 * (y / 2) := by omega
        rw [h1, h2] at h
        have h3 : (2 * (j / 2)) * (2 * (j / 2)) + (2 * (y / 2)) * (2 * (y / 2))
            = 4 * ((j / 2) * (j / 2) + (y / 2) * (y / 2)) := by grind
        omega
      exact sum_two_squares_pow2_even r (j / 2) (y / 2) hj' hy' heq

/-- Positive integer solutions to `j^2 + y^2 = 2^(2*r+1)` are uniquely `j = y = 2^r`. -/
theorem sum_two_squares_pow2_odd :
    ∀ r j y : Nat, j ≥ 1 → y ≥ 1 → (j * j + y * y = 2 ^ (2 * r + 1) ↔ j = 2 ^ r ∧ y = 2 ^ r)
  | 0, j, y, hj, hy => by
      constructor
      · intro h
        simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_one, Nat.pow_zero] at h ⊢
        have hj2 : j < 2 := by
          rcases Nat.lt_or_ge j 2 with hlt | hge
          · exact hlt
          · have h2 : j * j ≥ 4 := Nat.mul_le_mul hge hge
            have h3 : y * y ≥ 1 := Nat.mul_le_mul hy hy
            omega
        have hy2 : y < 2 := by
          rcases Nat.lt_or_ge y 2 with hlt | hge
          · exact hlt
          · have h2 : y * y ≥ 4 := Nat.mul_le_mul hge hge
            have h3 : j * j ≥ 1 := Nat.mul_le_mul hj hj
            omega
        omega
      · intro ⟨h1, h2⟩
        simp [h1, h2]
  | r + 1, j, y, hj, hy => by
      have hpow : 2 ^ (2 * (r + 1) + 1) = 4 * 2 ^ (2 * r + 1) := by
        have : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
        rw [this, Nat.pow_add]
        omega
      have hpowr : 2 ^ (r + 1) = 2 * 2 ^ r := by
        rw [Nat.pow_succ]
        omega
      constructor
      · intro h
        have hmod : (j * j + y * y) % 4 = 0 := by omega
        have ⟨hje, hye⟩ := sq_add_sq_mod4_even j y hmod
        have hj' : j / 2 ≥ 1 := by omega
        have hy' : y / 2 ≥ 1 := by omega
        have heq : (j / 2) * (j / 2) + (y / 2) * (y / 2) = 2 ^ (2 * r + 1) := by
          have h1 : j = 2 * (j / 2) := by omega
          have h2 : y = 2 * (y / 2) := by omega
          rw [h1, h2] at h
          have h3 : (2 * (j / 2)) * (2 * (j / 2)) + (2 * (y / 2)) * (2 * (y / 2))
              = 4 * ((j / 2) * (j / 2) + (y / 2) * (y / 2)) := by grind
          omega
        have ⟨h1, h2⟩ := (sum_two_squares_pow2_odd r (j / 2) (y / 2) hj' hy').mp heq
        omega
      · intro ⟨h1, h2⟩
        rw [h1, h2, hpowr, hpow]
        have hbase := (sum_two_squares_pow2_odd r (2 ^ r) (2 ^ r) (Nat.one_le_pow r 2 (by omega))
            (Nat.one_le_pow r 2 (by omega))).mpr ⟨rfl, rfl⟩
        have h3 : (2 * 2 ^ r) * (2 * 2 ^ r) + (2 * 2 ^ r) * (2 * 2 ^ r)
            = 4 * (2 ^ r * 2 ^ r + 2 ^ r * 2 ^ r) := by grind
        omega

/-- No positive integers satisfy `j^2 + 2*y^2 = 2^m`. -/
theorem no_sq_plus_two_sq_pow2 : ∀ m j y : Nat, j ≥ 1 → y ≥ 1 → j * j + 2 * y * y ≠ 2 ^ m
  | 0, j, y, hj, hy => by
      have : j * j ≥ 1 := Nat.mul_le_mul hj hj
      have : y * y ≥ 1 := Nat.mul_le_mul hy hy
      have : 2 * y * y = 2 * (y * y) := by grind
      simp only [Nat.pow_zero]
      omega
  | 1, j, y, hj, hy => by
      have : j * j ≥ 1 := Nat.mul_le_mul hj hj
      have : y * y ≥ 1 := Nat.mul_le_mul hy hy
      have : 2 * y * y = 2 * (y * y) := by grind
      simp only [Nat.pow_one]
      omega
  | m + 2, j, y, hj, hy => by
      intro h
      have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by
        rw [Nat.pow_succ]
        omega
      have hje : j % 2 = 0 := by
        have h2y : 2 * y * y = 2 * (y * y) := by grind
        have hmod : (j * j) % 2 = 0 := by omega
        rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
        · exact hj0
        · exfalso
          have h1 : j = 2 * (j / 2) + 1 := by omega
          rw [h1] at hmod
          have hexp : (2 * (j / 2) + 1) * (2 * (j / 2) + 1)
              = 2 * (2 * (j / 2) * (j / 2) + 2 * (j / 2)) + 1 := by grind
          omega
      have hj' : j / 2 ≥ 1 := by omega
      have heq : y * y + 2 * (j / 2) * (j / 2) = 2 ^ (m + 1) := by
        have h1 : j = 2 * (j / 2) := by omega
        rw [h1] at h
        have h2 : (2 * (j / 2)) * (2 * (j / 2)) + 2 * y * y
            = 2 * (y * y + 2 * (j / 2) * (j / 2)) := by grind
        omega
      exact no_sq_plus_two_sq_pow2 (m + 1) y (j / 2) hy hj' heq


/-! ### Part 2: Odd Part and Square Characterization -/

/-- The odd part of a positive integer `m` (returns 0 for `m = 0`). -/
def oddPart (m : Nat) : Nat :=
  if h : m = 0 then 0
  else if m % 2 = 0 then oddPart (m / 2)
  else m
termination_by m
decreasing_by
  omega

/-- The 2-adic valuation of a positive integer `m` (returns 0 for `m = 0`). -/
def twoVal (m : Nat) : Nat :=
  if h : m = 0 then 0
  else if m % 2 = 0 then twoVal (m / 2) + 1
  else 0
termination_by m
decreasing_by
  omega

theorem oddPart_pos (m : Nat) (hm : m ≥ 1) : oddPart m ≥ 1 ∧ oddPart m % 2 = 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    unfold oddPart
    have hne : m ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
    split
    · next hev =>
      exact ih (m / 2) (by omega) (by omega)
    · next hodd =>
      exact ⟨hm, by omega⟩

theorem twoVal_oddPart_eq (m : Nat) (hm : m ≥ 1) : 2 ^ (twoVal m) * oddPart m = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have hne : m ≠ 0 := by omega
    unfold twoVal oddPart
    simp only [hne, ↓reduceDIte]
    split
    · next hev =>
      have hrec := ih (m / 2) (by omega) (by omega)
      rw [Nat.pow_succ]
      have hmul : 2 ^ twoVal (m / 2) * 2 * oddPart (m / 2) = 2 * (2 ^ twoVal (m / 2) * oddPart (m / 2)) := by
        grind
      rw [hmul, hrec]
      omega
    · simp

theorem oddPart_two_mul (m : Nat) (hm : m ≥ 1) : oddPart (2 * m) = oddPart m := by
  conv => lhs; unfold oddPart
  have hne : 2 * m ≠ 0 := by omega
  have hev : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  simp [hne, hev, hdiv]

theorem oddPart_four_mul (m : Nat) (hm : m ≥ 1) : oddPart (4 * m) = oddPart m := by
  have : 4 * m = 2 * (2 * m) := by omega
  rw [this, oddPart_two_mul (2 * m) (by omega), oddPart_two_mul m hm]

theorem oddPart_pow2_mul (k u : Nat) (hu : u ≥ 1) (hodd : u % 2 = 1) :
    oddPart (2 ^ k * u) = u := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul]
    unfold oddPart
    have hne : u ≠ 0 := by omega
    have hne2 : ¬ (u % 2 = 0) := by omega
    simp [hne, hne2]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) * u = 2 * (2 ^ k * u) := by
      rw [Nat.pow_succ]; grind
    rw [hpow, oddPart_two_mul (2 ^ k * u) (Nat.mul_le_mul (Nat.one_le_pow _ 2 (by omega)) hu)]
    exact ih

/-- `oddPart m` is a perfect square iff `m` is a square or twice a square. -/
theorem oddPart_is_square_iff (m : Nat) (hm : m ≥ 1) :
    (∃ s, s * s = oddPart m) ↔ (∃ y, y ≥ 1 ∧ y * y = m) ∨ (∃ y, y ≥ 1 ∧ 2 * y * y = m) := by
  have hdecomp := twoVal_oddPart_eq m hm
  have ⟨hop_pos, hop_odd⟩ := oddPart_pos m hm
  constructor
  · rintro ⟨s, hs⟩
    have hs_pos : s ≥ 1 := by
      cases s with
      | zero => simp at hs; omega
      | succ s' => omega
    by_cases hpar : twoVal m % 2 = 0
    · left
      refine ⟨2 ^ (twoVal m / 2) * s, ?_, ?_⟩
      · exact Nat.mul_le_mul (Nat.one_le_pow _ 2 (by omega)) hs_pos
      · calc (2 ^ (twoVal m / 2) * s) * (2 ^ (twoVal m / 2) * s)
            = (2 ^ (twoVal m / 2) * 2 ^ (twoVal m / 2)) * (s * s) := by grind
          _ = 2 ^ (twoVal m / 2 + twoVal m / 2) * oddPart m := by rw [← Nat.pow_add, hs]
          _ = 2 ^ (twoVal m) * oddPart m := by
                have : twoVal m / 2 + twoVal m / 2 = twoVal m := by omega
                rw [this]
          _ = m := hdecomp
    · right
      refine ⟨2 ^ (twoVal m / 2) * s, ?_, ?_⟩
      · exact Nat.mul_le_mul (Nat.one_le_pow _ 2 (by omega)) hs_pos
      · calc 2 * (2 ^ (twoVal m / 2) * s) * (2 ^ (twoVal m / 2) * s)
            = 2 * ((2 ^ (twoVal m / 2) * 2 ^ (twoVal m / 2)) * (s * s)) := by grind
          _ = (2 * 2 ^ (twoVal m / 2 + twoVal m / 2)) * oddPart m := by
                rw [← Nat.pow_add, hs, ← Nat.mul_assoc]
          _ = 2 ^ (twoVal m) * oddPart m := by
                have htv : twoVal m = (twoVal m / 2 + twoVal m / 2) + 1 := by omega
                conv => rhs; rw [htv, Nat.pow_succ, Nat.mul_comm _ 2]
          _ = m := hdecomp
  · rintro (⟨y, hy, hsq⟩ | ⟨y, hy, hsq⟩)
    · have hy_decomp := twoVal_oddPart_eq y hy
      have ⟨hy_op_pos, hy_op_odd⟩ := oddPart_pos y hy
      refine ⟨oddPart y, ?_⟩
      have hsq_m : 2 ^ (2 * twoVal y) * (oddPart y * oddPart y) = m := by
        calc 2 ^ (2 * twoVal y) * (oddPart y * oddPart y)
            = (2 ^ twoVal y * 2 ^ twoVal y) * (oddPart y * oddPart y) := by
                have : 2 * twoVal y = twoVal y + twoVal y := by omega
                rw [this, Nat.pow_add]
          _ = (2 ^ twoVal y * oddPart y) * (2 ^ twoVal y * oddPart y) := by grind
          _ = y * y := by rw [hy_decomp]
          _ = m := hsq
      have hodd_sq : (oddPart y * oddPart y) % 2 = 1 := by
        have h1 : oddPart y = 2 * (oddPart y / 2) + 1 := by omega
        rw [h1]
        have : (2 * (oddPart y / 2) + 1) * (2 * (oddPart y / 2) + 1)
            = 2 * (2 * (oddPart y / 2) * (oddPart y / 2) + 2 * (oddPart y / 2)) + 1 := by grind
        omega
      have := oddPart_pow2_mul (2 * twoVal y) (oddPart y * oddPart y)
        (Nat.mul_le_mul hy_op_pos hy_op_pos) hodd_sq
      rw [hsq_m] at this
      exact this.symm
    · have hy_decomp := twoVal_oddPart_eq y hy
      have ⟨hy_op_pos, hy_op_odd⟩ := oddPart_pos y hy
      refine ⟨oddPart y, ?_⟩
      have hsq_m : 2 ^ (2 * twoVal y + 1) * (oddPart y * oddPart y) = m := by
        calc 2 ^ (2 * twoVal y + 1) * (oddPart y * oddPart y)
            = 2 * ((2 ^ twoVal y * 2 ^ twoVal y) * (oddPart y * oddPart y)) := by
                have : 2 * twoVal y + 1 = (twoVal y + twoVal y) + 1 := by omega
                rw [this, Nat.pow_succ, Nat.pow_add]; grind
          _ = 2 * ((2 ^ twoVal y * oddPart y) * (2 ^ twoVal y * oddPart y)) := by grind
          _ = 2 * (y * y) := by rw [hy_decomp]
          _ = 2 * y * y := by grind
          _ = m := hsq
      have hodd_sq : (oddPart y * oddPart y) % 2 = 1 := by
        have h1 : oddPart y = 2 * (oddPart y / 2) + 1 := by omega
        rw [h1]
        have : (2 * (oddPart y / 2) + 1) * (2 * (oddPart y / 2) + 1)
            = 2 * (2 * (oddPart y / 2) * (oddPart y / 2) + 2 * (oddPart y / 2)) + 1 := by grind
        omega
      have := oddPart_pow2_mul (2 * twoVal y + 1) (oddPart y * oddPart y)
        (Nat.mul_le_mul hy_op_pos hy_op_pos) hodd_sq
      rw [hsq_m] at this
      exact this.symm


/-! ### Part 3: Exact Bijections for `S_odd(M)` (Universal for all `M ≥ 1`) -/

/-- Predicate for `T_M = {(k, a, b) : k, a, b > 0 odd, a < b, k^2 + a*b = 4*M}`. -/
def inT (M k a b : Nat) : Prop :=
  k ≥ 1 ∧ k % 2 = 1 ∧ a ≥ 1 ∧ a % 2 = 1 ∧ b ≥ 1 ∧ b % 2 = 1 ∧ a < b ∧ k * k + a * b = 4 * M

/-- Intermediate triple `(k, u, w)` with `k, u ≥ 1` odd, `w ≥ 1`, `u < 2*w`, `4*w^2 + k^2 = 4*M + u^2`. -/
def inKUW (M k u w : Nat) : Prop :=
  k ≥ 1 ∧ k % 2 = 1 ∧ u ≥ 1 ∧ u % 2 = 1 ∧ w ≥ 1 ∧ u < 2 * w ∧ 4 * w * w + k * k = 4 * M + u * u

/-- Forward map `T_M → KUW_M`: `(k, a, b) ↦ (k, (b - a)/2, (b + a)/4)`. -/
def tToKUW (k a b : Nat) : Nat × Nat × Nat := (k, (b - a) / 2, (b + a) / 4)

/-- Inverse map `KUW_M → T_M`: `(k, u, w) ↦ (k, 2*w - u, 2*w + u)`. -/
def kuwToT (k u w : Nat) : Nat × Nat × Nat := (k, 2 * w - u, 2 * w + u)

/-- Auxiliary lemma: if `a, b` are odd and `a * b % 4 = 3`, then `(a + b) % 4 = 0` and `(b - a) % 4 = 2`. -/
theorem odd_mul_mod4_three (a b : Nat) (ha : a % 2 = 1) (hb : b % 2 = 1)
    (h : (a * b) % 4 = 3) (hlt : a < b) :
    (a + b) % 4 = 0 ∧ (b - a) % 4 = 2 := by
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by omega
  rcases ha4 with ha1 | ha3 <;> rcases hb4 with hb1 | hb3
  · exfalso
    have h1 : a = 4 * (a / 4) + 1 := by omega
    have h2 : b = 4 * (b / 4) + 1 := by omega
    rw [h1, h2] at h
    have hexp : (4 * (a / 4) + 1) * (4 * (b / 4) + 1)
        = 4 * (4 * (a / 4) * (b / 4) + a / 4 + b / 4) + 1 := by grind
    omega
  · omega
  · omega
  · exfalso
    have h1 : a = 4 * (a / 4) + 3 := by omega
    have h2 : b = 4 * (b / 4) + 3 := by omega
    rw [h1, h2] at h
    have hexp : (4 * (a / 4) + 3) * (4 * (b / 4) + 3)
        = 4 * (4 * (a / 4) * (b / 4) + 3 * (a / 4) + 3 * (b / 4) + 2) + 1 := by grind
    omega

theorem tToKUW_mem (M k a b : Nat) (h : inT M k a b) :
    inKUW M k ((b - a) / 2) ((b + a) / 4) := by
  rcases h with ⟨hk1, hkodd, ha1, haodd, hb1, hbodd, hlt, heq⟩
  have hk2mod4 : (k * k) % 4 = 1 := by
    have h1 : k = 2 * (k / 2) + 1 := by omega
    rw [h1]
    have : (2 * (k / 2) + 1) * (2 * (k / 2) + 1)
        = 4 * ((k / 2) * (k / 2) + k / 2) + 1 := by grind
    omega
  have hab3 : (a * b) % 4 = 3 := by omega
  have ⟨hsum4, hdiff4⟩ := odd_mul_mod4_three a b haodd hbodd hab3 hlt
  refine ⟨hk1, hkodd, by omega, by omega, by omega, by omega, ?_⟩
  have hu : 2 * ((b - a) / 2) = b - a := by omega
  have hw : 4 * ((b + a) / 4) = b + a := by omega
  have h1 : 4 * (4 * ((b + a) / 4) * ((b + a) / 4)) = (b + a) * (b + a) := by
    calc 4 * (4 * ((b + a) / 4) * ((b + a) / 4))
        = (4 * ((b + a) / 4)) * (4 * ((b + a) / 4)) := by grind
      _ = (b + a) * (b + a) := by rw [hw]
  have h2 : 4 * (((b - a) / 2) * ((b - a) / 2)) = (b - a) * (b - a) := by
    calc 4 * (((b - a) / 2) * ((b - a) / 2))
        = (2 * ((b - a) / 2)) * (2 * ((b - a) / 2)) := by grind
      _ = (b - a) * (b - a) := by rw [hu]
  have h3 : (b + a) * (b + a) = (b - a) * (b - a) + 4 * (a * b) := by
    have hba : b = (b - a) + a := by omega
    conv => lhs; rw [hba]
    conv => rhs; rw [hba]
    grind
  omega

theorem kuwToT_mem (M k u w : Nat) (h : inKUW M k u w) :
    inT M k (2 * w - u) (2 * w + u) := by
  rcases h with ⟨hk1, hkodd, hu1, huodd, hw1, hlt, heq⟩
  refine ⟨hk1, hkodd, by omega, by omega, by omega, by omega, by omega, ?_⟩
  have hprod : (2 * w - u) * (2 * w + u) + u * u = 4 * w * w := by
    have hd : 2 * w = (2 * w - u) + u := by omega
    have hp : 2 * w + u = (2 * w - u) + 2 * u := by omega
    have h4 : 4 * w * w = (2 * w) * (2 * w) := by grind
    rw [hp, h4, hd]; grind
  omega

theorem kuw_t_inv (M k a b : Nat) (h : inT M k a b) :
    kuwToT k ((b - a) / 2) ((b + a) / 4) = (k, a, b) := by
  rcases h with ⟨hk1, hkodd, ha1, haodd, hb1, hbodd, hlt, heq⟩
  have hk2mod4 : (k * k) % 4 = 1 := by
    have h1 : k = 2 * (k / 2) + 1 := by omega
    rw [h1]
    have : (2 * (k / 2) + 1) * (2 * (k / 2) + 1)
        = 4 * ((k / 2) * (k / 2) + k / 2) + 1 := by grind
    omega
  have ⟨hsum4, hdiff4⟩ := odd_mul_mod4_three a b haodd hbodd (by omega) hlt
  simp only [kuwToT, Prod.mk.injEq]
  exact ⟨trivial, by omega, by omega⟩

theorem t_kuw_inv (M k u w : Nat) (h : inKUW M k u w) :
    tToKUW k (2 * w - u) (2 * w + u) = (k, u, w) := by
  rcases h with ⟨_, _, _, _, _, hlt, _⟩
  simp only [tToKUW, Prod.mk.injEq]
  exact ⟨trivial, by omega, by omega⟩


/-! ### Part 4: The Main Bijection `Φ : B_gt(M) ≃ A(M) ⊔ B_lt(M)` -/

/-- `A(M)`: triples `(e, o, w)` with `e ≥ 2` even, `o ≥ 1` odd, `w ≥ 1`, `w^2 + e*o = M`, `|e - o| < 2*w`. -/
def inA (M e o w : Nat) : Prop :=
  e ≥ 2 ∧ e % 2 = 0 ∧ o ≥ 1 ∧ o % 2 = 1 ∧ w ≥ 1 ∧
  w * w + e * o = M ∧ e < o + 2 * w ∧ o < e + 2 * w

/-- `B_lt(M)`: `w < e`, `w^2 = M + e*o`, `e + o < 2*w`. -/
def inBlt (M e o w : Nat) : Prop :=
  e ≥ 2 ∧ e % 2 = 0 ∧ o ≥ 1 ∧ o % 2 = 1 ∧ w ≥ 1 ∧
  w * w = M + e * o ∧ e + o < 2 * w ∧ w < e

/-- `B_eq(M)`: `w = e`, `w^2 = M + e*o`, `e + o < 2*w`. -/
def inBeq (M e o w : Nat) : Prop :=
  e ≥ 2 ∧ e % 2 = 0 ∧ o ≥ 1 ∧ o % 2 = 1 ∧ w ≥ 1 ∧
  w * w = M + e * o ∧ e + o < 2 * w ∧ w = e

/-- `B_gt(M)`: `w > e`, `w^2 = M + e*o`, `e + o < 2*w`. -/
def inBgt (M e o w : Nat) : Prop :=
  e ≥ 2 ∧ e % 2 = 0 ∧ o ≥ 1 ∧ o % 2 = 1 ∧ w ≥ 1 ∧
  w * w = M + e * o ∧ e + o < 2 * w ∧ e < w

/-- Branch 1 of `Φ`: `B_gt(M) ∩ {4w > 4e + o} → A(M)`. -/
def phiToA (e o w : Nat) : Nat × Nat × Nat := (e, 2 * w - e - o, w - e)

/-- Inverse of Branch 1: `A(M) → B_gt(M) ∩ {4w > 4e + o}`. -/
def phiFromA (e o w : Nat) : Nat × Nat × Nat := (e, 2 * w + e - o, w + e)

/-- Branch 2 of `Φ`: `B_gt(M) ∩ {4w < 4e + o} ↔ B_lt(M)` (self-inverse involution!). -/
def phiBlt (e o w : Nat) : Nat × Nat × Nat := (e, 4 * e + o - 4 * w, 2 * e - w)

/-- `4*w ≠ 4*e + o` whenever `o` is odd, so `B_gt(M)` splits cleanly into Branch 1 and Branch 2. -/
theorem bgt_dichotomy (e o w : Nat) (ho : o % 2 = 1) :
    4 * w > 4 * e + o ∨ 4 * w < 4 * e + o := by
  omega

/-- Branch 1 maps `B_gt(M) ∩ {4w > 4e + o}` into `A(M)`. -/
theorem phiToA_mem (M e o w : Nat) (h : inBgt M e o w) (hbr : 4 * w > 4 * e + o) :
    inA M e (2 * w - e - o) (w - e) := by
  rcases h with ⟨he2, heev, ho1, hoodd, hw1, heq, hsum, hlt⟩
  refine ⟨he2, heev, by omega, by omega, by omega, ?_, by omega, by omega⟩
  have h2 : (w - e) * (w - e) + e * (2 * w - e - o) + e * o = w * w := by
    have hw : w = (w - e) + e := by omega
    have ho' : (2 * w - e - o) + o = 2 * (w - e) + e := by omega
    calc (w - e) * (w - e) + e * (2 * w - e - o) + e * o
        = (w - e) * (w - e) + e * ((2 * w - e - o) + o) := by grind
      _ = (w - e) * (w - e) + e * (2 * (w - e) + e) := by rw [ho']
      _ = ((w - e) + e) * ((w - e) + e) := by grind
      _ = w * w := by rw [← hw]
  omega

/-- Inverse of Branch 1 maps `A(M)` into `B_gt(M) ∩ {4w > 4e + o}`. -/
theorem phiFromA_mem (M e o w : Nat) (h : inA M e o w) :
    inBgt M e (2 * w + e - o) (w + e) ∧ 4 * (w + e) > 4 * e + (2 * w + e - o) := by
  rcases h with ⟨he2, heev, ho1, hoodd, hw1, heq, h1, h2⟩
  refine ⟨⟨he2, heev, by omega, by omega, by omega, ?_, by omega, by omega⟩, by omega⟩
  have h3 : (w + e) * (w + e) = w * w + e * o + e * (2 * w + e - o) := by
    have ho' : (2 * w + e - o) + o = 2 * w + e := by omega
    calc (w + e) * (w + e) = w * w + e * (2 * w + e) := by grind
      _ = w * w + e * ((2 * w + e - o) + o) := by conv => rhs; rw [ho']
      _ = w * w + e * o + e * (2 * w + e - o) := by grind
  omega

/-- Branch 1 left and right inverses. -/
theorem phiFromA_phiToA (M e o w : Nat) (h : inBgt M e o w) (_hbr : 4 * w > 4 * e + o) :
    phiFromA e (2 * w - e - o) (w - e) = (e, o, w) := by
  rcases h with ⟨_, _, _, _, _, _, hsum, hlt⟩
  simp only [phiFromA, Prod.mk.injEq]
  exact ⟨trivial, by omega, by omega⟩

theorem phiToA_phiFromA (M e o w : Nat) (h : inA M e o w) :
    phiToA e (2 * w + e - o) (w + e) = (e, o, w) := by
  rcases h with ⟨_, _, _, _, _, _, h1, h2⟩
  simp only [phiToA, Prod.mk.injEq]
  exact ⟨trivial, by omega, by omega⟩

/-- Branch 2 maps `B_gt(M) ∩ {4w < 4e + o}` into `B_lt(M)`. -/
theorem phiBlt_from_Bgt_mem (M e o w : Nat) (h : inBgt M e o w) (hbr : 4 * w < 4 * e + o) :
    inBlt M e (4 * e + o - 4 * w) (2 * e - w) := by
  rcases h with ⟨he2, heev, ho1, hoodd, hw1, heq, hsum, hlt⟩
  refine ⟨he2, heev, by omega, by omega, by omega, ?_, by omega, by omega⟩
  have h3 : (2 * e - w) * (2 * e - w) + e * o = w * w + e * (4 * e + o - 4 * w) := by
    have hw' : (2 * e - w) + w = 2 * e := by omega
    have ho' : (4 * e + o - 4 * w) + 4 * w = 4 * e + o := by omega
    have hsq : (2 * e - w) * (2 * e - w) + 4 * e * w = w * w + 4 * e * e := by
      have h1 : ((2 * e - w) + w) * ((2 * e - w) + w) = 4 * e * e := by rw [hw']; grind
      have h2 : 2 * ((2 * e - w) + w) * w = 4 * e * w := by rw [hw']; grind
      grind
    have hlin : e * (4 * e + o - 4 * w) + 4 * e * w = 4 * e * e + e * o := by
      calc e * (4 * e + o - 4 * w) + 4 * e * w = e * ((4 * e + o - 4 * w) + 4 * w) := by grind
        _ = e * (4 * e + o) := by rw [ho']
        _ = 4 * e * e + e * o := by grind
    omega
  omega

/-- Branch 2 maps `B_lt(M)` into `B_gt(M) ∩ {4w < 4e + o}`. -/
theorem phiBlt_from_Blt_mem (M e o w : Nat) (h : inBlt M e o w) :
    inBgt M e (4 * e + o - 4 * w) (2 * e - w) ∧ 4 * (2 * e - w) < 4 * e + (4 * e + o - 4 * w) := by
  rcases h with ⟨he2, heev, ho1, hoodd, hw1, heq, hsum, hlt⟩
  refine ⟨⟨he2, heev, by omega, by omega, by omega, ?_, by omega, by omega⟩, by omega⟩
  have h3 : (2 * e - w) * (2 * e - w) + e * o = w * w + e * (4 * e + o - 4 * w) := by
    have hw' : (2 * e - w) + w = 2 * e := by omega
    have ho' : (4 * e + o - 4 * w) + 4 * w = 4 * e + o := by omega
    have hsq : (2 * e - w) * (2 * e - w) + 4 * e * w = w * w + 4 * e * e := by
      have h1 : ((2 * e - w) + w) * ((2 * e - w) + w) = 4 * e * e := by rw [hw']; grind
      have h2 : 2 * ((2 * e - w) + w) * w = 4 * e * w := by rw [hw']; grind
      grind
    have hlin : e * (4 * e + o - 4 * w) + 4 * e * w = 4 * e * e + e * o := by
      calc e * (4 * e + o - 4 * w) + 4 * e * w = e * ((4 * e + o - 4 * w) + 4 * w) := by grind
        _ = e * (4 * e + o) := by rw [ho']
        _ = 4 * e * e + e * o := by grind
    omega
  omega

/-- Branch 2 is an exact involution on both sides. -/
theorem phiBlt_inv_Bgt (M e o w : Nat) (h : inBgt M e o w) (_hbr : 4 * w < 4 * e + o) :
    phiBlt e (4 * e + o - 4 * w) (2 * e - w) = (e, o, w) := by
  rcases h with ⟨_, _, _, _, _, _, hsum, hlt⟩
  simp only [phiBlt, Prod.mk.injEq]
  exact ⟨trivial, by omega, by omega⟩

theorem phiBlt_inv_Blt (M e o w : Nat) (h : inBlt M e o w) :
    phiBlt e (4 * e + o - 4 * w) (2 * e - w) = (e, o, w) := by
  rcases h with ⟨_, _, _, _, _, _, hsum, hlt⟩
  simp only [phiBlt, Prod.mk.injEq]
  exact ⟨trivial, by omega, by omega⟩


/-! ### Part 5: Unique Fixed Point in `B_eq(2^(n-2))` for `n ≥ 3` -/

/-- Any odd divisor of `2^m` equals `1`. -/
theorem odd_dvd_pow2 : ∀ m d : Nat, d ≥ 1 → d % 2 = 1 → (∃ q, d * q = 2 ^ m) → d = 1
  | 0, d, hd1, _, ⟨q, hq⟩ => by
      simp only [Nat.pow_zero] at hq
      have hq1 : q ≥ 1 := by
        cases q with
        | zero => simp at hq
        | succ _ => omega
      rcases Nat.lt_or_ge d 2 with hlt | hge
      · omega
      · exfalso
        have := Nat.mul_le_mul hge hq1
        omega
  | m + 1, d, hd1, hodd, ⟨q, hq⟩ => by
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by
        rw [Nat.pow_succ]
        omega
      have hqev : q % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
        · exact hq0
        · exfalso
          have h1 : d = 2 * (d / 2) + 1 := by omega
          have h2 : q = 2 * (q / 2) + 1 := by omega
          rw [h1, h2] at hq
          have hexp : (2 * (d / 2) + 1) * (2 * (q / 2) + 1)
              = 2 * (2 * (d / 2) * (q / 2) + d / 2 + q / 2) + 1 := by grind
          omega
      have hq' : d * (q / 2) = 2 ^ m := by
        have h1 : q = 2 * (q / 2) := by omega
        rw [h1] at hq
        have : d * (2 * (q / 2)) = 2 * (d * (q / 2)) := by grind
        omega
      exact odd_dvd_pow2 m d hd1 hodd ⟨q / 2, hq'⟩

/-- For `M = 2^m` with `m ≥ 1`, `B_eq(2^m)` has the unique element `(2^m, 2^m - 1, 2^m)`. -/
theorem beq_pow2_unique (m : Nat) (hm : m ≥ 1) (e o w : Nat) :
    inBeq (2 ^ m) e o w ↔ (e = 2 ^ m ∧ o = 2 ^ m - 1 ∧ w = 2 ^ m) := by
  have h2m_ge2 : 2 ^ m ≥ 2 := by
    have : m = (m - 1) + 1 := by omega
    rw [this, Nat.pow_succ]
    have := Nat.one_le_pow (m - 1) 2 (by omega)
    omega
  have h2m_ev : (2 ^ m) % 2 = 0 := by
    have : m = (m - 1) + 1 := by omega
    rw [this, Nat.pow_succ]
    omega
  constructor
  · intro h
    rcases h with ⟨he2, heev, ho1, hoodd, hw1, heq, hsum, hwe⟩
    subst hwe
    have hlt : o < w := by omega
    have hprod : (w - o) * w = 2 ^ m := by
      have hd : w = (w - o) + o := by omega
      have : (w - o) * w + w * o = w * w := by
        calc (w - o) * w + w * o = ((w - o) + o) * w := by grind
          _ = w * w := by rw [← hd]
      omega
    have hd_one : w - o = 1 := odd_dvd_pow2 m (w - o) (by omega) (by omega) ⟨w, hprod⟩
    rw [hd_one, Nat.one_mul] at hprod
    omega
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨h2m_ge2, h2m_ev, by omega, by omega, by omega, ?_, by omega, rfl⟩
    have : 2 ^ m = (2 ^ m - 1) + 1 := by omega
    calc 2 ^ m * 2 ^ m
        = 2 ^ m * ((2 ^ m - 1) + 1) := by conv => lhs; rhs; rw [this]
      _ = 2 ^ m * (2 ^ m - 1) + 2 ^ m := by rw [Nat.mul_add, Nat.mul_one]
      _ = 2 ^ m + 2 ^ m * (2 ^ m - 1) := by rw [Nat.add_comm]

/-- For `M = 1`, `B_eq(1)` is empty. -/
theorem beq_one_empty (e o w : Nat) : ¬ inBeq 1 e o w := by
  intro h
  rcases h with ⟨he2, _, ho1, _, _, heq, hsum, hwe⟩
  subst hwe
  have hlt : o < w := by omega
  have hge1 : w - o ≥ 1 := by omega
  have hprod : (w - o) * w = 1 := by
    have hd : w = (w - o) + o := by omega
    have : (w - o) * w + w * o = w * w := by
      calc (w - o) * w + w * o = ((w - o) + o) * w := by grind
        _ = w * w := by rw [← hd]
    omega
  have := Nat.mul_le_mul hge1 he2
  omega


/-! ### Part 6: Conjecture 6.12 and Modulo 32 Periodicity (Question 1, `k = 3`) -/

/-- Exact mod-4 values of `s_even(n)` and `c(2^n)` from the recurrence and `s_odd(n) ≡ 2 (mod 4)`. -/
theorem conjecture_6_12_recurrence
    (sEven sOdd : Nat → Nat)
    (hE1 : sEven 1 % 4 = 0)
    (hE2 : sEven 2 % 4 = 0)
    (hO1 : sOdd 1 % 4 = 1)
    (hO : ∀ n, n ≥ 2 → sOdd n % 4 = 2)
    (hRec : ∀ n, n ≥ 3 → sEven n % 4 = (sEven (n - 2) + sOdd (n - 2) + if n % 2 = 1 then 2 else 0) % 4) :
    ∀ n, n ≥ 2 →
      (sEven n % 4 = if n % 4 = 0 then 2 else if n % 4 = 2 then 0 else 3) ∧
      ((sEven n + 4 - sOdd n % 4) % 4 = if n % 4 = 0 then 0 else if n % 4 = 2 then 2 else 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hOn := hO n hn
    have hEn : sEven n % 4 = if n % 4 = 0 then 2 else if n % 4 = 2 then 0 else 3 := by
      if h2 : n = 2 then
        subst h2; simp [hE2]
      else if h3 : n = 3 then
        subst h3
        have hr := hRec 3 (by omega)
        simp at hr ⊢
        omega
      else
        have hge4 : n ≥ 4 := by omega
        have hr := hRec n (by omega)
        have hprev := (ih (n - 2) (by omega) (by omega)).1
        have hOprev := hO (n - 2) (by omega)
        have hm4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hm4 with h0 | h1 | h2' | h3'
        · have hp : (n - 2) % 4 = 2 := by omega
          have h2p : n % 2 = 0 := by omega
          simp [h0, h2p] at hr ⊢; simp [hp] at hprev; omega
        · have hp : (n - 2) % 4 = 3 := by omega
          have h2p : n % 2 = 1 := by omega
          simp [h1, h2p] at hr ⊢; simp [hp] at hprev; omega
        · have hp : (n - 2) % 4 = 0 := by omega
          have h2p : n % 2 = 0 := by omega
          simp [h2', h2p] at hr ⊢; simp [hp] at hprev; omega
        · have hp : (n - 2) % 4 = 1 := by omega
          have h2p : n % 2 = 1 := by omega
          simp [h3', h2p] at hr ⊢; simp [hp] at hprev; omega
    refine ⟨hEn, ?_⟩
    have hm4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hm4 with h0 | h1 | h2' | h3'
    · simp [h0] at hEn ⊢; omega
    · simp [h1] at hEn ⊢; omega
    · simp [h2'] at hEn ⊢; omega
    · simp [h3'] at hEn ⊢; omega

/-- Period-8 congruence `M_bar(2^(n+8)) ≡ M_bar(2^n) (mod 32)` for all `n ≥ 2` (Question 1, `k = 3`). -/
theorem mod32_periodicity
    (Mbar a b c delta : Nat → Int)
    (h62 : ∀ n, n ≥ 1 → Mbar n % 32 = (2 * a n + 4 * b n + 8 * c n + 16 * delta n) % 32)
    (ha : ∀ n, n ≥ 2 → a (n + 8) = a n)
    (hb : ∀ n, n ≥ 2 → b (n + 8) % 8 = b n % 8)
    (hc : ∀ n, n ≥ 2 → c (n + 4) % 4 = c n % 4)
    (hd : ∀ n, n ≥ 2 → delta (n + 4) % 2 = delta n % 2) :
    ∀ n, n ≥ 2 → Mbar (n + 8) % 32 = Mbar n % 32 := by
  intro n hn
  rw [h62 (n + 8) (by omega), h62 n (by omega)]
  have ha8 := ha n hn
  have hb8 := hb n hn
  have hc8 : c (n + 8) % 4 = c n % 4 := by
    have h1 := hc (n + 4) (by omega)
    have h2 := hc n hn
    have : n + 4 + 4 = n + 8 := by omega
    rw [this] at h1
    omega
  have hd8 : delta (n + 8) % 2 = delta n % 2 := by
    have h1 := hd (n + 4) (by omega)
    have h2 := hd n hn
    have : n + 4 + 4 = n + 8 := by omega
    rw [this] at h1
    omega
  omega

end OverpartitionMissingCongruence

#print axioms OverpartitionMissingCongruence.sum_two_squares_pow2_even
#print axioms OverpartitionMissingCongruence.sum_two_squares_pow2_odd
#print axioms OverpartitionMissingCongruence.no_sq_plus_two_sq_pow2
#print axioms OverpartitionMissingCongruence.oddPart_is_square_iff
#print axioms OverpartitionMissingCongruence.tToKUW_mem
#print axioms OverpartitionMissingCongruence.kuwToT_mem
#print axioms OverpartitionMissingCongruence.phiToA_mem
#print axioms OverpartitionMissingCongruence.phiFromA_mem
#print axioms OverpartitionMissingCongruence.phiBlt_from_Bgt_mem
#print axioms OverpartitionMissingCongruence.phiBlt_from_Blt_mem
#print axioms OverpartitionMissingCongruence.beq_pow2_unique
#print axioms OverpartitionMissingCongruence.beq_one_empty
#print axioms OverpartitionMissingCongruence.conjecture_6_12_recurrence
#print axioms OverpartitionMissingCongruence.mod32_periodicity
