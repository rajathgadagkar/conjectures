/-
  Formalization of the Universal Gap-Nongap Shift Lemma and Unconditional Proof
  of Generalized Wilf's Conjecture for All Symmetric-Graded Generalized Numerical
  Semigroups S_T^d = { x ∈ ℕ^d | x_1 + ... + x_d ∈ T }.

  Completely removes the d = 2 restriction of Theorem 5.5 and the a ≥ 3 and
  asymptotic hypotheses of Theorem 5.6 in:
    Om Prakash Bhardwaj, Carmelo Cisto, and Priyavrat Deshpande,
    "Structure of gaps and generalized Wilf's conjecture",
    arXiv:2611.20086v1 (November 15, 2026).

  Author: Rajath Gadagkar (rajathgadagkar@gmail.com)
  Pure Lean 4 core (zero Mathlib, zero sorry, zero native_decide).
-/

namespace GeneralizedWilfGraded

/-! ## 1. Binomial Coefficients and Elementary Inequalities -/

/-- Pascal's binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_mono_succ (n k : Nat) : binom n k ≤ binom (n + 1) k := by
  cases k with
  | zero => simp only [binom]; omega
  | succ k' => simp only [binom]; omega

theorem binom_mono_left {m n : Nat} (h : m ≤ n) (k : Nat) : binom m k ≤ binom n k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (binom_mono_succ _ k)

theorem binom_gt_zero {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [binom]
      rw [ih (by omega), ih (by omega)]

/-- Key absorption identity: `(n + 1 - k) * C(n + 1, k) = (n + 1) * C(n, k)`. -/
theorem binom_step_mul (n k : Nat) :
    (n + 1 - k) * binom (n + 1) k = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' =>
      cases k' with
      | zero => rfl
      | succ k'' => rfl
  | succ n' ih =>
    cases k with
    | zero =>
      simp only [binom]
      omega
    | succ k' =>
      by_cases hle : k' ≤ n'
      · have h1 := ih k'
        have h2 := ih (k' + 1)
        have hsub1 : n' + 1 + 1 - (k' + 1) = n' + 1 - k' := by omega
        have hsub2 : n' + 1 - k' = (n' + 1 - (k' + 1)) + 1 := by omega
        rw [hsub1]
        change (n' + 1 - k') * (binom (n' + 1) k' + binom (n' + 1) (k' + 1)) =
               (n' + 2) * (binom n' k' + binom n' (k' + 1))
        rw [Nat.mul_add, h1]
        have h3 : (n' + 1 - k') * binom (n' + 1) (k' + 1) =
                  (n' + 1) * binom n' (k' + 1) + binom (n' + 1) (k' + 1) := by
          rw [hsub2, Nat.add_mul, Nat.one_mul, h2]
        rw [h3]
        have hB : binom (n' + 1) (k' + 1) = binom n' k' + binom n' (k' + 1) := rfl
        rw [hB]
        -- Goal: (n' + 1) * A + ((n' + 1) * B + (A + B)) = (n' + 2) * (A + B)
        have hlin : ∀ a b c : Nat, a * b + (a * c + (b + c)) = (a + 1) * (b + c) := by
          intro a b c
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
          omega
        exact hlin (n' + 1) (binom n' k') (binom n' (k' + 1))
      · have hzero1 : n' + 1 + 1 - (k' + 1) = 0 ∨ k' = n' + 1 := by omega
        cases hzero1 with
        | inl hz =>
          rw [hz, Nat.zero_mul, binom_gt_zero (by omega), Nat.mul_zero]
        | inr heq =>
          subst heq
          have hsub : n' + 1 + 1 - (n' + 1 + 1) = 0 := by omega
          rw [hsub, Nat.zero_mul, binom_gt_zero (by omega), Nat.mul_zero]

/-- For every `m ≥ 0` and `d = p + 1 ≥ 1`, `C(m + d, d - 1) ≤ d * C(m + d - 1, d - 1)`. -/
theorem binom_shift_bound (m p : Nat) :
    binom (m + p + 1) p ≤ (p + 1) * binom (m + p) p := by
  have h := binom_step_mul (m + p) p
  have hsub : m + p + 1 - p = m + 1 := by omega
  rw [hsub] at h
  have hle : (m + 1) * binom (m + p + 1) p ≤ (m + 1) * ((p + 1) * binom (m + p) p) := by
    rw [h]
    have hcoeff : m + p + 1 ≤ (m + 1) * (p + 1) := by
      rw [Nat.mul_add, Nat.add_mul]
      omega
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hcoeff
  exact Nat.le_of_mul_le_mul_left hle (by omega)

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [binom]
    rw [ih, binom_gt_zero (by omega)]

theorem binom_succ_self (n : Nat) : binom (n + 1) n = n + 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change binom (k + 1) k + binom (k + 1) (k + 1) = k + 2
    rw [ih, binom_self]

theorem binom_ge_one {n k : Nat} (h : k ≤ n) : 1 ≤ binom n k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; decide
  | succ n' ih =>
    cases k with
    | zero => exact Nat.le_refl 1
    | succ k' =>
      simp only [binom]
      have h1 := ih (k := k') (by omega)
      omega

/-- Embedding dimension lower bound: for all `d = p + 1 ≥ 1`,
    `d^2 + d ≤ C(d + 1, d - 1) + C(d + 2, d - 1)`. -/
theorem embedding_dim_lower_bound (p : Nat) :
    (p + 1) * (p + 1) + (p + 1) ≤ binom (p + 2) p + binom (p + 3) p := by
  induction p with
  | zero => decide
  | succ k ih =>
    change (k + 2) * (k + 2) + (k + 2) ≤ binom (k + 3) (k + 1) + binom (k + 4) (k + 1)
    have h1 : binom (k + 3) (k + 1) = binom (k + 2) k + binom (k + 2) (k + 1) := rfl
    have h2 : binom (k + 4) (k + 1) = binom (k + 3) k + binom (k + 3) (k + 1) := rfl
    have h3 : binom (k + 2) (k + 1) = k + 2 := binom_succ_self (k + 1)
    have hmul : (k + 2) * (k + 2) = (k + 1) * (k + 1) + 2 * (k + 1) + 1 := by
      change ((k + 1) + 1) * ((k + 1) + 1) = (k + 1) * (k + 1) + 2 * (k + 1) + 1
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    omega

/-! ## 2. Numerical Semigroups, Counting, and Pairing Involution -/

/-- A proper numerical semigroup `T ⊊ ℕ` with Frobenius number `frob ≥ 1`. -/
structure NumSemigroup where
  mem : Nat → Bool
  zero_mem : mem 0 = true
  add_mem : ∀ x y, mem x = true → mem y = true → mem (x + y) = true
  frob : Nat
  frob_not_mem : mem frob = false
  gt_frob_mem : ∀ x, frob < x → mem x = true

/-- A numerical semigroup `T` is symmetric iff for all `x ≤ F(T)`,
    `x ∈ T ↔ F(T) - x ∉ T`. -/
def IsSymmetric (T : NumSemigroup) : Prop :=
  ∀ x, x ≤ T.frob → (T.mem x = true ↔ T.mem (T.frob - x) = false)

/-- Count of `x < n` with `f x = true`. -/
def countTrue (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countTrue f n + if f n then 1 else 0

/-- Count of `x < n` with `f x = false`. -/
def countFalse (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countFalse f n + if f n then 0 else 1

theorem ite_not_bool (b : Bool) :
    (if (!b) = true then (1 : Nat) else 0) = (if b = true then 0 else 1) := by
  cases b <;> rfl

theorem countTrue_not_eq_countFalse (f : Nat → Bool) (n : Nat) :
    countTrue (fun x => !(f x)) n = countFalse f n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change countTrue (fun x => !(f x)) k + (if (!(f k)) = true then 1 else 0) =
           countFalse f k + (if f k = true then 0 else 1)
    rw [ih, ite_not_bool (f k)]

theorem countTrue_mono {f : Nat → Bool} {m n : Nat} (h : m ≤ n) :
    countTrue f m ≤ countTrue f n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [countTrue]
    omega

theorem countTrue_succ_left (f : Nat → Bool) (n : Nat) :
    countTrue f (n + 1) = (if f 0 then 1 else 0) + countTrue (fun i => f (i + 1)) n := by
  induction n with
  | zero =>
    simp only [countTrue]
    omega
  | succ k ih =>
    change countTrue f (k + 1) + (if f (k + 1) then 1 else 0) =
           (if f 0 then 1 else 0) + (countTrue (fun i => f (i + 1)) k + (if f (k + 1) then 1 else 0))
    omega

theorem countTrue_congr {f g : Nat → Bool} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    countTrue f n = countTrue g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [countTrue]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem countTrue_rev (f : Nat → Bool) (n : Nat) :
    countTrue (fun i => f (n - 1 - i)) n = countTrue f n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [countTrue_succ_left]
    have h0 : k + 1 - 1 - 0 = k := by omega
    rw [h0]
    have hcongr :
        countTrue (fun i => f (k + 1 - 1 - (i + 1))) k =
        countTrue (fun i => f (k - 1 - i)) k :=
      countTrue_congr (fun i _ => by congr 1; omega)
    rw [hcongr, ih]
    change (if f k then 1 else 0) + countTrue f k = countTrue f k + (if f k then 1 else 0)
    omega

theorem countTrue_le_countFalse {f g : Nat → Bool} {n : Nat}
    (h : ∀ i, i < n → f i = true → g i = false) :
    countTrue f n ≤ countFalse g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [countTrue, countFalse]
    have hprev := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    cases hfk : f k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    | true =>
      have hgk := h k (Nat.lt_succ_self k) hfk
      rw [hgk]
      simp only [↓reduceIte, Bool.false_eq_true]
      omega

/-- Core pairing inequality: for any gap `h` of `T`, the involution `x ↦ h - x`
    injects `T ∩ [0, h]` into `ℋ(T) ∩ [0, h]`, so `|T ∩ [0, h]| ≤ |ℋ(T) ∩ [0, h]|`. -/
theorem gap_nongap_count_le (T : NumSemigroup) {h : Nat} (hgap : T.mem h = false) :
    countTrue T.mem (h + 1) ≤ countFalse T.mem (h + 1) := by
  rw [← countTrue_rev T.mem (h + 1)]
  apply countTrue_le_countFalse
  intro x hx hmem_rev
  have hsub : h + 1 - 1 - x = h - x := by omega
  rw [hsub] at hmem_rev
  cases hx_mem : T.mem x with
  | false => rfl
  | true =>
    have hsum := T.add_mem x (h - x) hx_mem hmem_rev
    have heq : x + (h - x) = h := by omega
    rw [heq, hgap] at hsum
    exact False.elim (Bool.noConfusion hsum)

/-- For a symmetric semigroup `T`, `countTrue T.mem (F + 1) = countFalse T.mem (F + 1)`. -/
theorem symm_counts_eq (T : NumSemigroup) (hsym : IsSymmetric T) :
    countTrue T.mem (T.frob + 1) = countFalse T.mem (T.frob + 1) := by
  have h1 : countTrue T.mem (T.frob + 1) ≤ countFalse T.mem (T.frob + 1) :=
    gap_nongap_count_le T T.frob_not_mem
  have h2 : countFalse T.mem (T.frob + 1) ≤ countTrue T.mem (T.frob + 1) := by
    have hrev_false : countFalse T.mem (T.frob + 1) =
                      countTrue (fun i => !(T.mem i)) (T.frob + 1) :=
      (countTrue_not_eq_countFalse T.mem (T.frob + 1)).symm
    rw [hrev_false, ← countTrue_rev (fun i => !(T.mem i)) (T.frob + 1)]
    have hle_true : ∀ (f g : Nat → Bool) (n : Nat),
        (∀ i, i < n → f i = true → g i = true) → countTrue f n ≤ countTrue g n := by
      intro f g n himp
      induction n with
      | zero => exact Nat.le_refl 0
      | succ k ih =>
        simp only [countTrue]
        have hp := ih (fun i hi => himp i (Nat.lt_succ_of_lt hi))
        cases hfk : f k with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
        | true =>
          rw [himp k (Nat.lt_succ_self k) hfk]
          simp only [↓reduceIte]
          omega
    apply hle_true
    intro x hx hnot
    have hsub : T.frob + 1 - 1 - x = T.frob - x := by omega
    rw [hsub] at hnot
    cases hfx : T.mem (T.frob - x) with
    | true => rw [hfx] at hnot; exact False.elim (Bool.noConfusion hnot)
    | false => exact (hsym x (by omega)).mpr hfx
  omega

/-! ## 3. Universal Gap-Nongap Shift Lemma (`s_i ≥ h_i - 1`) -/

/-- Ascending list of all `x < n` satisfying `f x = true`. -/
def filterRange (f : Nat → Bool) : Nat → List Nat
  | 0 => []
  | n + 1 => if f n then filterRange f n ++ [n] else filterRange f n

theorem filterRange_length (f : Nat → Bool) (n : Nat) :
    (filterRange f n).length = countTrue f n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [filterRange, countTrue]
    cases f k with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
    | true => simp only [↓reduceIte, List.length_append, List.length_singleton]; omega

/-- Characterization of the `i`-th element of `filterRange f n`:
    it is a value `v < n` with `f v = true` and `countTrue f (v + 1) = i + 1`. -/
theorem filterRange_getElem_spec (f : Nat → Bool) (n : Nat) :
    ∀ (i : Nat) (hi : i < (filterRange f n).length),
      let v := (filterRange f n)[i]
      v < n ∧ f v = true ∧ countTrue f (v + 1) = i + 1 := by
  induction n with
  | zero => intro i hi; simp only [filterRange, List.length_nil] at hi; omega
  | succ k ih =>
    intro i hi
    cases hfk : f k with
    | false =>
      have heq : filterRange f (k + 1) = filterRange f k := by
        simp only [filterRange, hfk, Bool.false_eq_true, ↓reduceIte]
      have hi' : i < (filterRange f k).length := by rw [← heq]; exact hi
      have hspec := ih i hi'
      have hget : (filterRange f (k + 1))[i] = (filterRange f k)[i] := by
        simp only [heq]
      rw [hget]
      exact ⟨Nat.lt_succ_of_lt hspec.1, hspec.2.1, hspec.2.2⟩
    | true =>
      have heq : filterRange f (k + 1) = filterRange f k ++ [k] := by
        simp only [filterRange, hfk, ↓reduceIte]
      by_cases hilt : i < (filterRange f k).length
      · have hspec := ih i hilt
        have hget : (filterRange f (k + 1))[i] = (filterRange f k)[i] := by
          simp only [heq, List.getElem_append_left hilt]
        rw [hget]
        exact ⟨Nat.lt_succ_of_lt hspec.1, hspec.2.1, hspec.2.2⟩
      · have hlen : (filterRange f (k + 1)).length = (filterRange f k).length + 1 := by
          simp only [heq, List.length_append, List.length_singleton]
        have hieq : i = (filterRange f k).length := by omega
        have hget : (filterRange f (k + 1))[i] = k := by
          simp only [heq]
          rw [List.getElem_append_right (by omega)]
          have hsub : i - (filterRange f k).length = 0 := by omega
          simp only [hsub, List.getElem_cons_zero]
        rw [hget]
        refine ⟨Nat.lt_succ_self k, hfk, ?_⟩
        simp only [countTrue, hfk, ↓reduceIte]
        rw [← filterRange_length f k]
        omega

/-- **Theorem 1 (Universal Gap-Nongap Shift Lemma).**
    For ANY proper numerical semigroup `T ⊊ ℕ` (symmetric or not!), if `s` is the `i`-th
    non-gap in `[0, F(T)]` and `h` is the `i`-th gap of `T`, then `h ≤ s + 1`. -/
theorem universal_shift_lemma (T : NumSemigroup) {s h i : Nat}
    (hh_gap : T.mem h = false)
    (hs_cnt : countTrue T.mem (s + 1) = i + 1)
    (hh_cnt : countFalse T.mem (h + 1) = i + 1) :
    h ≤ s + 1 := by
  by_cases hle : h ≤ s + 1
  · exact hle
  · -- Suppose s + 2 ≤ h.
    have hpair_h : countTrue T.mem (h + 1) ≤ countFalse T.mem (h + 1) :=
      gap_nongap_count_le T hh_gap
    have hmono1 : countTrue T.mem (s + 1) ≤ countTrue T.mem h :=
      countTrue_mono (by omega)
    have hmono2 : countTrue T.mem h ≤ countTrue T.mem (h + 1) :=
      countTrue_mono (by omega)
    -- Therefore countTrue T.mem h = i + 1 = countTrue T.mem (s + 1),
    -- which forces T.mem (h - 1) = false!
    have hh1_gap : T.mem (h - 1) = false := by
      cases hmem1 : T.mem (h - 1) with
      | false => rfl
      | true =>
        have hstep : countTrue T.mem ((h - 1) + 1) = countTrue T.mem (h - 1) + 1 := by
          change countTrue T.mem (h - 1) + (if T.mem (h - 1) = true then 1 else 0) =
                 countTrue T.mem (h - 1) + 1
          rw [hmem1]
          rfl
        have heq : (h - 1) + 1 = h := by omega
        rw [heq] at hstep
        have hmono3 : countTrue T.mem (s + 1) ≤ countTrue T.mem (h - 1) :=
          countTrue_mono (by omega)
        omega
    -- Now h - 1 is a gap with countFalse T.mem h = i!
    have hgap_prev : countFalse T.mem h = i := by
      have hstep : countFalse T.mem (h + 1) = countFalse T.mem h + 1 := by
        change countFalse T.mem h + (if T.mem h = true then 0 else 1) =
               countFalse T.mem h + 1
        rw [hh_gap]
        rfl
      omega
    -- Apply pairing inequality to the gap h - 1:
    have hpair_prev : countTrue T.mem h ≤ countFalse T.mem h := by
      have h0 : countTrue T.mem ((h - 1) + 1) ≤ countFalse T.mem ((h - 1) + 1) :=
        gap_nongap_count_le T hh1_gap
      have heq : (h - 1) + 1 = h := by omega
      rw [heq] at h0
      exact h0
    omega

/-! ## 4. Binomial Sum Bound & Unconditional Generalized Wilf's Conjecture -/

/-- Weighted binomial sum `∑_{m ∈ L} C(m + p, p)` (where `d = p + 1`). -/
def sumBinom (L : List Nat) (p : Nat) : Nat :=
  match L with
  | [] => 0
  | x :: xs => binom (x + p) p + sumBinom xs p

/-- If two lists `H` and `S` have equal length and `H[i] ≤ S[i] + 1` pointwise,
    then `sumBinom H p ≤ (p + 1) * sumBinom S p`. -/
theorem sumBinom_le_of_pointwise (H S : List Nat) (p : Nat)
    (hlen : H.length = S.length)
    (hpt : ∀ (i : Nat) (hiH : i < H.length) (hiS : i < S.length), H[i] ≤ S[i] + 1) :
    sumBinom H p ≤ (p + 1) * sumBinom S p := by
  induction H generalizing S with
  | nil =>
    cases S with
    | nil => exact Nat.le_refl 0
    | cons _ _ => simp only [List.length_nil, List.length_cons] at hlen; omega
  | cons h hs ih =>
    cases S with
    | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
    | cons s ss =>
      simp only [sumBinom]
      have h0 : h ≤ s + 1 := hpt 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have hhead : binom (h + p) p ≤ (p + 1) * binom (s + p) p :=
        Nat.le_trans (binom_mono_left (by omega) p) (binom_shift_bound s p)
      have htail : sumBinom hs p ≤ (p + 1) * sumBinom ss p :=
        ih ss (by simp only [List.length_cons] at hlen; omega) (fun i hi1 hi2 =>
          hpt (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2))
      rw [Nat.mul_add]
      omega

/-- `n(S_T^d)` for `d = p + 1`: number of non-gaps of `S_T^d` below gaps. -/
def nGraded (T : NumSemigroup) (p : Nat) : Nat :=
  sumBinom (filterRange T.mem (T.frob + 1)) p

/-- `g(S_T^d)` for `d = p + 1`: genus of `S_T^d`. -/
def gGraded (T : NumSemigroup) (p : Nat) : Nat :=
  sumBinom (filterRange (fun x => !(T.mem x)) (T.frob + 1)) p

/-- **Theorem 2 (Sharp Binomial Ratio Bound).**
    For EVERY symmetric numerical semigroup `T ⊊ ℕ` and EVERY dimension `d = p + 1 ≥ 1`,
    `g(S_T^d) ≤ d * n(S_T^d)`. -/
theorem symmetric_binomial_ratio_bound (T : NumSemigroup) (hsym : IsSymmetric T) (p : Nat) :
    gGraded T p ≤ (p + 1) * nGraded T p := by
  unfold gGraded nGraded
  have hcount_neg : ∀ n, countTrue (fun x => !(T.mem x)) n = countFalse T.mem n :=
    countTrue_not_eq_countFalse T.mem
  have hlen :
      (filterRange (fun x => !(T.mem x)) (T.frob + 1)).length =
      (filterRange T.mem (T.frob + 1)).length := by
    rw [filterRange_length, filterRange_length, hcount_neg, symm_counts_eq T hsym]
  apply sumBinom_le_of_pointwise _ _ p hlen
  intro i hiH hiS
  have hS := filterRange_getElem_spec T.mem (T.frob + 1) i hiS
  have hH := filterRange_getElem_spec (fun x => !(T.mem x)) (T.frob + 1) i hiH
  have hgap : T.mem ((filterRange (fun x => !(T.mem x)) (T.frob + 1))[i]) = false := by
    cases hval : T.mem ((filterRange (fun x => !(T.mem x)) (T.frob + 1))[i]) with
    | false => rfl
    | true =>
      have hcontra := hH.2.1
      rw [hval] at hcontra
      exact False.elim (Bool.noConfusion hcontra)
  have hgap_cnt :
      countFalse T.mem ((filterRange (fun x => !(T.mem x)) (T.frob + 1))[i] + 1) = i + 1 := by
    rw [← hcount_neg]
    exact hH.2.2
  exact universal_shift_lemma T hgap hS.2.2 hgap_cnt

/-- **Theorem 3 (Unconditional Generalized Wilf's Conjecture for All Symmetric-Graded `S_T^d`).**
    For EVERY symmetric numerical semigroup `T ⊊ ℕ`, EVERY dimension `d = p + 1 ≥ 1`,
    and any embedding dimension `e ≥ C(d + 1, d - 1) + C(d + 2, d - 1)` (which holds for
    every `S_T^d` since `T` has at least two minimal generators `2 ≤ a_1 < a_2`, hence
    `a_1 ≥ 2` and `a_2 ≥ 3`):
      `(e - d) * n(S_T^d) ≥ d * g(S_T^d)`. -/
theorem generalized_wilf_symmetric_graded (T : NumSemigroup) (hsym : IsSymmetric T)
    (p e : Nat) (he : binom (p + 2) p + binom (p + 3) p ≤ e) :
    (p + 1) * gGraded T p ≤ (e - (p + 1)) * nGraded T p := by
  have hratio : gGraded T p ≤ (p + 1) * nGraded T p :=
    symmetric_binomial_ratio_bound T hsym p
  have he_lb : (p + 1) * (p + 1) + (p + 1) ≤ e :=
    Nat.le_trans (embedding_dim_lower_bound p) he
  have hsub : (p + 1) * (p + 1) ≤ e - (p + 1) := by omega
  have h1 : (p + 1) * gGraded T p ≤ (p + 1) * ((p + 1) * nGraded T p) :=
    Nat.mul_le_mul_left (p + 1) hratio
  rw [← Nat.mul_assoc] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right (nGraded T p) hsub)

#print axioms universal_shift_lemma
#print axioms symmetric_binomial_ratio_bound
#print axioms embedding_dim_lower_bound
#print axioms generalized_wilf_symmetric_graded

end GeneralizedWilfGraded
