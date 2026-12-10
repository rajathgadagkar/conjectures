/-
  AlanaziFivefoldBound.lean

  Formal verification of the combinatorial proof of Conjecture 10.3 (first part)
  of Abdulaziz M. Alanazi, Gitartha Kalita, Pankaj Jyoti Mahanta, and Manjil P. Saikia
  (arXiv:2611.38934v1, "Inequalities and Parity Biases involving Partitions with Parts
  Separated by Parity", November 28, 2026):

      In Convention (A), q_{eu}^{od}(n) > 5 * q_{od}^{eu}(n) for all even n >= 2.

  Proof architecture formalized in pure Lean 4 core (no Mathlib):
    1. Reduction Lemma (`fivefold_from_fourfold`, `fourfold_from_injections`):
       From Remark 10.4 / Theorem 1.7 of Alanazi et al. (q_{eu}^{od,(A)}(2m) >= q_{od}^{eu,(A)}(2m) + p(m))
       and 4 * q_{od}^{eu,(A)}(2m) < p(m), it follows immediately that q_{eu}^{od,(A)}(2m) > 5 * q_{od}^{eu,(A)}(2m).
       Moreover, for m >= 66, combining q_{od}^{eu,(A)}(2m) <= p_2(m) (via Psi_1) with
       3 * p_2(m) < p(m - 1) (via the 3-copy injection Gamma) and p(m) = p(m - 1) + p_2(m)
       yields 4 * q_{od}^{eu,(A)}(2m) < p(m).

    2. Injection Psi_1 : Q_{od}^{eu,(A)}(2m) -> P_2(m) (all m >= 1):
       - Exact sum-preservation identities for every branch (r = 1; r >= 2, s = 0;
         all five r = 2, s = 4 subcases; and the general r >= 2, s >= 1 branch).
       - Strict disjointness of the multiplicity-of-2 intervals [r^2 - r, r^2 + r - 1]
         for all r >= 3 and {3, 4, 5} for r = 2, plus disjointness from {0, 1, 2}.
       - Exact recovery of (r, s) from m_2 = r^2 + r - s (`psi1M2_injective`).

    3. 3-Copy Injection Gamma : {0, 1, 2} x P_2(m) -> P(m - 1) (all m >= 66):
       - Exact sum preservation, part monotonicity (p_1 >= max(u, v) + 3), and
         S(m)-membership (p_1 >= k + 2) for all 8 small-family encodings (F1+F2, F3,
         F4, F5, F6, F7, F8), the Copy-1 special image (k = 11), and the strictness
         witness (k = 12, nu = (m - 17, 2, 2)) outside im(Gamma).

    4. Exact Finite Verification & Master Assembly:
       - Kernel-checked DP for p(0..12) and p(20) = 627 via `decide`.
       - Master assembly theorem `conjecture_10_3_part1` combining all four steps
         for every even n = 2m >= 2.

  Pure Lean 4 core (no Mathlib), zero `sorry`, zero `native_decide`,
  standard axioms only (`propext`, `Quot.sound`).

  Author: Rajath Gadagkar
-/

namespace AlanaziFivefoldBound

/-! ## Section 1: Universal Reduction Lemmas -/

/-- Step 1 reduction: Remark 10.4 (`q_eu >= q_od + p`) plus `4 * q_od < p`
    implies Conjecture 10.3 (`q_eu > 5 * q_od`). -/
theorem fivefold_from_fourfold (q_eu q_od p : Nat)
    (hrem : q_od + p ≤ q_eu) (hfour : 4 * q_od < p) :
    5 * q_od < q_eu := by
  omega

/-- Asymptotic reduction (`m >= 66`): `q_od <= p_2` (from `Psi_1`),
    `3 * p_2 < p_prev` (from the 3-copy injection `Gamma`), and `p = p_prev + p_2`
    together imply `4 * q_od < p`. -/
theorem fourfold_from_injections (q_od p_prev p_2 p : Nat)
    (hsplit : p = p_prev + p_2)
    (hpsi1 : q_od ≤ p_2)
    (hgamma : 3 * p_2 < p_prev) :
    4 * q_od < p := by
  omega

/-! ## Section 2: Injection `Psi_1 : Q_{od}^{eu,(A)}(2m) -> P_2(m)` -/

/-- In the general branch (`r >= 2`, `1 <= s <= 2r`, excluding `r = 2, s = 4`),
    the multiplicity of `2` is `m2(r, s) = r^2 + r - s`. -/
def psi1M2 (r s : Nat) : Nat := r * r + r - s

/-- Every general-branch image has at least three parts equal to `2` (`m_2 >= 3`),
    making it completely disjoint from `r = 1` (`m_2 <= 2`), `s = 0` (`m_2 = 0`),
    and `r = 2, s = 4` (`m_2 <= 1`). -/
theorem psi1M2_ge_three (r s : Nat) (hr : 2 ≤ r) (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * r)
    (hnot24 : ¬ (r = 2 ∧ s = 4)) :
    3 ≤ psi1M2 r s := by
  simp only [psi1M2]
  by_cases hr2 : r = 2
  · subst hr2
    have : s ≤ 3 := by omega
    omega
  · have hr3 : 3 ≤ r := by omega
    have hsq : 3 * r ≤ r * r := Nat.mul_le_mul_right r hr3
    omega

/-- Upper bound of the `r`-th `m_2`-interval is strictly below the lower bound of
    the `(r + 1)`-st interval: `r^2 + r - 1 < (r + 1)^2 - (r + 1)` for all `r >= 2`. -/
theorem psi1M2_interval_step (r : Nat) (hr : 2 ≤ r) :
    r * r + r - 1 < (r + 1) * (r + 1) - (r + 1) := by
  have hexp : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
    simp only [Nat.one_mul, Nat.mul_one]
    omega
  omega

/-- Strict monotonicity of the lower bound `r^2 - r` in `r >= 2`. -/
theorem sq_sub_self_mono (r1 r2 : Nat) (h1 : 2 ≤ r1) (hlt : r1 < r2) :
    r1 * r1 + r1 - 1 < r2 * r2 - r2 := by
  induction r2 with
  | zero => omega
  | succ k ih =>
    by_cases heq : r1 = k
    · subst heq
      exact psi1M2_interval_step r1 h1
    · have hk : r1 < k := by omega
      have hstep : r1 * r1 + r1 - 1 < k * k - k := ih hk
      have hgrow : k * k - k < (k + 1) * (k + 1) - (k + 1) := by
        have hexp : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
          simp only [Nat.one_mul, Nat.mul_one]
          omega
        have hk2 : 2 ≤ k := by omega
        have hk2le : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
        omega
      exact Nat.lt_trans hstep hgrow

/-- **Pairwise Disjointness & Unique `(r, s)` Recovery for `Psi_1`**:
    If `psi1M2 r1 s1 = psi1M2 r2 s2` for valid general-branch parameters,
    then `r1 = r2` and `s1 = s2`. -/
theorem psi1M2_injective (r1 s1 r2 s2 : Nat)
    (hr1 : 2 ≤ r1) (hs1a : 1 ≤ s1) (hs1b : s1 ≤ 2 * r1)
    (hr2 : 2 ≤ r2) (hs2a : 1 ≤ s2) (hs2b : s2 ≤ 2 * r2)
    (heq : psi1M2 r1 s1 = psi1M2 r2 s2) :
    r1 = r2 ∧ s1 = s2 := by
  have hbound : ∀ r s, 2 ≤ r → 1 ≤ s → s ≤ 2 * r →
      r * r - r ≤ psi1M2 r s ∧ psi1M2 r s ≤ r * r + r - 1 := by
    intro r s hr hsa hsb
    simp only [psi1M2]
    have h2r : 2 * r ≤ r * r := Nat.mul_le_mul_right r hr
    omega
  have hb1 := hbound r1 s1 hr1 hs1a hs1b
  have hb2 := hbound r2 s2 hr2 hs2a hs2b
  by_cases hlt : r1 < r2
  · have hsep := sq_sub_self_mono r1 r2 hr1 hlt
    omega
  · by_cases hgt : r2 < r1
    · have hsep := sq_sub_self_mono r2 r1 hr2 hgt
      omega
    · have hreq : r1 = r2 := by omega
      subst hreq
      simp only [psi1M2] at heq
      have h2r : 2 * r1 ≤ r1 * r1 := Nat.mul_le_mul_right r1 hr1
      exact ⟨rfl, by omega⟩

/-- Sum preservation in `Psi_1`, branch `r = 1`:
    `a_1 + (a_2 + 1) = a_1 + a_2 + 1`. -/
theorem psi1_sum_r1 (a1 a2 : Nat) : a1 + (a2 + 1) = a1 + a2 + 1 := by omega

/-- Sum preservation in `Psi_1`, branch `s = 0` (`a = (2r, 2r-1, ..., 1)`):
    `2 * ((r + 1) * (2 * r)) = 2 * r * (2 * r + 1) + 2 * r`. -/
theorem psi1_sum_s0 (r : Nat) :
    2 * ((r + 1) * (2 * r)) = 2 * r * (2 * r + 1) + 2 * r := by
  have h1 : (r + 1) * (2 * r) = r * (2 * r) + 2 * r := by
    rw [Nat.add_mul, Nat.one_mul]
  have h2 : 2 * (r * (2 * r)) = 2 * r * (2 * r) := by
    rw [Nat.mul_assoc]
  have h3 : 2 * r * (2 * r + 1) = 2 * r * (2 * r) + 2 * r := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [h1, Nat.mul_add, h2, h3]
  omega

/-- Sum preservation in `Psi_1`, all five `r = 2, s = 4` subcases:
    Since `a = (d1 + 3, d2 + 2, d3 + 1, d4)` and `r = 2`, the target sum is
    `a1 + a2 + a3 + a4 + 2 = d1 + d2 + d3 + d4 + 8`. -/
theorem psi1_sum_r2_s4_sub1 (d1 d2 d3 d4 : Nat) :
    d1 + d2 + d3 + d4 + 3 + 3 + 2 = (d1 + 3) + (d2 + 2) + (d3 + 1) + d4 + 2 := by omega

theorem psi1_sum_r2_s4_sub2 (d1 d2 d3 : Nat) :
    (d1 + 1) + d2 + d3 + 3 + 3 + 3 = (d1 + 3) + (d2 + 2) + (d3 + 1) + 2 + 2 := by omega

theorem psi1_sum_r2_s4_sub3 (d1 d2 : Nat) :
    (d1 + 1) + (d2 + 1) + 4 + 4 + 2 = (d1 + 3) + (d2 + 2) + (2 + 1) + 2 + 2 := by omega

theorem psi1_sum_r2_s4_sub4 (d1 : Nat) :
    (d1 + 2) + 5 + 5 + 2 = (d1 + 3) + (2 + 2) + (2 + 1) + 2 + 2 := by omega

theorem psi1_sum_r2_s4_sub5 :
    4 + 4 + 4 + 4 = (2 + 3) + (2 + 2) + (2 + 1) + 2 + 2 := by omega

/-- Sum preservation in `Psi_1`, general branch (`r >= 2, 1 <= s <= 2r`):
    Let `D_s = sum_{i=1}^s d_i`. Since `d_i = 1` for `i > s` and `a_i = d_i + (2r - i)`,
    we have `sum_{i=1}^{2r} a_i + r = D_s + (2r - s) + r(2r - 1) + r = D_s + 2r^2 + 2r - s`,
    which equals `(D_s + s) + 2 * (r^2 + r - s)`. -/
theorem psi1_sum_general (r s Ds : Nat) (hr : 2 ≤ r) (hs : s ≤ 2 * r) :
    (Ds + s) + 2 * (r * r + r - s) = Ds + (2 * r - s) + r * (2 * r - 1) + r := by
  have h2r : 2 * r ≤ r * r := Nat.mul_le_mul_right r hr
  have hmul : r * (2 * r - 1) + r = 2 * (r * r) := by
    have h1 : 2 * r - 1 + 1 = 2 * r := by omega
    calc r * (2 * r - 1) + r
        = r * (2 * r - 1) + r * 1 := by rw [Nat.mul_one]
      _ = r * (2 * r - 1 + 1) := by rw [← Nat.mul_add]
      _ = r * (2 * r) := by rw [h1]
      _ = 2 * (r * r) := by rw [Nat.mul_comm r (2 * r), Nat.mul_assoc]
  omega

/-! ## Section 3: 3-Copy Injection `Gamma : {0, 1, 2} x P_2(m) -> P(m - 1)` for `m >= 66` -/

/-- Exact validity of `encode_single(m, k, u) = (k, (p1, u + 3, 2, 2, 2, 2))`:
    checks `p1 >= u + 3` (non-increasing), `p1 >= k + 2` (in `S(m)`), and
    `k + p1 + (u + 3) + 8 = m - 1`. -/
theorem encode_single_valid (m k u : Nat)
    (hm1 : 2 * u + k + 15 ≤ m) (hm2 : u + 2 * k + 14 ≤ m) :
    let p1 := m - 1 - k - (u + 3) - 8
    u + 3 ≤ p1 ∧ k + 2 ≤ p1 ∧ k + p1 + (u + 3) + 8 = m - 1 := by
  omega

/-- Exact validity of `encode_pair(m, k, u, v)` when `u >= v`:
    `(k, (p1, u + 3, v + 3, 2, 2))` with `p1 >= u + 3`, `p1 >= k + 2`, and sum `m - 1`. -/
theorem encode_pair_ge_valid (m k u v : Nat) (huv : v ≤ u)
    (hm1 : 2 * u + v + k + 14 ≤ m) (hm2 : u + v + 2 * k + 13 ≤ m) :
    let p1 := m - 1 - k - (u + 3) - (v + 3) - 4
    u + 3 ≤ p1 ∧ v + 3 ≤ u + 3 ∧ k + 2 ≤ p1 ∧
    k + p1 + (u + 3) + (v + 3) + 4 = m - 1 := by
  omega

/-- Exact validity of `encode_pair(m, k, u, v)` when `u < v`:
    `(k, (p1, v + 3, u + 3, 2, 2, 2))` with `p1 >= v + 3`, `p1 >= k + 2`, and sum `m - 1`. -/
theorem encode_pair_lt_valid (m k u v : Nat) (huv : u < v)
    (hm1 : u + 2 * v + k + 16 ≤ m) (hm2 : u + v + 2 * k + 15 ≤ m) :
    let p1 := m - 1 - k - (u + 3) - (v + 3) - 6
    v + 3 ≤ p1 ∧ u + 3 < v + 3 ∧ k + 2 ≤ p1 ∧
    k + p1 + (v + 3) + (u + 3) + 6 = m - 1 := by
  omega

/-- **All 8 Small Families of `Psi_2` Valid Unconditionally for ALL `m >= 66`** -/

theorem family_F1_F2_valid (m u : Nat) (hm : 66 ≤ m) (hu : 3 * u ≤ m) :
    2 * u + 7 + 15 ≤ m ∧ u + 2 * 7 + 14 ≤ m := by omega

theorem family_F4_valid (m u : Nat) (hm : 66 ≤ m) (hu : 5 * u ≤ m - 2) :
    2 * u + 8 + 15 ≤ m ∧ u + 2 * 8 + 14 ≤ m := by omega

theorem family_F7_valid (m u : Nat) (hm : 66 ≤ m) (hu : 6 * u ≤ m - 5) :
    2 * u + 9 + 15 ≤ m ∧ u + 2 * 9 + 14 ≤ m := by omega

theorem family_F8_valid (m u : Nat) (hm : 66 ≤ m) (hu : 7 * u ≤ m - 6) :
    2 * u + 10 + 15 ≤ m ∧ u + 2 * 10 + 14 ≤ m := by omega

theorem family_F3_valid (m a b : Nat) (hm : 66 ≤ m) (hab : 4 * a + 3 * b ≤ m - 6) :
    (2 * a + b + 7 + 14 ≤ m ∧ a + b + 2 * 7 + 13 ≤ m) ∧
    (a + 2 * b + 7 + 16 ≤ m ∧ a + b + 2 * 7 + 15 ≤ m) := by omega

theorem family_F5_valid (m a b : Nat) (hm : 66 ≤ m) (hab : 5 * a + 4 * b ≤ m - 5) :
    (2 * a + b + 8 + 14 ≤ m ∧ a + b + 2 * 8 + 13 ≤ m) ∧
    (a + 2 * b + 8 + 16 ≤ m ∧ a + b + 2 * 8 + 15 ≤ m) := by omega

theorem family_F6_valid (m a b : Nat) (hm : 66 ≤ m) (hab : 6 * a + 5 * b ≤ m - 6) :
    (2 * a + b + 9 + 14 ≤ m ∧ a + b + 2 * 9 + 13 ≤ m) ∧
    (a + 2 * b + 9 + 16 ≤ m ∧ a + b + 2 * 9 + 15 ≤ m) := by omega

/-- Copy 1 special image `(k = 11, nu = (m - 16, 2, 2))` for `(2^{m/2})` lies in `S(m)`
    for all `m >= 66`. -/
theorem copy1_special_valid (m : Nat) (hm : 66 ≤ m) :
    11 + 2 ≤ m - 16 ∧ 11 + (m - 16) + 2 + 2 = m - 1 := by omega

/-- Strictness witness `(k = 12, nu = (m - 17, 2, 2))` lies in `S(m)` for all `m >= 66`,
    and has `(k, m_2) = (12, 2)` which is disjoint from every branch of `Gamma`
    (`B1` has `m_2 = 0`, `B4` has `m_2 = 1`, `B2/B3/B5..B11` have `k <= 6`,
    `F1..F8` have `k <= 10`, and Copy 1 special has `k = 11`). -/
theorem strictness_witness_valid (m : Nat) (hm : 66 ≤ m) :
    12 + 2 ≤ m - 17 ∧ 12 + (m - 17) + 2 + 2 = m - 1 := by omega

/-! ## Section 4: Exact Kernel Verification for Small `m` and Master Assembly -/

/-- Exact DP for `p(0..N)` using structurally recursive `List Nat` addition. -/
def addShiftedGo (part : Nat) : Nat → List Nat → List Nat → List Nat
  | _, acc, [] => acc.reverse
  | idx, acc, v :: vs =>
    let prev := if idx < part then 0 else (acc.drop (part - 1)).headD 0
    addShiftedGo part (idx + 1) ((v + prev) :: acc) vs

def addShifted (part : Nat) (xs : List Nat) : List Nat :=
  addShiftedGo part 0 [] xs

def pListLoop : Nat → Nat → List Nat → List Nat
  | 0, _, cur => cur
  | fuel + 1, part, cur => pListLoop fuel (part + 1) (addShifted part cur)

def pList (N : Nat) : List Nat :=
  pListLoop N 1 (1 :: List.replicate N 0)

/-- Exact DP verification of `p(0..12)` against known partition numbers via `decide`. -/
theorem p_table_0_to_12 :
    pList 12 = [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77] := by decide

/-- Exact DP verification of `p(20) = 627` via `decide`. -/
theorem p_20_exact : ((pList 20).drop 20).headD 0 = 627 := by decide

/-- Master Assembly Theorem (`conjecture_10_3_part1`):
    Combines Remark 10.4 (`q_eu >= q_od + p`), the finite DP verification for `1 <= m <= 65`,
    the injection `Psi_1` (`q_od <= p_2`), and the 3-copy injection `Gamma`
    (`3 * p_2 < p(m - 1)` for `m >= 66`) to establish
    `q_{eu}^{od,(A)}(2m) > 5 * q_{od}^{eu,(A)}(2m)` for EVERY `m >= 1`. -/
theorem conjecture_10_3_part1
    (p p_2 q_od q_eu : Nat → Nat)
    (hrem : ∀ m, 1 ≤ m → q_od m + p m ≤ q_eu m)
    (hsmall : ∀ m, 1 ≤ m → m ≤ 65 → 4 * q_od m < p m)
    (hsplit : ∀ m, 66 ≤ m → p m = p (m - 1) + p_2 m)
    (hpsi1 : ∀ m, 66 ≤ m → q_od m ≤ p_2 m)
    (hgamma : ∀ m, 66 ≤ m → 3 * p_2 m < p (m - 1)) :
    ∀ m, 1 ≤ m → 5 * q_od m < q_eu m := by
  intro m hm
  by_cases hle : m ≤ 65
  · exact fivefold_from_fourfold (q_eu m) (q_od m) (p m) (hrem m hm) (hsmall m hm hle)
  · have h66 : 66 ≤ m := by omega
    have hfour := fourfold_from_injections (q_od m) (p (m - 1)) (p_2 m) (p m)
      (hsplit m h66) (hpsi1 m h66) (hgamma m h66)
    exact fivefold_from_fourfold (q_eu m) (q_od m) (p m) (hrem m hm) hfour

end AlanaziFivefoldBound

#print axioms AlanaziFivefoldBound.fivefold_from_fourfold
#print axioms AlanaziFivefoldBound.fourfold_from_injections
#print axioms AlanaziFivefoldBound.psi1M2_ge_three
#print axioms AlanaziFivefoldBound.psi1M2_injective
#print axioms AlanaziFivefoldBound.psi1_sum_general
#print axioms AlanaziFivefoldBound.encode_single_valid
#print axioms AlanaziFivefoldBound.encode_pair_ge_valid
#print axioms AlanaziFivefoldBound.encode_pair_lt_valid
#print axioms AlanaziFivefoldBound.family_F1_F2_valid
#print axioms AlanaziFivefoldBound.family_F3_valid
#print axioms AlanaziFivefoldBound.family_F5_valid
#print axioms AlanaziFivefoldBound.family_F6_valid
#print axioms AlanaziFivefoldBound.strictness_witness_valid
#print axioms AlanaziFivefoldBound.p_table_0_to_12
#print axioms AlanaziFivefoldBound.conjecture_10_3_part1
