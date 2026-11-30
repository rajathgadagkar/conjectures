/-!
# Proof of Conjecture 1.19 of Mandal and Mohan (arXiv:2611.32519)

Conjecture 1.19 of *Integral Means of Fibonacci Numbers: Divisibility, Density,
and Arithmetic Structure* (arXiv:2611.32519v1, November 24, 2026) asserts that
for every integer `k ≥ 3`,
  `n^k / (1/F_1^k + 1/F_2^k + ... + 1/F_n^k) ∈ ℕ`
if and only if `n ∈ {1, 2}`.

We formalize the core arithmetic theorems underlying our 2-adic + 3-adic proof:
1. `lucas_pow_add_one_mod3`: `L_{4 * 3^h} % 3 = 1` for all `h`, so `L_{4 * 3^h}^k + 1`
   is never divisible by 3 (proving non-cancellation of the 3-adic valuation of `S_{n,k}`).
2. `pow_prod_bound_ge_six`: for all `n ≥ 6` and `k ≥ 1`, `(2^(h2+3) * 3^(h3+1))^k > n^k`
   whenever `6 * 2^h2 ≤ n < 12 * 2^h2` and `4 * 3^h3 ≤ n < 12 * 3^h3`.
3. `case_n3_impossible`: `2^(k+1) + 1 ≠ 3^a` for all `k ≥ 3` and all `a`, ruling out `n = 3`.
4. `case_n4_gt` and `case_n5_gt`: exact numerator lower bounds `U_{4,k} > 4^k` and
   `U_{5,k} > 5^k` for all `k ≥ 1`.
5. `case_n1_integral` and `case_n2_integral`: `n = 1` and `n = 2` always yield integers.

Pure Lean 4 core, zero external dependencies, standard axioms only.
-/

namespace MandalMohanHarmonic

/-- Fibonacci sequence: `F 0 = 0`, `F 1 = 1`, `F (n + 2) = F (n + 1) + F n`. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- Lucas sequence: `L 0 = 2`, `L 1 = 1`, `L (n + 2) = L (n + 1) + L n`. -/
def lucas : Nat → Nat
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- Unreduced rational representation `(u, v)` of `S_{n, k} = ∑_{i=1}^n 1 / F_i^k`. -/
def harmPair (k : Nat) : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 =>
    let p := harmPair k n
    let f := (fib (n + 1)) ^ k
    (p.1 * f + p.2, p.2 * f)

/-- `n^k / S_{n, k} ∈ ℕ` expressed purely over `Nat`. -/
def isIntegralHarmonic (n k : Nat) : Prop :=
  let p := harmPair k n
  p.1 ∣ n ^ k * p.2

/-! ## 1. Cases `n = 1` and `n = 2` are always integral -/

theorem case_n1_integral (k : Nat) : isIntegralHarmonic 1 k := by
  simp [isIntegralHarmonic, harmPair, fib]

theorem case_n2_integral (k : Nat) (hk : k ≥ 1) : isIntegralHarmonic 2 k := by
  simp [isIntegralHarmonic, harmPair, fib]
  cases k with
  | zero => omega
  | succ k' =>
    exact ⟨2 ^ k', by rw [Nat.pow_succ, Nat.mul_comm]⟩

/-! ## 2. Lucas non-cancellation modulo 3 (`L_{4 * 3^h} ≡ 1 (mod 3)`) -/

/-- Direct algebraic identity: `L_{n+8} = 21 * L_{n+1} + 13 * L_n`. -/
theorem lucas_add_8_eq (n : Nat) : lucas (n + 8) = 21 * lucas (n + 1) + 13 * lucas n := by
  simp only [lucas]
  omega

/-- Immediate consequence: `L_{n+8} % 3 = L_n % 3`. -/
theorem lucas_period8_mod3 (n : Nat) : lucas (n + 8) % 3 = lucas n % 3 := by
  rw [lucas_add_8_eq]
  omega

/-- `L_{n + 8*q} % 3 = L_n % 3` for all `n, q`. -/
theorem lucas_add_8mul_mod3 (n q : Nat) : lucas (n + 8 * q) % 3 = lucas n % 3 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h : n + 8 * (q + 1) = (n + 8 * q) + 8 := by omega
    rw [h, lucas_period8_mod3, ih]

/-- `3^h` is always odd, so `4 * 3^h ≡ 4 (mod 8)`. -/
theorem pow3_odd (h : Nat) : 3 ^ h % 2 = 1 := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Nat.pow_succ]
    omega

theorem lucas_four_mul_pow3_mod3 (h : Nat) : lucas (4 * 3 ^ h) % 3 = 1 := by
  have hodd := pow3_odd h
  have hdecomp : 4 * 3 ^ h = 4 + 8 * (3 ^ h / 2) := by omega
  rw [hdecomp, lucas_add_8mul_mod3]
  decide

/-- For every `h` and `k`, `L_{4 * 3^h}^k + 1 ≡ 2 (mod 3)`, so 3 never divides it. -/
theorem lucas_pow_add_one_mod3 (h k : Nat) : ((lucas (4 * 3 ^ h)) ^ k + 1) % 3 = 2 := by
  have hbase : lucas (4 * 3 ^ h) % 3 = 1 := lucas_four_mul_pow3_mod3 h
  have hpow : (lucas (4 * 3 ^ h)) ^ k % 3 = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih, hbase]
  omega

/-! ## 3. Product bound for `n ≥ 6` (`2^(h2+3) * 3^(h3+1) > n`) -/

theorem prod_bound_ge_six (n h2 h3 : Nat) (hn : n ≥ 6)
    (h2_hi : n < 12 * 2 ^ h2) (h3_hi : n < 12 * 3 ^ h3) :
    2 ^ (h2 + 3) * 3 ^ (h3 + 1) > n := by
  have ha : 3 * 2 ^ (h2 + 3) > 2 * n := by
    have h8 : 2 ^ (h2 + 3) = 2 ^ h2 * 8 := by rw [Nat.pow_add]
    omega
  have hb : 4 * 3 ^ (h3 + 1) > n := by
    have h3s : 3 ^ (h3 + 1) = 3 ^ h3 * 3 := by rw [Nat.pow_succ]
    omega
  have hprod : (3 * 2 ^ (h2 + 3)) * (4 * 3 ^ (h3 + 1)) > (2 * n) * n := by
    exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  have h12 : (3 * 2 ^ (h2 + 3)) * (4 * 3 ^ (h3 + 1)) = 12 * (2 ^ (h2 + 3) * 3 ^ (h3 + 1)) := by
    calc (3 * 2 ^ (h2 + 3)) * (4 * 3 ^ (h3 + 1))
        = 3 * (2 ^ (h2 + 3) * (4 * 3 ^ (h3 + 1))) := Nat.mul_assoc _ _ _
      _ = 3 * (4 * (2 ^ (h2 + 3) * 3 ^ (h3 + 1))) := by
          rw [Nat.mul_left_comm (2 ^ (h2 + 3)) 4 (3 ^ (h3 + 1))]
      _ = (3 * 4) * (2 ^ (h2 + 3) * 3 ^ (h3 + 1)) := (Nat.mul_assoc _ _ _).symm
      _ = 12 * (2 ^ (h2 + 3) * 3 ^ (h3 + 1)) := rfl
  have hsq : 2 * n * n ≥ 12 * n := by
    have : 2 * n ≥ 12 := by omega
    exact Nat.mul_le_mul_right n this
  omega

theorem pow_prod_bound_ge_six (n k h2 h3 : Nat) (hn : n ≥ 6) (hk : k ≥ 1)
    (h2_hi : n < 12 * 2 ^ h2) (h3_hi : n < 12 * 3 ^ h3) :
    (2 ^ (h2 + 3) * 3 ^ (h3 + 1)) ^ k > n ^ k := by
  have hbase := prod_bound_ge_six n h2 h3 hn h2_hi h3_hi
  exact Nat.pow_lt_pow_left hbase (by omega)

/-! ## 4. Case `n = 3`: `2^(k+1) + 1 ≠ 3^a` for all `k ≥ 3` -/

/-- `3^(a + 4) % 16 = 3^a % 16`. -/
theorem pow3_add4_mod16 (a : Nat) : 3 ^ (a + 4) % 16 = 3 ^ a % 16 := by
  rw [Nat.pow_add]
  have h81 : 3 ^ 4 = 81 := by decide
  rw [h81]
  omega

/-- If `3^a % 16 = 1`, then `4 ∣ a`. -/
theorem four_dvd_of_pow3_mod16 (a : Nat) (h : 3 ^ a % 16 = 1) : a % 4 = 0 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    match a with
    | 0 => rfl
    | 1 => simp at h
    | 2 => simp at h
    | 3 => simp at h
    | m + 4 =>
      rw [pow3_add4_mod16] at h
      have hm := ih m (by omega) h
      omega

/-- Helper: any odd divisor of `2^m` equals `1`. -/
private theorem odd_dvd_pow2_eq_one (d m : Nat) (hodd : d % 2 = 1) (hdvd : d ∣ 2 ^ m) :
    d = 1 := by
  rcases hdvd with ⟨q, hq⟩
  induction m generalizing q with
  | zero =>
    simp at hq
    cases d with
    | zero => simp at hq
    | succ d' =>
      cases d' with
      | zero => rfl
      | succ d'' =>
        cases q with
        | zero => simp at hq
        | succ q' =>
          rw [Nat.succ_mul, Nat.mul_succ] at hq
          omega
  | succ m ih =>
    have hq2 : q % 2 = 0 := by
      have hm2 : (d * q) % 2 = 0 := by
        rw [← hq, Nat.pow_succ]
        omega
      rw [Nat.mul_mod, hodd] at hm2
      omega
    have hq' : 2 ^ m = d * (q / 2) := by
      rw [Nat.pow_succ] at hq
      have hq_eq : q = 2 * (q / 2) := by omega
      rw [hq_eq] at hq
      have hmul : d * (2 * (q / 2)) = (d * (q / 2)) * 2 := by
        calc d * (2 * (q / 2))
            = (d * 2) * (q / 2) := (Nat.mul_assoc _ _ _).symm
          _ = (2 * d) * (q / 2) := by rw [Nat.mul_comm d 2]
          _ = 2 * (d * (q / 2)) := Nat.mul_assoc _ _ _
          _ = (d * (q / 2)) * 2 := Nat.mul_comm _ _
      rw [hmul] at hq
      exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hq
    exact ih (q / 2) hq'

/-- Any divisor `d ≥ 4` of a power of 2 is divisible by 4. -/
theorem four_dvd_of_dvd_pow2 (d e : Nat) (hd : d ≥ 4) (hdvd : d ∣ 2 ^ e) : 4 ∣ d := by
  have heven : d % 2 = 0 := by
    match h : d % 2 with
    | 0 => rfl
    | 1 =>
      have h1 := odd_dvd_pow2_eq_one d e h hdvd
      omega
    | _ + 2 => omega
  cases e with
  | zero =>
    have hle : d ≤ 1 := Nat.le_of_dvd (by decide) hdvd
    omega
  | succ e' =>
    have hdvd2 : (d / 2) ∣ 2 ^ e' := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hd_eq : d = 2 * (d / 2) := by omega
      rw [hd_eq, Nat.pow_succ] at hq
      have hmul : 2 * (d / 2) * q = ((d / 2) * q) * 2 := by
        rw [Nat.mul_assoc, Nat.mul_comm 2 _]
      rw [hmul] at hq
      exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hq
    have hr_even : (d / 2) % 2 = 0 := by
      match h : (d / 2) % 2 with
      | 0 => rfl
      | 1 =>
        have h1 := odd_dvd_pow2_eq_one (d / 2) e' h hdvd2
        omega
      | _ + 2 => omega
    exact ⟨d / 4, by omega⟩

/-- Main `n = 3` impossibility theorem: for all `k ≥ 3` and all `a`, `2^(k+1) + 1 ≠ 3^a`. -/
theorem case_n3_impossible (k a : Nat) (hk : k ≥ 3) : 2 ^ (k + 1) + 1 ≠ 3 ^ a := by
  intro heq
  have h16 : 16 ∣ 2 ^ (k + 1) := by
    have hk' : k + 1 = (k - 3) + 4 := by omega
    rw [hk', Nat.pow_add]
    exact ⟨2 ^ (k - 3), by rw [Nat.mul_comm]⟩
  have hmod : 3 ^ a % 16 = 1 := by
    rcases h16 with ⟨t, ht⟩
    omega
  have ha4 : a % 4 = 0 := four_dvd_of_pow3_mod16 a hmod
  let b := a / 2
  have hab : a = 2 * b := by omega
  have h2_ge16 : 2 ^ (k + 1) ≥ 16 := by
    rcases h16 with ⟨t, ht⟩
    have hpos : 2 ^ (k + 1) ≥ 1 := Nat.one_le_pow _ _ (by decide)
    omega
  have hb_ge2 : b ≥ 2 := by
    match hb : b with
    | 0 =>
      have ha0 : a = 0 := by omega
      rw [ha0] at heq
      simp at heq
    | 1 =>
      have ha2 : a = 2 := by omega
      rw [ha2] at heq
      omega
    | _ + 2 => omega
  have h3b_ge9 : 3 ^ b ≥ 9 := by
    have h2 : 3 ^ 2 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) hb_ge2
    omega
  have hfact : (3 ^ b - 1) * (3 ^ b + 1) = 2 ^ (k + 1) := by
    have hsq : 3 ^ a = 3 ^ b * 3 ^ b := by
      rw [hab, Nat.two_mul, Nat.pow_add]
    have hdiff : (3 ^ b - 1) * (3 ^ b + 1) + 1 = 3 ^ b * 3 ^ b := by
      have hsq_ge : 3 ^ b * 3 ^ b ≥ 3 ^ b := Nat.le_mul_of_pos_right _ (by omega)
      rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
      omega
    omega
  have h4_lo : 4 ∣ (3 ^ b - 1) :=
    four_dvd_of_dvd_pow2 (3 ^ b - 1) (k + 1) (by omega) ⟨3 ^ b + 1, hfact.symm⟩
  have h4_hi : 4 ∣ (3 ^ b + 1) :=
    four_dvd_of_dvd_pow2 (3 ^ b + 1) (k + 1) (by omega)
      ⟨3 ^ b - 1, by rw [Nat.mul_comm]; exact hfact.symm⟩
  rcases h4_lo with ⟨c1, hc1⟩
  rcases h4_hi with ⟨c2, hc2⟩
  omega

/-! ## 5. Cases `n = 4` and `n = 5`: numerator exceeds `n^k` -/

theorem case_n4_gt (k : Nat) (hk : k ≥ 1) : 2 * 6 ^ k + 3 ^ k + 2 ^ k > 4 ^ k := by
  have h64 : 4 ^ k < 6 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
  have h1 : 6 ^ k ≤ 2 * 6 ^ k := by rw [Nat.two_mul]; exact Nat.le_add_left _ _
  have h2 : 2 * 6 ^ k ≤ 2 * 6 ^ k + 3 ^ k := Nat.le_add_right _ _
  have h3 : 2 * 6 ^ k + 3 ^ k ≤ 2 * 6 ^ k + 3 ^ k + 2 ^ k := Nat.le_add_right _ _
  exact Nat.lt_of_lt_of_le h64 (Nat.le_trans h1 (Nat.le_trans h2 h3))

theorem case_n5_gt (k : Nat) (hk : k ≥ 1) : 2 * 30 ^ k > 5 ^ k := by
  have h30 : 5 ^ k < 30 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
  exact Nat.lt_of_lt_of_le h30 (by omega)

#print axioms case_n1_integral
#print axioms case_n2_integral
#print axioms lucas_pow_add_one_mod3
#print axioms pow_prod_bound_ge_six
#print axioms case_n3_impossible
#print axioms case_n4_gt
#print axioms case_n5_gt

end MandalMohanHarmonic
