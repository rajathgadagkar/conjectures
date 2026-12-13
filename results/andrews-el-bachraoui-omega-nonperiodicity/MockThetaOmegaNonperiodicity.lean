/-
  MockThetaOmegaNonperiodicity.lean
  Pure Lean 4 core (v4.36.0, zero Mathlib, zero sorry, standard axioms only).

  Algebraic and arithmetic core of the unconditional proof of
  Andrews--El Bachraoui Conjecture 1 (arXiv:2612.08279v1, Section 6):
  for every integer m >= 2 (in particular every odd prime p), the
  coefficients of q * omega(q) are not eventually periodic modulo m.

  Formalized components:
    1. Exact bijection between Watson's Appell--Lerch exponents
       3*n^2 + 3*n + 1 + k*(2*n + 1) = M and odd divisors d | (4*M - 1)
       with 3*d^2 <= 4*M - 1 (equality iff k = 0).
    2. Character chi4 on odd integers, multiplicativity, and
       chi4 (3 * u) = -chi4 u; exact cancellation identity at
       M_k = 3*k^2 + 3*k + 1 for every odd N = 2*k + 1 with 3 ∤ N,
       including the exact prime evaluation c(M_k) = 1 for q > 3, q ≡ 1 (mod 4).
    3. Pentagonal gap bounds for e(j) = j*(3*j - 1) around M_k = 3*k^2 + 3*k + 1:
       for 2*k + 1 > D and 0 <= i <= D, e(j) + i <= M_k iff |j| <= k.
    4. Exact 2T-periodicity of the signed weight w_r(j), the symmetric
       telescoping sum shift S(k + 2*p*T) - S(k) ≡ 0 (mod p), and the
       quadratic congruence M(k + 2*p*T) ≡ M(k) (mod T).
    5. Minimal-pair uniqueness lemma: for any integers q1, q2 > 3 and any
       (x0, y0) in S = {(x, y) : 1/3 < q1^x * q2^y < 1} minimizing |x| + |y|,
       a = |x0| >= 1, b = |y0| >= 1, and (x0, y0) is the unique element of
       S in [-a, a] x [-b, b].
    6. Parity obstruction for p = 2 (M_k < M_k + T < M_{k+1} for 6*k + 6 > T)
       and the final modular contradiction (1 ≡ 3 (mod p) impossible for odd p >= 3).
-/

namespace AndrewsElBachraouiOmega

/-! ### 1. Dirichlet character chi4 and divisor-exponent bijection -/

/-- The primitive character mod 4: +1 if d ≡ 1 (mod 4), -1 if d ≡ 3 (mod 4), 0 if even. -/
def chi4 (d : Nat) : Int :=
  match d % 4 with
  | 1 => 1
  | 3 => -1
  | _ => 0

theorem chi4_odd_sq (d : Nat) (hd : d % 2 = 1) : (d * d) % 4 = 1 := by
  have hmod : (d * d) % 4 = ((d % 4) * (d % 4)) % 4 := Nat.mul_mod d d 4
  have h1 : d % 4 = 1 ∨ d % 4 = 3 := by omega
  rcases h1 with h | h <;> simp [hmod, h]

theorem chi4_mul (a b : Nat) (ha : a % 2 = 1) (hb : b % 2 = 1) :
    chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  have hmod : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
  have ha' : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have hb' : b % 4 = 1 ∨ b % 4 = 3 := by omega
  rcases ha' with ha1 | ha3
  · rcases hb' with hb1 | hb3
    · simp [hmod, ha1, hb1]
    · simp [hmod, ha1, hb3]
  · rcases hb' with hb1 | hb3
    · simp [hmod, ha3, hb1]
    · simp [hmod, ha3, hb3]

theorem chi4_three : chi4 3 = -1 := rfl

theorem chi4_mul_three (u : Nat) (hu : u % 2 = 1) :
    chi4 (3 * u) = -chi4 u := by
  rw [chi4_mul 3 u (by decide) hu, chi4_three]
  omega

theorem chi4_sign_odd (n : Nat) :
    chi4 (2 * n + 1) = if n % 2 = 0 then 1 else -1 := by
  unfold chi4
  by_cases h : n % 2 = 0
  · have hm : (2 * n + 1) % 4 = 1 := by omega
    simp [h, hm]
  · have hm : (2 * n + 1) % 4 = 3 := by omega
    simp [h, hm]

/-- Forward direction of the Watson exponent-to-divisor bijection:
    if M = 3*n^2 + 3*n + 1 + k*(2*n + 1), then d = 2*n + 1 divides 4*M - 1
    with quotient 3*d + 4*k >= 3*d (equality iff k = 0). -/
theorem watson_exp_to_divisor (n k : Nat) :
    4 * (3 * n * n + 3 * n + 1 + k * (2 * n + 1)) - 1 =
      (2 * n + 1) * (3 * (2 * n + 1) + 4 * k) := by
  have h1 : 4 * (3 * n * n + 3 * n + 1 + k * (2 * n + 1)) =
      (2 * n + 1) * (3 * (2 * n + 1) + 4 * k) + 1 := by
    grind
  omega

/-- Reverse direction of the Watson exponent-to-divisor bijection:
    for any M >= 1 and any d dividing 4*M - 1 with 3*d^2 <= 4*M - 1,
    d is odd (d = 2*n + 1), e = (4*M - 1)/d satisfies e >= 3*d and 4 | (e - 3*d),
    and k = (e - 3*d)/4 recovers 3*n^2 + 3*n + 1 + k*(2*n + 1) = M. -/
theorem divisor_to_watson_exp (M d e : Nat) (hM : M ≥ 1)
    (hprod : d * e = 4 * M - 1) (hbound : 3 * d * d ≤ 4 * M - 1) :
    d % 2 = 1 ∧
    3 * d ≤ e ∧
    (e - 3 * d) % 4 = 0 ∧
    3 * (d / 2) * (d / 2) + 3 * (d / 2) + 1 + ((e - 3 * d) / 4) * d = M ∧
    (3 * d * d = 4 * M - 1 ↔ (e - 3 * d) / 4 = 0) := by
  have hd_pos : d > 0 := by
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · rw [Nat.zero_mul] at hprod; omega
    · exact hpos
  have hd_odd : d % 2 = 1 := by
    have hmod2 : (d * e) % 2 = ((d % 2) * (e % 2)) % 2 := Nat.mul_mod d e 2
    have hrhs : (4 * M - 1) % 2 = 1 := by omega
    rw [hprod, hrhs] at hmod2
    rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
    · rw [hd0, Nat.zero_mul] at hmod2; omega
    · exact hd1
  have h3dd : d * (3 * d) = 3 * d * d := by grind
  have h3de : 3 * d ≤ e := by
    have hmul : d * (3 * d) ≤ d * e := by omega
    exact Nat.le_of_mul_le_mul_left hmul hd_pos
  have hmod4 : (e - 3 * d) % 4 = 0 := by
    have hm : (d * e) % 4 = ((d % 4) * (e % 4)) % 4 := Nat.mul_mod d e 4
    have hr : (4 * M - 1) % 4 = 3 := by omega
    rw [hprod, hr] at hm
    have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by omega
    rcases hd4 with h1 | h3
    · rw [h1, Nat.one_mul, Nat.mod_mod] at hm; omega
    · rw [h3] at hm
      have he4 : e % 4 = 1 := by omega
      omega
  have hn : 2 * (d / 2) + 1 = d := by omega
  have hk_mul : 4 * ((e - 3 * d) / 4) = e - 3 * d := by omega
  have hrec : 3 * (d / 2) * (d / 2) + 3 * (d / 2) + 1 + ((e - 3 * d) / 4) * d = M := by
    have h4 := watson_exp_to_divisor (d / 2) ((e - 3 * d) / 4)
    rw [hn, hk_mul] at h4
    have hsum : 3 * d + (e - 3 * d) = e := by omega
    rw [hsum, hprod] at h4
    omega
  have heq : 3 * d * d = 4 * M - 1 ↔ (e - 3 * d) / 4 = 0 := by
    constructor
    · intro h
      have hmul : d * (3 * d) = d * e := by omega
      have : 3 * d = e := Nat.eq_of_mul_eq_mul_left hd_pos hmul
      omega
    · intro h
      have he : e = 3 * d := by omega
      rw [he] at hprod
      omega
  exact ⟨hd_odd, h3de, hmod4, hrec, heq⟩

/-! ### 2. Exact cancellation identity at M_k = 3*k^2 + 3*k + 1 -/

/-- M_k = 3*k^2 + 3*k + 1. -/
def Mval (k : Nat) : Nat := 3 * k * k + 3 * k + 1

theorem four_Mval_sub_one (k : Nat) :
    4 * Mval k - 1 = 3 * (2 * k + 1) * (2 * k + 1) := by
  unfold Mval
  have h : 4 * (3 * k * k + 3 * k + 1) = 3 * (2 * k + 1) * (2 * k + 1) + 1 := by grind
  omega

/-- Sum of f over all u in [1, bound] dividing target. -/
def sumDivAux (target : Nat) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumDivAux target f n + (if target % (n + 1) = 0 then f (n + 1) else 0)

/-- The divisor-sum formula for c(M):
    sum_{d | (4M-1), 3*d^2 < 4M-1} 2*chi4(d) + sum_{d | (4M-1), 3*d^2 = 4M-1} chi4(d). -/
def cDiv (M : Nat) : Int :=
  let val := 4 * M - 1
  sumDivAux val (fun d =>
    if 3 * d * d < val then 2 * chi4 d
    else if 3 * d * d = val then chi4 d
    else 0) val

/-- The simplified cancellation formula for odd N with 3 ∤ N:
    chi4(N) + 2 * sum_{u | N^2, N/3 < u < N} chi4(u). -/
def cCancel (N : Nat) : Int :=
  chi4 N + sumDivAux (N * N) (fun u =>
    if u < N ∧ N < 3 * u then 2 * chi4 u else 0) N

theorem sumDivAux_zero_of_all_zero (target : Nat) (f : Nat → Int) (n : Nat)
    (hf : ∀ u, 1 ≤ u → u ≤ n → target % u = 0 → f u = 0) :
    sumDivAux target f n = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumDivAux]
    rw [ih (fun u hu1 hu2 => hf u hu1 (by omega))]
    by_cases hdiv : target % (m + 1) = 0
    · simp [hdiv, hf (m + 1) (by omega) (by omega) hdiv]
    · simp [hdiv]

theorem sumDivAux_add (target : Nat) (f g : Nat → Int) (n : Nat) :
    sumDivAux target (fun u => f u + g u) n =
      sumDivAux target f n + sumDivAux target g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumDivAux, ih]
    by_cases hdiv : target % (m + 1) = 0
    · simp [hdiv]; omega
    · simp [hdiv]

theorem sumDivAux_congr (target : Nat) (f g : Nat → Int) (n : Nat)
    (hfg : ∀ u, 1 ≤ u → u ≤ n → target % u = 0 → f u = g u) :
    sumDivAux target f n = sumDivAux target g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumDivAux]
    rw [ih (fun u hu1 hu2 => hfg u hu1 (by omega))]
    by_cases hdiv : target % (m + 1) = 0
    · simp [hdiv, hfg (m + 1) (by omega) (by omega) hdiv]
    · simp [hdiv]

theorem sumDivAux_truncate (target : Nat) (f : Nat → Int) (a b : Nat) (hab : a ≤ b)
    (hzero : ∀ u, a < u → u ≤ b → f u = 0) :
    sumDivAux target f b = sumDivAux target f a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ m ih =>
    by_cases h : a ≤ m
    · simp only [sumDivAux]
      rw [ih h (fun u hu1 hu2 => hzero u hu1 (by omega))]
      have hz : f (m + 1) = 0 := hzero (m + 1) (by omega) (by omega)
      by_cases hdiv : target % (m + 1) = 0 <;> simp [hdiv, hz]
    · have : a = m + 1 := by omega
      subst this; rfl

/-- Rescaling sumDivAux by a factor of 3: summing over multiples of 3 up to B
    equals summing over u up to B / 3. -/
theorem sumDivAux_mul_three (target : Nat) (f : Nat → Int) (B : Nat) :
    sumDivAux (3 * target) (fun d => if d % 3 = 0 then f (d / 3) else 0) B =
      sumDivAux target f (B / 3) := by
  induction B with
  | zero => rfl
  | succ m ih =>
    simp only [sumDivAux, ih]
    by_cases h3 : (m + 1) % 3 = 0
    · have hq : (m + 1) / 3 = m / 3 + 1 := by omega
      have hm1 : m + 1 = 3 * (m / 3 + 1) := by omega
      rw [hq]
      simp only [sumDivAux]
      have hdiv_iff : (3 * target) % (m + 1) = 0 ↔ target % (m / 3 + 1) = 0 := by
        rw [hm1, Nat.mul_mod_mul_left]
        omega
      by_cases hd : target % (m / 3 + 1) = 0
      · have hd' : (3 * target) % (m + 1) = 0 := hdiv_iff.mpr hd
        simp [hd, hd', h3]
      · have hd' : ¬ ((3 * target) % (m + 1) = 0) := fun h => hd (hdiv_iff.mp h)
        simp [hd, hd']
    · have hq : (m + 1) / 3 = m / 3 := by omega
      rw [hq]
      by_cases hd : (3 * target) % (m + 1) = 0 <;> simp [hd, h3]

/-- Coprime divisibility helper: if 3 ∤ d and d | 3 * T then d | T. -/
theorem dvd_of_dvd_three_mul (d T : Nat) (hd3 : d % 3 ≠ 0) (hdiv : (3 * T) % d = 0) :
    T % d = 0 := by
  have h1 : d ∣ 3 * T := Nat.dvd_of_mod_eq_zero hdiv
  have hcop : Nat.Coprime d 3 := by
    rw [Nat.coprime_comm]
    have hgcd : Nat.gcd 3 d ∣ 3 := Nat.gcd_dvd_left 3 d
    have hgcd_d : Nat.gcd 3 d ∣ d := Nat.gcd_dvd_right 3 d
    have hle : Nat.gcd 3 d ≤ 3 := Nat.le_of_dvd (by decide) hgcd
    have hpos : Nat.gcd 3 d ≥ 1 := Nat.gcd_pos_of_pos_left d (by decide)
    have hcases : Nat.gcd 3 d = 1 ∨ Nat.gcd 3 d = 2 ∨ Nat.gcd 3 d = 3 := by omega
    rcases hcases with h | h | h
    · exact h
    · rw [h] at hgcd; exact absurd hgcd (by decide)
    · rw [h] at hgcd_d; have := Nat.mod_eq_zero_of_dvd hgcd_d; exact absurd this hd3
  exact Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left h1)

/-- Core cancellation theorem for any odd N with 3 ∤ N and 4*M - 1 = 3*N^2. -/
theorem cDiv_eq_cCancel_aux (M N : Nat) (hN_odd : N % 2 = 1) (h3 : N % 3 ≠ 0)
    (h4M : 4 * M - 1 = 3 * (N * N)) :
    cDiv M = cCancel N := by
  have hN_pos : N ≥ 1 := by omega
  unfold cDiv cCancel
  rw [h4M]
  have hle_bound : N ≤ 3 * (N * N) := by
    have : N ≤ N * N := Nat.le_mul_self N
    omega
  rw [sumDivAux_truncate (3 * (N * N)) _ N (3 * (N * N)) hle_bound (by
    intro u hu1 _
    have hsq : N * N < u * u := Nat.mul_lt_mul_of_lt_of_lt hu1 hu1
    have hassoc : 3 * u * u = 3 * (u * u) := Nat.mul_assoc 3 u u
    have h3sq : ¬ (3 * u * u < 3 * (N * N)) := by omega
    have h3eq : ¬ (3 * u * u = 3 * (N * N)) := by omega
    simp [h3sq, h3eq])]
  obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have htop_div : (3 * (N * N)) % N = 0 := by
    have : N ∣ 3 * (N * N) := ⟨3 * N, by grind⟩
    exact Nat.mod_eq_zero_of_dvd this
  have hsplit_top : sumDivAux (3 * (N * N))
      (fun d => if 3 * d * d < 3 * (N * N) then 2 * chi4 d
                else if 3 * d * d = 3 * (N * N) then chi4 d else 0) N =
      sumDivAux (3 * (N * N))
      (fun d => if 3 * d * d < 3 * (N * N) then 2 * chi4 d
                else if 3 * d * d = 3 * (N * N) then chi4 d else 0) m + chi4 N := by
    conv => lhs; rw [hm]
    simp only [sumDivAux]
    rw [← hm]
    have heq : 3 * N * N = 3 * (N * N) := Nat.mul_assoc 3 N N
    simp [htop_div, heq]
  rw [hsplit_top]
  have hcongr_lt : sumDivAux (3 * (N * N))
      (fun d => if 3 * d * d < 3 * (N * N) then 2 * chi4 d
                else if 3 * d * d = 3 * (N * N) then chi4 d else 0) m =
      sumDivAux (3 * (N * N)) (fun d =>
        (if d % 3 = 0 then 2 * chi4 d else 0) +
        (if d % 3 ≠ 0 then 2 * chi4 d else 0)) m := by
    apply sumDivAux_congr
    intro d _ hd_le _
    have hd_lt : d < N := by omega
    have hsq : d * d < N * N := Nat.mul_lt_mul_of_lt_of_lt hd_lt hd_lt
    have hlt3 : 3 * d * d < 3 * (N * N) := by rw [Nat.mul_assoc]; omega
    by_cases hd3 : d % 3 = 0 <;> simp [hlt3, hd3]
  rw [hcongr_lt, sumDivAux_add]
  have hpartA : sumDivAux (3 * (N * N)) (fun d => if d % 3 = 0 then 2 * chi4 d else 0) m =
      sumDivAux (N * N) (fun u => -(2 * chi4 u)) (m / 3) := by
    have hrew : sumDivAux (3 * (N * N)) (fun d => if d % 3 = 0 then 2 * chi4 d else 0) m =
        sumDivAux (3 * (N * N)) (fun d => if d % 3 = 0 then -(2 * chi4 (d / 3)) else 0) m := by
      apply sumDivAux_congr
      intro d _ _ hdiv
      by_cases hd3 : d % 3 = 0
      · have hd_odd : d % 2 = 1 := by
          have h3N2 : (3 * (N * N)) % 2 = 1 := by
            have h1 : (N * N) % 2 = ((N % 2) * (N % 2)) % 2 := Nat.mul_mod N N 2
            have h2 : (3 * (N * N)) % 2 = ((3 % 2) * ((N * N) % 2)) % 2 := Nat.mul_mod 3 (N * N) 2
            simp [hN_odd] at h1
            simp [h1] at h2
            exact h2
          rcases Nat.dvd_of_mod_eq_zero hdiv with ⟨q, hq⟩
          have h2 : (d * q) % 2 = ((d % 2) * (q % 2)) % 2 := Nat.mul_mod d q 2
          rw [← hq, h3N2] at h2
          rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
          · rw [hd0, Nat.zero_mul] at h2; omega
          · exact hd1
        have hu_odd : (d / 3) % 2 = 1 := by omega
        have hd_eq : d = 3 * (d / 3) := by omega
        have hchi : chi4 d = -chi4 (d / 3) := by
          conv => lhs; rw [hd_eq]
          exact chi4_mul_three (d / 3) hu_odd
        simp [hd3, hchi]; omega
      · simp [hd3]
    rw [hrew, sumDivAux_mul_three (N * N) (fun u => -(2 * chi4 u)) m]
  have hN2_not3 : (N * N) % 3 ≠ 0 := by
    have hmod : (N * N) % 3 = ((N % 3) * (N % 3)) % 3 := Nat.mul_mod N N 3
    have hcases : N % 3 = 1 ∨ N % 3 = 2 := by omega
    rcases hcases with h | h <;> simp [hmod, h]
  have hpartB : sumDivAux (3 * (N * N)) (fun d => if d % 3 ≠ 0 then 2 * chi4 d else 0) m =
      sumDivAux (N * N) (fun u => 2 * chi4 u) m := by
    have haux : ∀ n, sumDivAux (3 * (N * N)) (fun d => if d % 3 ≠ 0 then 2 * chi4 d else 0) n =
        sumDivAux (N * N) (fun u => 2 * chi4 u) n := by
      intro n
      induction n with
      | zero => rfl
      | succ t ih =>
        simp only [sumDivAux, ih]
        by_cases ht3 : (t + 1) % 3 = 0
        · have hnotdiv : ¬ ((N * N) % (t + 1) = 0) := by
            intro hdiv
            have hdvd : (t + 1) ∣ N * N := Nat.dvd_of_mod_eq_zero hdiv
            have h3dvd : 3 ∣ t + 1 := Nat.dvd_of_mod_eq_zero ht3
            exact hN2_not3 (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h3dvd hdvd))
          simp [ht3, hnotdiv]
        · have hiff : (3 * (N * N)) % (t + 1) = 0 ↔ (N * N) % (t + 1) = 0 := by
            constructor
            · exact dvd_of_dvd_three_mul (t + 1) (N * N) ht3
            · intro h
              rcases Nat.dvd_of_mod_eq_zero h with ⟨q, hq⟩
              have hdvd : (t + 1) ∣ 3 * (N * N) := ⟨3 * q, by grind⟩
              exact Nat.mod_eq_zero_of_dvd hdvd
          by_cases hd : (N * N) % (t + 1) = 0
          · simp [ht3, hd, hiff.mpr hd]
          · have hd' : ¬ ((3 * (N * N)) % (t + 1) = 0) := fun h => hd (hiff.mp h)
            simp [hd, hd']
    exact haux m
  rw [hpartA, hpartB]
  have hsplit : sumDivAux (N * N) (fun u => 2 * chi4 u) m =
      sumDivAux (N * N) (fun u => if u ≤ m / 3 then 2 * chi4 u else 0) m +
      sumDivAux (N * N) (fun u => if m / 3 < u then 2 * chi4 u else 0) m := by
    rw [← sumDivAux_add]
    apply sumDivAux_congr
    intro u _ _ _
    by_cases h : u ≤ m / 3
    · have h' : ¬ (m / 3 < u) := by omega
      simp [h, h']
    · have h' : m / 3 < u := by omega
      simp [h, h']
  rw [hsplit]
  have htrunc1 : sumDivAux (N * N) (fun u => if u ≤ m / 3 then 2 * chi4 u else 0) m =
      sumDivAux (N * N) (fun u => 2 * chi4 u) (m / 3) := by
    rw [sumDivAux_truncate (N * N) _ (m / 3) m (by omega) (by
      intro u hu1 _
      have hnot : ¬ (u ≤ m / 3) := by omega
      simp [hnot])]
    apply sumDivAux_congr
    intro u _ hu2 _; simp [hu2]
  rw [htrunc1]
  have hcancel : sumDivAux (N * N) (fun u => -(2 * chi4 u)) (m / 3) +
      sumDivAux (N * N) (fun u => 2 * chi4 u) (m / 3) = 0 := by
    rw [← sumDivAux_add]
    apply sumDivAux_zero_of_all_zero
    intro u _ _ _; omega
  have htail : sumDivAux (N * N) (fun u => if u < N ∧ N < 3 * u then 2 * chi4 u else 0) N =
      sumDivAux (N * N) (fun u => if m / 3 < u then 2 * chi4 u else 0) m := by
    have hstep : sumDivAux (N * N) (fun u => if u < N ∧ N < 3 * u then 2 * chi4 u else 0) N =
        sumDivAux (N * N) (fun u => if u < N ∧ N < 3 * u then 2 * chi4 u else 0) m +
        (if (N * N) % (m + 1) = 0 then
          (if m + 1 < N ∧ N < 3 * (m + 1) then 2 * chi4 (m + 1) else 0) else 0) := by
      conv => lhs; arg 3; rw [hm]
      rfl
    rw [hstep]
    have hnot_top : ¬ (m + 1 < N ∧ N < 3 * (m + 1)) := by omega
    simp only [hnot_top, ↓reduceIte, ite_self, Int.add_zero]
    apply sumDivAux_congr
    intro u _ hu_le _
    have hiff : (u < N ∧ N < 3 * u) ↔ m / 3 < u := by omega
    by_cases h : m / 3 < u
    · simp [h, hiff.mpr h]
    · have h' : ¬ (u < N ∧ N < 3 * u) := fun hc => h (hiff.mp hc)
      simp [h, h']
  rw [htail]
  omega

/-- Exact cancellation theorem (Lemma 3): for every k with 3 ∤ (2*k + 1),
    cDiv (Mval k) = cCancel (2 * k + 1). -/
theorem cDiv_eq_cCancel (k : Nat) (h3 : (2 * k + 1) % 3 ≠ 0) :
    cDiv (Mval k) = cCancel (2 * k + 1) := by
  apply cDiv_eq_cCancel_aux (Mval k) (2 * k + 1) (by omega) h3
  rw [four_Mval_sub_one k, Nat.mul_assoc]

/-- For any prime q > 3 with q ≡ 1 (mod 4), cCancel q = 1. -/
theorem cCancel_prime_eq_one (q : Nat) (_hq_gt : q > 3) (hq1 : q % 4 = 1)
    (hq_prime : ∀ u, 1 < u → u < q → q * q % u ≠ 0) :
    cCancel q = 1 := by
  unfold cCancel
  have hchi : chi4 q = 1 := by unfold chi4; simp [hq1]
  rw [hchi]
  have hz : sumDivAux (q * q) (fun u => if u < q ∧ q < 3 * u then 2 * chi4 u else 0) q = 0 := by
    apply sumDivAux_zero_of_all_zero
    intro u hu1 hu2 hdiv
    by_cases h1 : u = 1
    · have hnot : ¬ (u < q ∧ q < 3 * u) := by omega
      simp [hnot]
    · by_cases hq : u = q
      · have hnot : ¬ (u < q ∧ q < 3 * u) := by omega
        simp [hnot]
      · exact absurd hdiv (hq_prime u (by omega) (by omega))
  rw [hz]; omega

/-! ### 3. Pentagonal gap bounds around M_k = 3*k^2 + 3*k + 1 -/

/-- Euler's doubled pentagonal exponent e(j) = j*(3*j - 1) over Int. -/
def pentExp (j : Int) : Int := j * (3 * j - 1)

theorem pentExp_nonneg (j : Int) : 0 ≤ pentExp j := by
  unfold pentExp
  by_cases h : j ≥ 0
  · by_cases h0 : j = 0
    · subst h0; decide
    · exact Int.mul_nonneg (by omega) (by omega)
  · have heq : j * (3 * j - 1) = (-j) * (-(3 * j - 1)) := by grind
    rw [heq]
    exact Int.mul_nonneg (by omega) (by omega)

/-- If -k <= j <= k and 0 <= i <= D < 2*k + 1, then pentExp j + i < Mval k. -/
theorem pentExp_lt_Mval_of_le (k D i : Nat) (j : Int)
    (hj_lo : -(k : Int) ≤ j) (hj_hi : j ≤ (k : Int))
    (hi : i ≤ D) (hD : D < 2 * k + 1) :
    pentExp j + (i : Int) < (Mval k : Int) := by
  unfold pentExp Mval
  have hnn : 0 ≤ ((k : Int) - j) * ((k : Int) + j) :=
    Int.mul_nonneg (by omega) (by omega)
  have hsq : j * j ≤ (k : Int) * (k : Int) := by grind
  have hquad : j * (3 * j - 1) ≤ 3 * (k : Int) * (k : Int) + (k : Int) := by grind
  have hcast : ((3 * k * k + 3 * k + 1 : Nat) : Int) =
      3 * (k : Int) * (k : Int) + 3 * (k : Int) + 1 := by grind
  omega

/-- If j >= k + 1 or j <= -(k + 1) and i >= 0, then pentExp j + i > Mval k. -/
theorem pentExp_gt_Mval_of_gt (k i : Nat) (j : Int)
    (hj : j ≥ (k : Int) + 1 ∨ j ≤ -((k : Int) + 1)) :
    (Mval k : Int) < pentExp j + (i : Int) := by
  unfold pentExp Mval
  have hcast : ((3 * k * k + 3 * k + 1 : Nat) : Int) =
      3 * (k : Int) * (k : Int) + 3 * (k : Int) + 1 := by grind
  rcases hj with hpos | hneg
  · have hnn : 0 ≤ (j - ((k : Int) + 1)) * (3 * j + 3 * (k : Int) + 2) :=
      Int.mul_nonneg (by omega) (by omega)
    have hge : 3 * (k : Int) * (k : Int) + 5 * (k : Int) + 2 ≤ j * (3 * j - 1) := by grind
    omega
  · have hnn : 0 ≤ (-((k : Int) + 1) - j) * (-(3 * j) + 3 * (k : Int) + 4) :=
      Int.mul_nonneg (by omega) (by omega)
    have hge : 3 * (k : Int) * (k : Int) + 7 * (k : Int) + 4 ≤ j * (3 * j - 1) := by grind
    omega

/-! ### 4. Periodicity of pentagonal weights and telescoping shift mod p -/

/-- Shifting j by 2*T preserves pentExp j modulo T. -/
theorem pentExp_shift_mod (j : Int) (T : Nat) :
    (pentExp (j + 2 * (T : Int)) - pentExp j) % (T : Int) = 0 := by
  unfold pentExp
  have h : (j + 2 * (T : Int)) * (3 * (j + 2 * (T : Int)) - 1) - j * (3 * j - 1) =
      (T : Int) * (12 * j + 12 * (T : Int) - 2) := by grind
  rw [h]
  exact Int.mul_emod_right (T : Int) _

/-- Shifting k by 2*p*T preserves Mval k modulo T. -/
theorem Mval_shift_mod (k p T : Nat) :
    Mval (k + 2 * p * T) % T = Mval k % T := by
  unfold Mval
  have h : 3 * (k + 2 * p * T) * (k + 2 * p * T) + 3 * (k + 2 * p * T) + 1 =
      (3 * k * k + 3 * k + 1) + T * (6 * p * (2 * k + 2 * p * T + 1)) := by grind
  rw [h, Nat.add_mul_mod_self_left]

/-- Sum of w(a + i) for i = 0 .. n - 1. -/
def sumRange (w : Int → Int) (a : Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumRange w a n + w (a + (n : Int))

theorem sumRange_add (w : Int → Int) (a : Int) (m n : Nat) :
    sumRange w a (m + n) = sumRange w a m + sumRange w (a + (m : Int)) n := by
  induction n with
  | zero => simp [sumRange]
  | succ t ih =>
    have h1 : m + (t + 1) = (m + t) + 1 := by omega
    rw [h1]
    simp only [sumRange, ih]
    have h2 : a + ((m + t : Nat) : Int) = a + (m : Int) + (t : Int) := by omega
    rw [h2]; omega

theorem sumRange_period_start (w : Int → Int) (P : Nat)
    (hper : ∀ j : Int, w (j + (P : Int)) = w j) (a : Int) :
    sumRange w (a + 1) P = sumRange w a P := by
  cases P with
  | zero => rfl
  | succ m =>
    have h1 : sumRange w a (1 + m) = sumRange w a 1 + sumRange w (a + 1) m :=
      sumRange_add w a 1 m
    have h2 : 1 + m = m + 1 := by omega
    rw [h2] at h1
    have h1' : sumRange w a (m + 1) = w a + sumRange w (a + 1) m := by
      have hw : sumRange w a 1 = w a := by simp [sumRange]
      rw [hw] at h1; exact h1
    have h3 : sumRange w (a + 1) (m + 1) = sumRange w (a + 1) m + w (a + 1 + (m : Int)) := rfl
    have h4 : a + 1 + (m : Int) = a + ((m + 1 : Nat) : Int) := by omega
    rw [h4, hper a] at h3
    omega

theorem sumRange_period_invariant_nat (w : Int → Int) (P : Nat)
    (hper : ∀ j : Int, w (j + (P : Int)) = w j) (n : Nat) :
    sumRange w (n : Int) P = sumRange w 0 P := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [this, sumRange_period_start w P hper (m : Int), ih]

theorem sumRange_period_invariant_neg (w : Int → Int) (P : Nat)
    (hper : ∀ j : Int, w (j + (P : Int)) = w j) (n : Nat) :
    sumRange w (-(n : Int)) P = sumRange w 0 P := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hstep : -((m + 1 : Nat) : Int) + 1 = -(m : Int) := by omega
    have h := sumRange_period_start w P hper (-((m + 1 : Nat) : Int))
    rw [hstep] at h
    rw [← h, ih]

theorem sumRange_period_invariant (w : Int → Int) (P : Nat)
    (hper : ∀ j : Int, w (j + (P : Int)) = w j) (a : Int) :
    sumRange w a P = sumRange w 0 P := by
  by_cases ha : a ≥ 0
  · have h : a = (a.toNat : Int) := by omega
    rw [h]; exact sumRange_period_invariant_nat w P hper a.toNat
  · have h : a = -((-a).toNat : Int) := by omega
    rw [h]; exact sumRange_period_invariant_neg w P hper (-a).toNat

theorem sumRange_mul_period (w : Int → Int) (P : Nat)
    (hper : ∀ j : Int, w (j + (P : Int)) = w j) (a : Int) (m : Nat) :
    sumRange w a (m * P) = (m : Int) * sumRange w 0 P := by
  induction m with
  | zero => simp [sumRange]
  | succ t ih =>
    have h1 : (t + 1) * P = t * P + P := Nat.succ_mul t P
    rw [h1, sumRange_add, ih, sumRange_period_invariant w P hper (a + ((t * P : Nat) : Int))]
    have h2 : ((t + 1 : Nat) : Int) * sumRange w 0 P =
        (t : Int) * sumRange w 0 P + sumRange w 0 P := by
      have hcast : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul]
    omega

/-- Symmetric sum S(k) = sum_{j = -k}^{k} w(j). -/
def symSum (w : Int → Int) (k : Nat) : Int :=
  sumRange w (-(k : Int)) (2 * k + 1)

/-- Telescoping shift theorem (Lemma 4 core):
    for any 2T-periodic function w : Int -> Int and any k, p, T,
    symSum w (k + 2*p*T) - symSum w k = 2*p * sumRange w 0 (2*T),
    hence symSum w (k + 2*p*T) ≡ symSum w k (mod p). -/
theorem symSum_shift_mod (w : Int → Int) (k p T : Nat)
    (hper : ∀ j : Int, w (j + ((2 * T : Nat) : Int)) = w j) :
    (symSum w (k + 2 * p * T) - symSum w k) % (p : Int) = 0 := by
  unfold symSum
  have hlen : 2 * (k + 2 * p * T) + 1 = (2 * p * T) + (2 * k + 1) + (2 * p * T) := by omega
  rw [hlen, sumRange_add, sumRange_add]
  have ha1 : -((k + 2 * p * T : Nat) : Int) + ((2 * p * T : Nat) : Int) = -(k : Int) := by omega
  rw [ha1]
  have hshift_eq : 2 * p * T = p * (2 * T) := by grind
  rw [hshift_eq, sumRange_mul_period w (2 * T) hper, sumRange_mul_period w (2 * T) hper]
  have hdiff : (p : Int) * sumRange w 0 (2 * T) + sumRange w (-(k : Int)) (2 * k + 1) +
      (p : Int) * sumRange w 0 (2 * T) - sumRange w (-(k : Int)) (2 * k + 1) =
      (p : Int) * (2 * sumRange w 0 (2 * T)) := by grind
  rw [hdiff]
  exact Int.mul_emod_right (p : Int) _

/-! ### 5. Minimal-pair uniqueness lemma (Lemma 5 core) -/

/-- Exact integer formulation of 1/3 < q1^x * q2^y < 1 without real numbers or division:
    den < 3 * num ∧ num < den, where num = q1^{max(x,0)} * q2^{max(y,0)}
    and den = q1^{max(-x,0)} * q2^{max(-y,0)}. -/
def InStrip (q1 q2 : Nat) (x y : Int) : Prop :=
  let num := q1 ^ x.toNat * q2 ^ y.toNat
  let den := q1 ^ (-x).toNat * q2 ^ (-y).toNat
  den < 3 * num ∧ num < den

theorem pow_pos_of_pos (q n : Nat) (hq : q ≥ 1) : q ^ n ≥ 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih hq

theorem pow_ge_self (q n : Nat) (hq : q ≥ 1) (hn : n ≥ 1) : q ^ n ≥ q := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Nat.pow_succ]
    have h1 := pow_pos_of_pos q m hq
    have h2 : 1 * q ≤ q ^ m * q := Nat.mul_le_mul_right q h1
    omega

/-- Minimal-pair uniqueness (Lemma 5):
    If q1, q2 > 3 and (x0, y0) ∈ InStrip q1 q2 minimizes |x| + |y|, then
    a = x0.natAbs >= 1, b = y0.natAbs >= 1, and (x0, y0) is the unique
    element of InStrip q1 q2 in [-a, a] x [-b, b]. -/
theorem minimal_pair_unique (q1 q2 : Nat) (hq1 : q1 > 3) (hq2 : q2 > 3)
    (x0 y0 : Int) (h0 : InStrip q1 q2 x0 y0)
    (hmin : ∀ x y : Int, InStrip q1 q2 x y → x0.natAbs + y0.natAbs ≤ x.natAbs + y.natAbs) :
    x0.natAbs ≥ 1 ∧
    y0.natAbs ≥ 1 ∧
    (∀ x y : Int, x.natAbs ≤ x0.natAbs → y.natAbs ≤ y0.natAbs →
      InStrip q1 q2 x y → x = x0 ∧ y = y0) := by
  have hx0_ne : x0 ≠ 0 := by
    intro hx0
    subst hx0
    unfold InStrip at h0
    simp only [Int.toNat_zero, Int.neg_zero, Nat.pow_zero, Nat.one_mul] at h0
    by_cases hy : y0 ≥ 0
    · have hny : (-y0).toNat = 0 := by omega
      rw [hny, Nat.pow_zero] at h0
      have hge := pow_pos_of_pos q2 y0.toNat (by omega)
      omega
    · have hy0 : y0.toNat = 0 := by omega
      have hny : (-y0).toNat ≥ 1 := by omega
      rw [hy0, Nat.pow_zero] at h0
      have hge := pow_ge_self q2 (-y0).toNat (by omega) hny
      omega
  have hy0_ne : y0 ≠ 0 := by
    intro hy0
    subst hy0
    unfold InStrip at h0
    simp only [Int.toNat_zero, Int.neg_zero, Nat.pow_zero, Nat.mul_one] at h0
    by_cases hx : x0 ≥ 0
    · have hnx : (-x0).toNat = 0 := by omega
      rw [hnx, Nat.pow_zero] at h0
      have hge := pow_pos_of_pos q1 x0.toNat (by omega)
      omega
    · have hx0 : x0.toNat = 0 := by omega
      have hnx : (-x0).toNat ≥ 1 := by omega
      rw [hx0, Nat.pow_zero] at h0
      have hge := pow_ge_self q1 (-x0).toNat (by omega) hnx
      omega
  have ha : x0.natAbs ≥ 1 := by omega
  have hb : y0.natAbs ≥ 1 := by omega
  refine ⟨ha, hb, ?_⟩
  intro x y hx_le hy_le hxy
  have hsum_le : x0.natAbs + y0.natAbs ≤ x.natAbs + y.natAbs := hmin x y hxy
  have hx_eq : x.natAbs = x0.natAbs := by omega
  have hy_eq : y.natAbs = y0.natAbs := by omega
  have hnot_pp : ∀ u v : Int, u > 0 → v > 0 → ¬ InStrip q1 q2 u v := by
    intro u v hu hv hst
    unfold InStrip at hst
    have hnu : (-u).toNat = 0 := by omega
    have hnv : (-v).toNat = 0 := by omega
    rw [hnu, hnv, Nat.pow_zero, Nat.pow_zero, Nat.mul_one] at hst
    have h1 := pow_pos_of_pos q1 u.toNat (by omega)
    have h2 := pow_pos_of_pos q2 v.toNat (by omega)
    have h3 : 1 * 1 ≤ q1 ^ u.toNat * q2 ^ v.toNat := Nat.mul_le_mul h1 h2
    omega
  have hnot_nn : ∀ u v : Int, u < 0 → v < 0 → ¬ InStrip q1 q2 u v := by
    intro u v hu hv hst
    unfold InStrip at hst
    have hu0 : u.toNat = 0 := by omega
    have hv0 : v.toNat = 0 := by omega
    rw [hu0, hv0, Nat.pow_zero, Nat.pow_zero, Nat.mul_one] at hst
    have h1 := pow_ge_self q1 (-u).toNat (by omega) (by omega)
    have h2 := pow_ge_self q2 (-v).toNat (by omega) (by omega)
    have h3 : q1 * q2 ≤ q1 ^ (-u).toNat * q2 ^ (-v).toNat := Nat.mul_le_mul h1 h2
    have h4 : 4 * 4 ≤ q1 * q2 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hnot_neg : ¬ InStrip q1 q2 (-x0) (-y0) := by
    intro hneg
    unfold InStrip at h0 hneg
    simp only [Int.neg_neg] at hneg
    omega
  have hx_cases : x = x0 ∨ x = -x0 := by omega
  have hy_cases : y = y0 ∨ y = -y0 := by omega
  rcases hx_cases with hx_eq_val | hx_eq_val <;> rcases hy_cases with hy_eq_val | hy_eq_val
  · exact ⟨hx_eq_val, hy_eq_val⟩
  · rw [hx_eq_val, hy_eq_val] at hxy
    by_cases hxp : x0 > 0
    · by_cases hyp : y0 > 0
      · exact absurd h0 (hnot_pp x0 y0 hxp hyp)
      · exact absurd hxy (hnot_pp x0 (-y0) hxp (by omega))
    · by_cases hyp : y0 > 0
      · exact absurd hxy (hnot_nn x0 (-y0) (by omega) (by omega))
      · exact absurd h0 (hnot_nn x0 y0 (by omega) (by omega))
  · rw [hx_eq_val, hy_eq_val] at hxy
    by_cases hxp : x0 > 0
    · by_cases hyp : y0 > 0
      · exact absurd h0 (hnot_pp x0 y0 hxp hyp)
      · exact absurd hxy (hnot_nn (-x0) y0 (by omega) (by omega))
    · by_cases hyp : y0 > 0
      · exact absurd hxy (hnot_pp (-x0) y0 (by omega) hyp)
      · exact absurd h0 (hnot_nn x0 y0 (by omega) (by omega))
  · rw [hx_eq_val, hy_eq_val] at hxy
    exact absurd hxy hnot_neg

/-! ### 6. Final modular contradictions (odd p >= 3 and p = 2) -/

/-- For any odd integer m >= 3, 1 ≡ 3 (mod m) is impossible. -/
theorem one_ne_three_mod_odd (m : Nat) (hm : m ≥ 3) (_hodd : m % 2 = 1)
    (hcong : (1 : Int) % (m : Int) = (3 : Int) % (m : Int)) : False := by
  have h1 : (1 : Int) % (m : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1] at hcong
  by_cases hm3 : m = 3
  · subst hm3; omega
  · have h3 : (3 : Int) % (m : Int) = 3 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h3] at hcong; omega

/-- For p = 2: if 0 < T < 6*k + 6, then Mval k < Mval k + T < Mval (k + 1),
    so Mval k + T is not of the form Mval n for any n : Nat. -/
theorem Mval_add_T_not_Mval (k T : Nat) (hT_pos : T > 0) (hT_lt : T < 6 * k + 6) :
    ∀ n : Nat, Mval n ≠ Mval k + T := by
  intro n hn
  unfold Mval at hn
  have hnext : 3 * (k + 1) * (k + 1) + 3 * (k + 1) + 1 =
      (3 * k * k + 3 * k + 1) + (6 * k + 6) := by grind
  by_cases hle : n ≤ k
  · have hsq : n * n ≤ k * k := Nat.mul_le_mul hle hle
    have h3 : 3 * n * n ≤ 3 * k * k := by rw [Nat.mul_assoc, Nat.mul_assoc]; omega
    omega
  · have hge : n ≥ k + 1 := by omega
    have hsq : (k + 1) * (k + 1) ≤ n * n := Nat.mul_le_mul hge hge
    have h3 : 3 * (k + 1) * (k + 1) ≤ 3 * n * n := by rw [Nat.mul_assoc, Nat.mul_assoc]; omega
    omega

end AndrewsElBachraouiOmega

#print axioms AndrewsElBachraouiOmega.watson_exp_to_divisor
#print axioms AndrewsElBachraouiOmega.divisor_to_watson_exp
#print axioms AndrewsElBachraouiOmega.cDiv_eq_cCancel
#print axioms AndrewsElBachraouiOmega.cCancel_prime_eq_one
#print axioms AndrewsElBachraouiOmega.pentExp_lt_Mval_of_le
#print axioms AndrewsElBachraouiOmega.pentExp_gt_Mval_of_gt
#print axioms AndrewsElBachraouiOmega.symSum_shift_mod
#print axioms AndrewsElBachraouiOmega.Mval_shift_mod
#print axioms AndrewsElBachraouiOmega.minimal_pair_unique
#print axioms AndrewsElBachraouiOmega.one_ne_three_mod_odd
#print axioms AndrewsElBachraouiOmega.Mval_add_T_not_Mval
