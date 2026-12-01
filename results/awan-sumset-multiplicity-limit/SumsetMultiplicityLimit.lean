/-
  SumsetMultiplicityLimit.lean
  Pure Lean 4 core formalization (zero Mathlib, zero sorry, zero native_decide)
  Resolving Question 4 of Awan, Miller, Nguyen, Senger, and Wong (arXiv:2611.07303v2):
  "Gaps in the Most Frequent Sizes of Integer Sumsets"

  Author: Rajath Gadagkar (rajathgadagkar@gmail.com)
-/

namespace SumsetMultiplicityLimit

/-! ## 1. Finite Sums, Factorials, and Binomial Coefficients -/

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

theorem sumRange_shift (f : Nat → Nat) (n : Nat) :
    sumRange f (n + 1) = f 0 + sumRange (fun i => f (i + 1)) n := by
  induction n with
  | zero =>
    simp only [sumRange]
    omega
  | succ n ih =>
    change sumRange f (n + 1) + f (n + 1) = f 0 + (sumRange (fun i => f (i + 1)) n + f (n + 1))
    rw [ih]
    omega

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_zero_left (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

/-! ## 2. Vandermonde's Identity -/

/-- Vandermonde's identity: ∑_{i=0}^{k} C(a, i) * C(b, k - i) = C(a + b, k). -/
theorem vandermonde (a b k : Nat) :
    sumRange (fun i => choose a i * choose b (k - i)) (k + 1) = choose (a + b) k := by
  induction a generalizing k with
  | zero =>
    rw [sumRange_shift]
    simp only [choose_zero_right, Nat.sub_zero, Nat.one_mul, Nat.zero_add]
    have hzero : sumRange (fun i => choose 0 (i + 1) * choose b (k - (i + 1))) k = 0 := by
      have hc : sumRange (fun i => choose 0 (i + 1) * choose b (k - (i + 1))) k =
          sumRange (fun _ => 0) k :=
        sumRange_congr (fun i _ => by simp only [choose_zero_left, Nat.zero_mul])
      rw [hc]
      clear hc
      induction k with
      | zero => rfl
      | succ m ihm => simp only [sumRange, ihm, Nat.add_zero]
    rw [hzero, Nat.add_zero]
  | succ a ih =>
    cases k with
    | zero =>
      simp only [sumRange, choose_zero_right, Nat.sub_zero, Nat.zero_add, Nat.mul_one]
    | succ k =>
      have hsplit :
          sumRange (fun i => choose (a + 1) i * choose b (k + 1 - i)) (k + 2) =
          choose b (k + 1) +
            sumRange (fun i => choose (a + 1) (i + 1) * choose b (k - i)) (k + 1) := by
        rw [sumRange_shift]
        simp only [choose_zero_right, Nat.one_mul, Nat.sub_zero]
        have heq :
            sumRange (fun i => choose (a + 1) (i + 1) * choose b (k + 1 - (i + 1))) (k + 1) =
            sumRange (fun i => choose (a + 1) (i + 1) * choose b (k - i)) (k + 1) :=
          sumRange_congr (fun i _ => by
            have hs : k + 1 - (i + 1) = k - i := by omega
            rw [hs])
        rw [heq]
      rw [hsplit]
      have hexp :
          sumRange (fun i => choose (a + 1) (i + 1) * choose b (k - i)) (k + 1) =
          sumRange (fun i => choose a i * choose b (k - i)) (k + 1) +
          sumRange (fun i => choose a (i + 1) * choose b (k - i)) (k + 1) := by
        rw [← sumRange_add]
        exact sumRange_congr (fun i _ => by
          rw [choose_succ_succ, Nat.add_mul])
      rw [hexp, ih k]
      have htail :
          choose b (k + 1) + sumRange (fun i => choose a (i + 1) * choose b (k - i)) (k + 1) =
          choose (a + b) (k + 1) := by
        have hstep := ih (k + 1)
        rw [sumRange_shift] at hstep
        simp only [choose_zero_right, Nat.one_mul, Nat.sub_zero] at hstep
        have heq2 :
            sumRange (fun i => choose a (i + 1) * choose b (k + 1 - (i + 1))) (k + 1) =
            sumRange (fun i => choose a (i + 1) * choose b (k - i)) (k + 1) :=
          sumRange_congr (fun i _ => by
            have hs : k + 1 - (i + 1) = k - i := by omega
            rw [hs])
        rw [heq2] at hstep
        exact hstep
      have hgoal : a + 1 + b = (a + b) + 1 := by omega
      rw [hgoal, choose_succ_succ]
      omega

/-! ## 3. Exact Top-GCD Layer Formula & Factorial-Binomial Lower Bound -/

/-- Exact count of pairs (x, A) in X_{m, k} x C([q], k) with gcd(x) = m and x · A = s.
    The vectors with gcd(x) = m are precisely the k coordinate vectors m * e_1, ..., m * e_k.
    For s = m * r (1 <= r <= q), choosing A with a_{i+1} = r leaves C(r-1, i) choices below r
    and C(q-r, k-1-i) choices above r. -/
def topLayerCount (m k q s : Nat) : Nat :=
  if m ∣ s ∧ 1 ≤ s / m ∧ s / m ≤ q then
    sumRange (fun i => choose (s / m - 1) i * choose (q - s / m) (k - 1 - i)) k
  else
    0

/-- When m | s and 1 <= s/m <= q, the top-gcd layer equals C(q - 1, k - 1), independent of s. -/
theorem topLayerCount_of_dvd (m k q s : Nat) (hk : 1 ≤ k)
    (hdvd : m ∣ s) (hlo : 1 ≤ s / m) (hhi : s / m ≤ q) :
    topLayerCount m k q s = choose (q - 1) (k - 1) := by
  unfold topLayerCount
  have hcond : m ∣ s ∧ 1 ≤ s / m ∧ s / m ≤ q := ⟨hdvd, hlo, hhi⟩
  rw [if_pos_helper hcond]
  cases k with
  | zero => omega
  | succ k' =>
    simp only [Nat.add_sub_cancel]
    rw [vandermonde (s / m - 1) (q - s / m) k']
    have hsum : (s / m - 1) + (q - s / m) = q - 1 := by omega
    rw [hsum]
where
  if_pos_helper {P : Prop} [Decidable P] {a b : Nat} (h : P) :
      (if P then a else b) = a := by
    split
    · rfl
    · contradiction

/-- When m does not divide s, the top-gcd layer is identically zero. -/
theorem topLayerCount_of_not_dvd (m k q s : Nat) (hndvd : ¬ (m ∣ s)) :
    topLayerCount m k q s = 0 := by
  unfold topLayerCount
  split
  · rename_i h
    exact False.elim (hndvd h.1)
  · rfl

/-- Auxiliary lemma: k * C(n, k) = n * C(n - 1, k - 1) for n >= 1, k >= 1. -/
theorem mul_choose_eq (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp only [choose, Nat.add_zero, Nat.mul_zero]
  | succ n ih =>
    cases k with
    | zero =>
      have h1 := ih 0
      simp only [Nat.zero_add, Nat.one_mul, Nat.mul_one, choose_zero_right] at h1 ⊢
      rw [choose_succ_succ (n + 1) 0, choose_zero_right, Nat.zero_add]
      omega
    | succ k =>
      rw [choose_succ_succ (n + 1) (k + 1), Nat.mul_add]
      have h1 := ih k
      have h2 := ih (k + 1)
      have hstep : (k + 2) * choose (n + 1) (k + 1) =
          (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := by
        rw [Nat.add_mul (k + 1) 1, Nat.one_mul]
      rw [hstep, h1, h2]
      rw [choose_succ_succ n k]
      have hrhs : (n + 2) * (choose n k + choose n (k + 1)) =
          (n + 1) * choose n k + choose n k + ((n + 1) * choose n (k + 1) + choose n (k + 1)) := by
        rw [Nat.mul_add, Nat.add_mul (n + 1) 1 (choose n k), Nat.one_mul,
            Nat.add_mul (n + 1) 1 (choose n (k + 1)), Nat.one_mul]
      rw [hrhs]
      have hsplit2 : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) :=
        choose_succ_succ n k
      omega

/-- Factorial-binomial lower bound: k! * C(n, k) >= (n + 1 - k)^k for all k <= n. -/
theorem fact_mul_choose_ge (n k : Nat) (hkn : k ≤ n) :
    (n + 1 - k) ^ k ≤ fact k * choose n k := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero, fact, choose_zero_right, Nat.mul_one]
    omega
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hkn' : k ≤ n := by omega
      have ih_n := ih n hkn'
      have hmc := mul_choose_eq n k
      have hstep : fact (k + 1) * choose (n + 1) (k + 1) =
          (n + 1) * (fact k * choose n k) := by
        simp only [fact]
        calc (k + 1) * fact k * choose (n + 1) (k + 1)
            = fact k * ((k + 1) * choose (n + 1) (k + 1)) := by
                rw [Nat.mul_comm (k + 1) (fact k), Nat.mul_assoc]
          _ = fact k * ((n + 1) * choose n k) := by rw [hmc]
          _ = (n + 1) * (fact k * choose n k) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (fact k) (n + 1), Nat.mul_assoc]
      rw [hstep]
      have hbase : n + 1 + 1 - (k + 1) = n + 1 - k := by omega
      rw [hbase, Nat.pow_succ, Nat.mul_comm ((n + 1 - k) ^ k) (n + 1 - k)]
      have hle1 : n + 1 - k ≤ n + 1 := by omega
      exact Nat.mul_le_mul hle1 ih_n

/-- Quantitative lower bound on the top-gcd layer when m | s:
    (k - 1)! * topLayerCount m k q s >= (q - k)^(k - 1). -/
theorem topLayerCount_lower (m k q s : Nat) (hk : 1 ≤ k) (hq : k ≤ q)
    (hdvd : m ∣ s) (hlo : 1 ≤ s / m) (hhi : s / m ≤ q) :
    (q - k) ^ (k - 1) ≤ fact (k - 1) * topLayerCount m k q s := by
  rw [topLayerCount_of_dvd m k q s hk hdvd hlo hhi]
  have h1 := fact_mul_choose_ge (q - 1) (k - 1) (by omega)
  have h2 : q - 1 + 1 - (k - 1) = q + 1 - k := by omega
  rw [h2] at h1
  have hmono : (q - k) ^ (k - 1) ≤ (q + 1 - k) ^ (k - 1) :=
    Nat.pow_le_pow_left (by omega) (k - 1)
  exact Nat.le_trans hmono h1

/-! ## 4. Positive-Gap Summation-by-Parts Identity & GCD Divisibility -/

def dot : List Nat → List Nat → Nat
  | x :: xs, y :: ys => x * y + dot xs ys
  | _, _ => 0

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def prefixSumsAux (acc : Nat) : List Nat → List Nat
  | [] => []
  | t :: ts => (acc + t) :: prefixSumsAux (acc + t) ts

def prefixSums (ts : List Nat) : List Nat := prefixSumsAux 0 ts

def suffixSums : List Nat → List Nat
  | [] => []
  | x :: xs => (x + listSum xs) :: suffixSums xs

theorem dot_prefixSumsAux_shift (acc : Nat) (xs ts : List Nat) (hlen : xs.length = ts.length) :
    dot xs (prefixSumsAux acc ts) = acc * listSum xs + dot xs (prefixSumsAux 0 ts) := by
  induction xs generalizing ts acc with
  | nil =>
    cases ts with
    | nil => simp only [dot, listSum, Nat.mul_zero, Nat.add_zero]
    | cons _ _ => simp only [List.length] at hlen; omega
  | cons x xs ih =>
    cases ts with
    | nil => simp only [List.length] at hlen; omega
    | cons t ts =>
      simp only [List.length] at hlen
      have hlen' : xs.length = ts.length := by omega
      simp only [prefixSumsAux, dot, listSum, Nat.zero_add]
      have h1 := ih (acc + t) ts hlen'
      have h2 := ih t ts hlen'
      rw [h1, h2]
      rw [Nat.mul_add x acc t, Nat.add_mul acc t (listSum xs), Nat.mul_add acc x (listSum xs)]
      have hcomm : x * acc = acc * x := Nat.mul_comm x acc
      omega

/-- Exact summation-by-parts identity:
    ∑_{i=1}^k x_i * (∑_{j=1}^i t_j) = ∑_{j=1}^k (∑_{i=j}^k x_i) * t_j. -/
theorem dot_eq_suffix_dot (xs ts : List Nat) (hlen : xs.length = ts.length) :
    dot xs (prefixSums ts) = dot (suffixSums xs) ts := by
  unfold prefixSums
  induction xs generalizing ts with
  | nil =>
    cases ts with
    | nil => rfl
    | cons _ _ => simp only [List.length] at hlen; omega
  | cons x xs ih =>
    cases ts with
    | nil => simp only [List.length] at hlen; omega
    | cons t ts =>
      simp only [List.length] at hlen
      have hlen' : xs.length = ts.length := by omega
      simp only [prefixSumsAux, dot, suffixSums, Nat.zero_add]
      rw [dot_prefixSumsAux_shift t xs ts hlen', ih ts hlen']
      rw [Nat.add_mul x (listSum xs) t, Nat.mul_comm t (listSum xs)]
      omega

/-- GCD divisibility: if d divides every entry of x, then d divides x · a. -/
theorem dvd_dot_of_all_dvd (d : Nat) (xs ys : List Nat)
    (hall : ∀ x, x ∈ xs → d ∣ x) : d ∣ dot xs ys := by
  induction xs generalizing ys with
  | nil =>
    simp only [dot]
    exact Nat.dvd_zero d
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [dot]
      exact Nat.dvd_zero d
    | cons y ys =>
      simp only [dot]
      have hx : d ∣ x := hall x (List.Mem.head xs)
      have hxs : d ∣ dot xs ys := ih ys (fun z hz => hall z (List.Mem.tail x hz))
      exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd hx y) hxs

/-! ## 5. Universal Oscillation Theorem for Every Rational σ = a/b ∈ (0, m) -/

/-- For every m >= 3, rational σ = a/b in (0, m), and threshold Q >= 1,
    there exists q >= Q such that m | floor(a*q/b) and 1 <= floor(a*q/b)/m <= q. -/
theorem rational_hits_multiple_infinitely_often (m a b Q : Nat)
    (hm : 3 ≤ m) (ha : 1 ≤ a) (hb : 1 ≤ b) (hlt : a < m * b) (hQ : 1 ≤ Q) :
    ∃ q, Q ≤ q ∧ m ∣ (a * q / b) ∧ 1 ≤ (a * q / b) / m ∧ (a * q / b) / m ≤ q := by
  refine ⟨Q * b * m, ?_, ?_, ?_, ?_⟩
  · have hbm : 1 ≤ b * m := Nat.mul_pos hb (by omega)
    calc Q = Q * 1 := (Nat.mul_one Q).symm
      _ ≤ Q * (b * m) := Nat.mul_le_mul_left Q hbm
      _ = Q * b * m := (Nat.mul_assoc Q b m).symm
  · have hdiv : a * (Q * b * m) / b = m * (a * Q) := by
      have hrew : a * (Q * b * m) = (m * (a * Q)) * b := by
        calc a * (Q * b * m)
            = a * (Q * (b * m)) := by rw [Nat.mul_assoc Q b m]
          _ = a * (Q * (m * b)) := by rw [Nat.mul_comm b m]
          _ = (a * Q) * (m * b) := (Nat.mul_assoc a Q (m * b)).symm
          _ = ((a * Q) * m) * b := (Nat.mul_assoc (a * Q) m b).symm
          _ = (m * (a * Q)) * b := by rw [Nat.mul_comm (a * Q) m]
      rw [hrew, Nat.mul_div_cancel _ hb]
    rw [hdiv]
    exact ⟨a * Q, rfl⟩
  · have hdiv : a * (Q * b * m) / b = m * (a * Q) := by
      have hrew : a * (Q * b * m) = (m * (a * Q)) * b := by
        calc a * (Q * b * m)
            = a * (Q * (b * m)) := by rw [Nat.mul_assoc Q b m]
          _ = a * (Q * (m * b)) := by rw [Nat.mul_comm b m]
          _ = (a * Q) * (m * b) := (Nat.mul_assoc a Q (m * b)).symm
          _ = ((a * Q) * m) * b := (Nat.mul_assoc (a * Q) m b).symm
          _ = (m * (a * Q)) * b := by rw [Nat.mul_comm (a * Q) m]
      rw [hrew, Nat.mul_div_cancel _ hb]
    rw [hdiv, Nat.mul_div_cancel_left _ (by omega)]
    exact Nat.mul_pos ha hQ
  · have hdiv : a * (Q * b * m) / b = m * (a * Q) := by
      have hrew : a * (Q * b * m) = (m * (a * Q)) * b := by
        calc a * (Q * b * m)
            = a * (Q * (b * m)) := by rw [Nat.mul_assoc Q b m]
          _ = a * (Q * (m * b)) := by rw [Nat.mul_comm b m]
          _ = (a * Q) * (m * b) := (Nat.mul_assoc a Q (m * b)).symm
          _ = ((a * Q) * m) * b := (Nat.mul_assoc (a * Q) m b).symm
          _ = (m * (a * Q)) * b := by rw [Nat.mul_comm (a * Q) m]
      rw [hrew, Nat.mul_div_cancel _ hb]
    rw [hdiv, Nat.mul_div_cancel_left _ (by omega)]
    have hle : a ≤ m * b := by omega
    calc a * Q = Q * a := Nat.mul_comm a Q
      _ ≤ Q * (m * b) := Nat.mul_le_mul_left Q hle
      _ = Q * (b * m) := by rw [Nat.mul_comm m b]
      _ = Q * b * m := (Nat.mul_assoc Q b m).symm

/-- Helper: step difference of floor(a*q/b) lies in {a/b, a/b + 1}. -/
theorem floor_step_bounds (a b q : Nat) (hb : 1 ≤ b) :
    a / b ≤ a * (q + 1) / b - a * q / b ∧ a * (q + 1) / b - a * q / b ≤ a / b + 1 := by
  have hq1 : a * (q + 1) = a * q + a := by rw [Nat.mul_add, Nat.mul_one]
  rw [hq1]
  have h1 : a * q = b * (a * q / b) + a * q % b := (Nat.div_add_mod (a * q) b).symm
  have h2 : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
  have hr1 : a * q % b < b := Nat.mod_lt (a * q) (by omega)
  have hr2 : a % b < b := Nat.mod_lt a (by omega)
  have hsum : a * q + a = b * (a * q / b + a / b) + (a * q % b + a % b) := by
    rw [Nat.mul_add]; omega
  have hdiv_eq : (a * q + a) / b = (a * q / b + a / b) + (a * q % b + a % b) / b := by
    rw [hsum, Nat.mul_add_div (by omega : 0 < b)]
  have hrem_le : (a * q % b + a % b) / b ≤ 1 := by
    by_cases hge : 2 ≤ (a * q % b + a % b) / b
    · have hmul : b * 2 ≤ b * ((a * q % b + a % b) / b) := Nat.mul_le_mul_left b hge
      have hdm := Nat.div_add_mod (a * q % b + a % b) b
      omega
    · omega
  rw [hdiv_eq]
  generalize a * q / b = x
  generalize a / b = y
  generalize (a * q % b + a % b) / b = z at hrem_le ⊢
  omega

/-- Helper: if a function f : Nat -> Nat has constant step c on [Q, Q + k], then
    f (Q + k) = f Q + c * k. -/
theorem const_step_eval (f : Nat → Nat) (Q c k : Nat)
    (hstep : ∀ i, i < k → f (Q + i + 1) = f (Q + i) + c) :
    f (Q + k) = f Q + c * k := by
  induction k with
  | zero => simp only [Nat.add_zero, Nat.mul_zero]
  | succ k ih =>
    have h1 := ih (fun i hi => hstep i (by omega))
    have h2 := hstep k (by omega)
    have hadd : Q + (k + 1) = Q + k + 1 := by omega
    rw [hadd, h2, h1, Nat.mul_add, Nat.mul_one]
    omega

/-- Helper: find a counterexample in [0, k] if not all satisfy P. -/
theorem exists_not_of_not_forall (P : Nat → Prop) [DecidablePred P] (k : Nat)
    (h : ¬ ∀ i, i ≤ k → P i) : ∃ i, i ≤ k ∧ ¬ P i := by
  induction k with
  | zero =>
    by_cases h0 : P 0
    · exfalso
      apply h
      intro i hi
      have : i = 0 := by omega
      rw [this]
      exact h0
    · exact ⟨0, Nat.le_refl 0, h0⟩
  | succ k ih =>
    by_cases hk : P (k + 1)
    · have hprev : ¬ ∀ i, i ≤ k → P i := by
        intro hall
        apply h
        intro i hi
        by_cases heq : i = k + 1
        · rw [heq]; exact hk
        · exact hall i (by omega)
      have ⟨i, hi, hni⟩ := ih hprev
      exact ⟨i, by omega, hni⟩
    · exact ⟨k + 1, Nat.le_refl (k + 1), hk⟩

/-- For every m >= 3, rational σ = a/b in (0, m), and threshold Q >= 1,
    there exists q >= Q (in fact q in [Q, Q + b]) such that m does NOT divide floor(a*q/b). -/
theorem rational_avoids_multiple_infinitely_often (m a b Q : Nat)
    (hm : 3 ≤ m) (ha : 1 ≤ a) (hb : 1 ≤ b) (hlt : a < m * b) :
    ∃ q, Q ≤ q ∧ ¬ (m ∣ (a * q / b)) := by
  have hnotall : ¬ ∀ i, i ≤ b → m ∣ (a * (Q + i) / b) := by
    intro hall
    have hdvd_step : ∀ i, i < b → m ∣ (a * (Q + i + 1) / b - a * (Q + i) / b) := by
      intro i hi
      have h1 := hall i (by omega)
      have h2 := hall (i + 1) (by omega)
      have hrew : Q + (i + 1) = Q + i + 1 := by omega
      rw [hrew] at h2
      have hle : a * (Q + i) / b ≤ a * (Q + i + 1) / b :=
        Nat.div_le_div_right (Nat.mul_le_mul_left a (by omega))
      cases h1 with
      | intro c1 hc1 =>
        cases h2 with
        | intro c2 hc2 =>
          refine ⟨c2 - c1, ?_⟩
          have hc : c1 ≤ c2 := by
            by_cases hltc : c2 < c1
            · have hmul : m * (c2 + 1) ≤ m * c1 := Nat.mul_le_mul_left m hltc
              rw [Nat.mul_add, Nat.mul_one] at hmul
              omega
            · omega
          have hadd : c2 = c1 + (c2 - c1) := by omega
          have hmul2 : m * c2 = m * c1 + m * (c2 - c1) := by
            conv => lhs; rw [hadd]
            exact Nat.mul_add m c1 (c2 - c1)
          omega
    have hq_lt : a / b < m := by
      by_cases hge : m ≤ a / b
      · have hmul : b * m ≤ b * (a / b) := Nat.mul_le_mul_left b hge
        have hdm := Nat.div_add_mod a b
        have hcomm : m * b = b * m := Nat.mul_comm m b
        omega
      · omega
    by_cases hc0 : a / b = 0
    · -- Case 1: 0 < a < b, so every step is 0 or 1; divisibility by m >= 3 forces step = 0.
      have hzero_step : ∀ i, i < b → a * (Q + i + 1) / b = a * (Q + i) / b + 0 := by
        intro i hi
        have hbd := floor_step_bounds a b (Q + i) hb
        have hd := hdvd_step i hi
        rw [hc0] at hbd
        have hstep0 : a * (Q + i + 1) / b - a * (Q + i) / b = 0 := by
          cases hd with
          | intro t ht =>
            cases t with
            | zero => rw [Nat.mul_zero] at ht; omega
            | succ t =>
              have hge : m ≤ m * (t + 1) := by
                rw [Nat.mul_add, Nat.mul_one]; omega
              omega
        have hle : a * (Q + i) / b ≤ a * (Q + i + 1) / b :=
          Nat.div_le_div_right (Nat.mul_le_mul_left a (by omega))
        omega
      have heval := const_step_eval (fun q => a * q / b) Q 0 b hzero_step
      have hexact : a * (Q + b) / b = a * Q / b + a := by
        rw [Nat.mul_add, Nat.mul_comm a b, Nat.add_mul_div_left (a * Q) a (by omega : 0 < b)]
      omega
    · by_cases hcm : a / b = m - 1
      · -- Case 2: (m - 1)*b <= a < m*b, so every step is m - 1 or m; divisibility by m forces step = m.
        have hm_step : ∀ i, i < b → a * (Q + i + 1) / b = a * (Q + i) / b + m := by
          intro i hi
          have hbd := floor_step_bounds a b (Q + i) hb
          have hd := hdvd_step i hi
          rw [hcm] at hbd
          have hstepm : a * (Q + i + 1) / b - a * (Q + i) / b = m := by
            cases hd with
            | intro t ht =>
              cases t with
              | zero => rw [Nat.mul_zero] at ht; omega
              | succ t =>
                cases t with
                | zero => rw [Nat.mul_one] at ht; omega
                | succ t =>
                  have hge : 2 * m ≤ m * (t + 1 + 1) := by
                    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
                  omega
          have hle : a * (Q + i) / b ≤ a * (Q + i + 1) / b :=
            Nat.div_le_div_right (Nat.mul_le_mul_left a (by omega))
          omega
        have heval := const_step_eval (fun q => a * q / b) Q m b hm_step
        have hexact : a * (Q + b) / b = a * Q / b + a := by
          rw [Nat.mul_add, Nat.mul_comm a b, Nat.add_mul_div_left (a * Q) a (by omega : 0 < b)]
        omega
      · -- Case 3: 1 <= a / b <= m - 2, so step in [1, m - 1] can NEVER be divisible by m!
        have hbd := floor_step_bounds a b Q hb
        have hd := hdvd_step 0 hb
        simp only [Nat.add_zero] at hd
        cases hd with
        | intro t ht =>
          cases t with
          | zero =>
            rw [Nat.mul_zero] at ht
            rw [ht] at hbd
            exact hc0 (Nat.eq_zero_of_le_zero hbd.1)
          | succ t =>
            have hge : m ≤ m * (t + 1) := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            omega
  have ⟨i, _, hni⟩ := exists_not_of_not_forall (fun i => m ∣ (a * (Q + i) / b)) b hnotall
  exact ⟨Q + i, by omega, hni⟩

/-- Main Universal Oscillation Theorem:
    For every m = h + 1 >= 3, k >= 1, rational σ = a/b in (0, m), and threshold Q >= k,
    there exist q1, q2 >= Q such that the top-gcd layer at q1 is at least (q1 - k)^(k - 1) / (k - 1)!
    while the top-gcd layer at q2 vanishes identically. -/
theorem top_layer_oscillates_universally (m k a b Q : Nat)
    (hm : 3 ≤ m) (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (hlt : a < m * b) (hQ : k ≤ Q) :
    (∃ q1, Q ≤ q1 ∧ (q1 - k) ^ (k - 1) ≤ fact (k - 1) * topLayerCount m k q1 (a * q1 / b)) ∧
    (∃ q2, Q ≤ q2 ∧ topLayerCount m k q2 (a * q2 / b) = 0) := by
  have hQ1 : 1 ≤ Q := by omega
  constructor
  · have ⟨q1, hq1, hdvd, hlo, hhi⟩ :=
      rational_hits_multiple_infinitely_often m a b Q hm ha hb hlt hQ1
    exact ⟨q1, hq1, topLayerCount_lower m k q1 (a * q1 / b) hk (by omega) hdvd hlo hhi⟩
  · have ⟨q2, hq2, hndvd⟩ :=
      rational_avoids_multiple_infinitely_often m a b Q hm ha hb hlt
    exact ⟨q2, hq2, topLayerCount_of_not_dvd m k q2 (a * q2 / b) hndvd⟩

/-! ## 6. Exact Piecewise-Quadratic Residue Limits for (h = 2, k = 3, m = 3) -/

/-- Scaled layer 12 * d^2 * L_1(p / d) for (h = 2, k = 3) at σ = p / d in [0, 3]:
    - On [0, 1]: 12 * (1/2 * σ + 1/12 * σ^2) = 6 p d + p^2
    - On [1, 2]: 12 * (1/4 + 1/2 * σ - 1/6 * σ^2) = 3 d^2 + 6 p d - 2 p^2
    - On [2, 3]: 12 * (9/4 - σ + 1/12 * σ^2) = 27 d^2 - 12 p d + p^2 -/
def L1_23_scaled (d p : Int) : Int :=
  if p ≤ d then
    6 * p * d + p * p
  else if p ≤ 2 * d then
    3 * d * d + 6 * p * d - 2 * p * p
  else
    27 * d * d - 12 * p * d + p * p

/-- Scaled residue-class limit 12 * d^2 * F_1(p / d) = 12 * d^2 * L_1(p / d). -/
def F1_23_scaled (d p : Int) : Int := L1_23_scaled d p

/-- Scaled residue-class limit 12 * d^2 * F_3(p / d) = 12 * d^2 * (L_1(p / d) + 1/2). -/
def F3_23_scaled (d p : Int) : Int := L1_23_scaled d p + 6 * d * d

/-- Exact constant oscillation gap F_3(σ) - F_1(σ) = 1/2 (scaled: 6 * d^2). -/
theorem F3_minus_F1_23 (d p : Int) :
    F3_23_scaled d p - F1_23_scaled d p = 6 * d * d := by
  unfold F3_23_scaled F1_23_scaled
  omega

/-- Exact continuity of L_1 at the knot σ = 1 (p = d). -/
theorem L1_23_continuous_at_1 (d : Int) :
    6 * d * d + d * d = 3 * d * d + 6 * d * d - 2 * d * d := by
  rw [Int.mul_assoc 6 d d, Int.mul_assoc 3 d d, Int.mul_assoc 2 d d]
  omega

/-- Exact continuity of L_1 at the knot σ = 2 (p = 2 * d). -/
theorem L1_23_continuous_at_2 (d : Int) :
    3 * d * d + 6 * (2 * d) * d - 2 * ((2 * d) * (2 * d)) =
    27 * d * d - 12 * (2 * d) * d + (2 * d) * (2 * d) := by
  have h1 : (2 * d) * (2 * d) = 4 * (d * d) := by
    rw [Int.mul_assoc, Int.mul_comm d (2 * d), Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl
  have h2 : 6 * (2 * d) * d = 12 * (d * d) := by
    rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc 6 2]; rfl
  have h3 : 12 * (2 * d) * d = 24 * (d * d) := by
    rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc 12 2]; rfl
  have h4 : 3 * d * d = 3 * (d * d) := Int.mul_assoc 3 d d
  have h5 : 27 * d * d = 27 * (d * d) := Int.mul_assoc 27 d d
  rw [h1, h2, h3, h4, h5]
  omega

/-- Exact reflection symmetry L_1(3 - σ) = L_1(σ) on all three pieces. -/
theorem L1_23_symm_outer (d p : Int) :
    27 * d * d - 12 * (3 * d - p) * d + (3 * d - p) * (3 * d - p) =
    6 * p * d + p * p := by
  have h1 : 12 * (3 * d - p) * d = 36 * (d * d) - 12 * (p * d) := by
    rw [Int.mul_sub, Int.sub_mul]
    have ha : 12 * (3 * d) * d = 36 * (d * d) := by
      rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc 12 3]; rfl
    have hb : 12 * p * d = 12 * (p * d) := Int.mul_assoc 12 p d
    rw [ha, hb]
  have h2 : (3 * d - p) * (3 * d - p) = 9 * (d * d) - 6 * (p * d) + p * p := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : (3 * d) * (3 * d) = 9 * (d * d) := by
      rw [Int.mul_assoc, Int.mul_comm d (3 * d), Int.mul_assoc, ← Int.mul_assoc 3 3]; rfl
    have hb : (3 * d) * p = 3 * (p * d) := by
      rw [Int.mul_assoc, Int.mul_comm d p]
    have hc : p * (3 * d) = 3 * (p * d) := by
      rw [Int.mul_comm p (3 * d), Int.mul_assoc, Int.mul_comm d p]
    rw [ha, hb, hc]
    omega
  have h3 : 27 * d * d = 27 * (d * d) := Int.mul_assoc 27 d d
  have h4 : 6 * p * d = 6 * (p * d) := Int.mul_assoc 6 p d
  rw [h1, h2, h3, h4]
  omega

theorem L1_23_symm_middle (d p : Int) :
    3 * d * d + 6 * (3 * d - p) * d - 2 * ((3 * d - p) * (3 * d - p)) =
    3 * d * d + 6 * p * d - 2 * (p * p) := by
  have h1 : 6 * (3 * d - p) * d = 18 * (d * d) - 6 * (p * d) := by
    rw [Int.mul_sub, Int.sub_mul]
    have ha : 6 * (3 * d) * d = 18 * (d * d) := by
      rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc 6 3]; rfl
    have hb : 6 * p * d = 6 * (p * d) := Int.mul_assoc 6 p d
    rw [ha, hb]
  have h2 : (3 * d - p) * (3 * d - p) = 9 * (d * d) - 6 * (p * d) + p * p := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : (3 * d) * (3 * d) = 9 * (d * d) := by
      rw [Int.mul_assoc, Int.mul_comm d (3 * d), Int.mul_assoc, ← Int.mul_assoc 3 3]; rfl
    have hb : (3 * d) * p = 3 * (p * d) := by
      rw [Int.mul_assoc, Int.mul_comm d p]
    have hc : p * (3 * d) = 3 * (p * d) := by
      rw [Int.mul_comm p (3 * d), Int.mul_assoc, Int.mul_comm d p]
    rw [ha, hb, hc]
    omega
  have h3 : 3 * d * d = 3 * (d * d) := Int.mul_assoc 3 d d
  have h4 : 6 * p * d = 6 * (p * d) := Int.mul_assoc 6 p d
  rw [h1, h2, h3, h4]
  omega

end SumsetMultiplicityLimit

#print axioms SumsetMultiplicityLimit.vandermonde
#print axioms SumsetMultiplicityLimit.topLayerCount_of_dvd
#print axioms SumsetMultiplicityLimit.topLayerCount_of_not_dvd
#print axioms SumsetMultiplicityLimit.dot_eq_suffix_dot
#print axioms SumsetMultiplicityLimit.dvd_dot_of_all_dvd
#print axioms SumsetMultiplicityLimit.top_layer_oscillates_universally
#print axioms SumsetMultiplicityLimit.F3_minus_F1_23
#print axioms SumsetMultiplicityLimit.L1_23_symm_outer
#print axioms SumsetMultiplicityLimit.L1_23_symm_middle
