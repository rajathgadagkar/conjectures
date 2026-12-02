/-
  KimberlingLucasMinimality.lean

  Formal proof of Conjecture 15 of Alex Ashburn (arXiv:2610.05776v1, Oct 2026):
  For every integer v >= 2, the least positive integer N appearing in v rows
  of the Kimberling array floor(k * phi^n) (k >= 1, n >= 1) is the Lucas number
  L_{4v - 5}.

  In fact, we prove the stronger Pairwise Intersection Theorem:
    For all integers 1 <= i < j and N >= 1, if N in R_i cap R_j, then N >= L_{2i + 1}.
  Together with R_m cap R_{m+1} = empty (Corollary 8(1)) and the exact
  characterization of M(L_m) for odd m >= 3 (Proposition 10), this resolves
  Conjecture 15 completely for all v >= 2.

  Pure Lean 4 core (no Mathlib), zero `sorry`, zero `native_decide`,
  standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

  Author: Rajath Gadagkar
-/

namespace KimberlingLucasMinimality

/-! ## Section 1: Fibonacci and Lucas sequences -/

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def lucas : Nat → Nat
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

def F (n : Nat) : Int := (fib n : Int)
def L (n : Nat) : Int := (lucas n : Int)

theorem F_zero : F 0 = 0 := rfl
theorem F_one : F 1 = 1 := rfl
theorem F_succ_succ (n : Nat) : F (n + 2) = F (n + 1) + F n := by
  simp only [F, fib]; omega

theorem L_zero : L 0 = 2 := rfl
theorem L_one : L 1 = 1 := rfl
theorem L_succ_succ (n : Nat) : L (n + 2) = L (n + 1) + L n := by
  simp only [L, lucas]; omega

theorem F_nonneg (n : Nat) : 0 ≤ F n := by
  simp only [F]; omega

theorem F_pos {n : Nat} (hn : 1 ≤ n) : 0 < F n := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => decide
    | succ m =>
      have h1 := F_pos (n := m + 1) (by omega)
      have h2 := F_nonneg m
      rw [F_succ_succ]; omega

theorem L_pos (n : Nat) : 0 < L n := by
  match n with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
    have h1 := L_pos (k + 1)
    have h2 := L_pos k
    rw [L_succ_succ]; omega

theorem lucas_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) : lucas a ≤ lucas b := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases h : a = k + 1
    · subst h; exact Nat.le_refl _
    · have h1 := ih (by omega)
      cases k with
      | zero => omega
      | succ m =>
        have hstep : lucas (m + 1) ≤ lucas (m + 2) := by simp only [lucas]; omega
        exact Nat.le_trans h1 hstep

theorem L_F_parity (n : Nat) : L n % 2 = F n % 2 := by
  match n with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
    have h1 := L_F_parity (k + 1)
    have h2 := L_F_parity k
    rw [L_succ_succ, F_succ_succ]; omega

theorem L_F_step (n : Nat) :
    L (n + 1) = (L n + 5 * F n) / 2 ∧ F (n + 1) = (L n + F n) / 2 := by
  match n with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
    have ⟨hL1, hF1⟩ := L_F_step (k + 1)
    have ⟨hL0, hF0⟩ := L_F_step k
    have hp1 := L_F_parity (k + 1)
    have hp0 := L_F_parity k
    rw [L_succ_succ (k + 1), F_succ_succ (k + 1), L_succ_succ k, F_succ_succ k]
    omega

theorem L_add_5F (n : Nat) : L n + 5 * F n = 2 * L (n + 1) := by
  have ⟨hL, _⟩ := L_F_step n
  have hp := L_F_parity n
  omega

theorem L_add_F (n : Nat) : L n + F n = 2 * F (n + 1) := by
  have ⟨_, hF⟩ := L_F_step n
  have hp := L_F_parity n
  omega

theorem L_sub_5F (n : Nat) : 5 * F (n + 1) - L (n + 1) = 2 * L n := by
  have h1 := L_add_5F n; have h2 := L_add_F n; omega

theorem L_sub_F (n : Nat) : L (n + 1) - F (n + 1) = 2 * F n := by
  have h1 := L_add_5F n; have h2 := L_add_F n; omega

def sign (n : Nat) : Int := if n % 2 = 0 then 1 else -1

theorem sign_succ (n : Nat) : sign (n + 1) = - sign n := by
  simp only [sign]
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1]

/-! ### Reusable integer algebra helpers -/

private theorem int_mul4_sq (x : Int) : (2 * x) * (2 * x) = 4 * (x * x) := by
  rw [Int.mul_assoc 2, ← Int.mul_assoc x 2, Int.mul_comm x 2, Int.mul_assoc 2, ← Int.mul_assoc 2 2]
  rfl

private theorem int_5_mul_sq2 (x : Int) : 5 * ((2 * x) * (2 * x)) = 4 * (5 * x * x) := by
  rw [int_mul4_sq, ← Int.mul_assoc 5 4, Int.mul_comm 5 4, Int.mul_assoc 4 5, Int.mul_assoc 5]

private theorem int_mul4_prod (x y : Int) : (2 * x) * (2 * y) = 4 * (x * y) := by
  rw [Int.mul_assoc 2, ← Int.mul_assoc x 2, Int.mul_comm x 2, Int.mul_assoc 2, ← Int.mul_assoc 2 2]
  rfl

private theorem int_sq_add_5 (a b : Int) :
    (a + 5 * b) * (a + 5 * b) - 5 * ((a + b) * (a + b)) = -4 * (a * a - 5 * b * b) := by
  have h1 : (a + 5 * b) * (a + 5 * b) = a * a + 10 * (a * b) + 25 * (b * b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : a * (5 * b) = 5 * (a * b) := by rw [← Int.mul_assoc, Int.mul_comm a 5, Int.mul_assoc]
    have e2 : 5 * b * a = 5 * (a * b) := by rw [Int.mul_assoc, Int.mul_comm b a]
    have e3 : 5 * b * (5 * b) = 25 * (b * b) := by
      rw [Int.mul_assoc 5, ← Int.mul_assoc b 5, Int.mul_comm b 5, Int.mul_assoc 5, ← Int.mul_assoc 5 5]; rfl
    rw [e1, e2, e3]; omega
  have h2 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
  rw [h1, h2, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_assoc 5 b b]
  omega

theorem lucas_norm (n : Nat) : L n * L n - 5 * F n * F n = 4 * sign n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 := L_add_5F k
    have h2 := L_add_F k
    have h4 : 4 * (L (k + 1) * L (k + 1) - 5 * F (k + 1) * F (k + 1)) =
        (2 * L (k + 1)) * (2 * L (k + 1)) - 5 * ((2 * F (k + 1)) * (2 * F (k + 1))) := by
      rw [int_mul4_sq, int_5_mul_sq2, ← Int.mul_sub]
    rw [← h1, ← h2, int_sq_add_5, ih] at h4
    rw [sign_succ k]
    omega

theorem cross_product (i d : Nat) :
    L i * F (i + d) - F i * L (i + d) = 2 * sign i * F d := by
  induction i with
  | zero =>
    have hs : sign 0 = 1 := rfl
    rw [L_zero, F_zero, Nat.zero_add, hs]
    omega
  | succ k ih =>
    have h1 := L_add_5F k
    have h2 := L_add_F k
    have h3 := L_add_5F (k + d)
    have h4 := L_add_F (k + d)
    have hidx : k + 1 + d = k + d + 1 := by omega
    rw [hidx]
    have h4x : 4 * (L (k + 1) * F (k + d + 1) - F (k + 1) * L (k + d + 1)) =
        (2 * L (k + 1)) * (2 * F (k + d + 1)) - (2 * F (k + 1)) * (2 * L (k + d + 1)) := by
      rw [int_mul4_prod, int_mul4_prod, ← Int.mul_sub]
    rw [← h1, ← h2, ← h3, ← h4] at h4x
    have hexp : (L k + 5 * F k) * (L (k + d) + F (k + d)) -
        (L k + F k) * (L (k + d) + 5 * F (k + d)) =
        -4 * (L k * F (k + d) - F k * L (k + d)) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
      have c1 : 5 * F k * L (k + d) = 5 * (F k * L (k + d)) := Int.mul_assoc _ _ _
      have c2 : 5 * F k * F (k + d) = 5 * (F k * F (k + d)) := Int.mul_assoc _ _ _
      have c3 : L k * (5 * F (k + d)) = 5 * (L k * F (k + d)) := by
        rw [← Int.mul_assoc, Int.mul_comm (L k) 5, Int.mul_assoc]
      have c4 : F k * (5 * F (k + d)) = 5 * (F k * F (k + d)) := by
        rw [← Int.mul_assoc, Int.mul_comm (F k) 5, Int.mul_assoc]
      rw [c1, c2, c3, c4, Int.mul_sub]; omega
    rw [hexp, ih] at h4x
    rw [sign_succ k]
    have hneg : 2 * (-sign k) * F d = -(2 * sign k * F d) := by
      rw [Int.mul_neg, Int.neg_mul]
    rw [hneg]
    omega

/-! ## Section 2: Ordered ring Z[sqrt(5)] (exact integer arithmetic, zero reals) -/

structure Z5 where
  a : Int
  b : Int
  deriving Repr, DecidableEq

namespace Z5

def add (x y : Z5) : Z5 := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : Z5) : Z5 := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : Z5) : Z5 := ⟨-x.a, -x.b⟩
def scale (c : Int) (x : Z5) : Z5 := ⟨c * x.a, c * x.b⟩
def mul (x y : Z5) : Z5 := ⟨x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def ofInt (n : Int) : Z5 := ⟨n, 0⟩

/-- `Pos x` represents `x.a + x.b * sqrt(5) > 0` in pure `Int` arithmetic. -/
def Pos (x : Z5) : Prop :=
  (0 ≤ x.a ∧ 0 ≤ x.b ∧ (0 < x.a ∨ 0 < x.b)) ∨
  (0 < x.a ∧ x.b < 0 ∧ 5 * x.b * x.b < x.a * x.a) ∨
  (x.a < 0 ∧ 0 < x.b ∧ x.a * x.a < 5 * x.b * x.b)

/-! ### Reusable `Z5` ring identities -/

theorem mul_comm (x y : Z5) : mul x y = mul y x := by
  simp only [mul]; congr 1
  · rw [Int.mul_comm x.a y.a, Int.mul_assoc 5, Int.mul_comm x.b y.b, ← Int.mul_assoc 5]
  · rw [Int.mul_comm x.a y.b, Int.mul_comm x.b y.a]; omega

theorem mul_assoc (x y z : Z5) : mul (mul x y) z = mul x (mul y z) := by
  simp only [mul]; congr 1
  · rw [Int.add_mul, Int.mul_add 5, Int.add_mul, Int.mul_add, Int.mul_add]
    have a1 : x.a * y.a * z.a = x.a * (y.a * z.a) := Int.mul_assoc _ _ _
    have a2 : 5 * x.b * y.b * z.a = 5 * x.b * (y.b * z.a) := Int.mul_assoc _ _ _
    have a3 : 5 * (x.a * y.b) * z.b = x.a * (5 * y.b * z.b) := by
      rw [← Int.mul_assoc 5, Int.mul_comm 5 x.a, Int.mul_assoc x.a, Int.mul_assoc x.a, Int.mul_assoc 5]
    have a4 : 5 * (x.b * y.a) * z.b = 5 * x.b * (y.a * z.b) := by
      rw [Int.mul_assoc 5, Int.mul_assoc 5, Int.mul_assoc x.b]
    rw [a1, a2, a3, a4]; omega
  · rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add]
    have a1 : x.a * y.a * z.b = x.a * (y.a * z.b) := Int.mul_assoc _ _ _
    have a2 : 5 * x.b * y.b * z.b = x.b * (5 * y.b * z.b) := by
      rw [Int.mul_assoc 5, Int.mul_comm 5 (x.b * y.b), Int.mul_assoc x.b,
          Int.mul_comm y.b 5, Int.mul_assoc x.b, Int.mul_assoc 5]
    have a3 : x.a * y.b * z.a = x.a * (y.b * z.a) := Int.mul_assoc _ _ _
    have a4 : x.b * y.a * z.a = x.b * (y.a * z.a) := Int.mul_assoc _ _ _
    rw [a1, a2, a3, a4]; omega

theorem mul_scale_left (c : Int) (x y : Z5) : mul (scale c x) y = scale c (mul x y) := by
  simp only [mul, scale]; congr 1
  · rw [Int.mul_add, Int.mul_assoc c x.a y.a]
    have e : 5 * (c * x.b) * y.b = c * (5 * x.b * y.b) := by
      rw [← Int.mul_assoc 5 c, Int.mul_comm 5 c, Int.mul_assoc c 5, Int.mul_assoc c, Int.mul_assoc 5]
    rw [e]
  · rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]

theorem mul_scale_right (c : Int) (x y : Z5) : mul x (scale c y) = scale c (mul x y) := by
  rw [mul_comm, mul_scale_left, mul_comm]

theorem mul_sub_right (x y z : Z5) : mul x (sub y z) = sub (mul x y) (mul x z) := by
  simp only [mul, sub]; congr 1
  · rw [Int.mul_sub, Int.mul_sub]; omega
  · rw [Int.mul_sub, Int.mul_sub]; omega

theorem add_mul_right (x y z : Z5) : mul (add x y) z = add (mul x z) (mul y z) := by
  simp only [mul, add]; congr 1
  · rw [Int.add_mul, Int.mul_add 5, Int.add_mul]; omega
  · rw [Int.add_mul, Int.add_mul]; omega

theorem scale_scale (c d : Int) (x : Z5) : scale c (scale d x) = scale (c * d) x := by
  simp only [scale, Int.mul_assoc]

theorem zero_add (x : Z5) : add ⟨0, 0⟩ x = x := by
  cases x; simp only [add]; congr 1 <;> omega

theorem add_zero (x : Z5) : add x ⟨0, 0⟩ = x := by
  cases x; simp only [add]; congr 1 <;> omega

/-! ### Order properties of `Int` and `Z5.Pos` -/

theorem mul_lt_mul_pos_left {c x y : Int} (hc : 0 < c) (hxy : x < y) : c * x < c * y := by
  have h : 0 < c * (y - x) := Int.mul_pos hc (by omega)
  rw [Int.mul_sub] at h; omega

theorem mul_le_mul_nonneg_left {c x y : Int} (hc : 0 ≤ c) (hxy : x ≤ y) : c * x ≤ c * y := by
  have h : 0 ≤ c * (y - x) := Int.mul_nonneg hc (by omega)
  rw [Int.mul_sub] at h; omega

theorem sq_le_sq_of_nonneg {x y : Int} (hx : 0 ≤ x) (hxy : x ≤ y) : x * x ≤ y * y := by
  have h1 : x * x ≤ x * y := mul_le_mul_nonneg_left hx hxy
  have h2 : x * y ≤ y * y := by rw [Int.mul_comm x y]; exact mul_le_mul_nonneg_left (by omega) hxy
  omega

theorem sq_lt_sq_of_nonneg {x y : Int} (hx : 0 ≤ x) (hxy : x < y) : x * x < y * y := by
  have h1 : x * x ≤ x * y := mul_le_mul_nonneg_left hx (by omega)
  have h2 : x * y < y * y := by rw [Int.mul_comm x y]; exact mul_lt_mul_pos_left (by omega) hxy
  omega

theorem lt_of_sq_lt_sq {x y : Int} (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * x < y * y) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have hle : y * y ≤ x * x := sq_le_sq_of_nonneg hy (by omega)
    omega

theorem pos_ofInt_iff (n : Int) : Pos (ofInt n) ↔ 0 < n := by
  simp only [Pos, ofInt]
  constructor
  · intro h
    rcases h with ⟨_, _, h1 | h2⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
    · exact h1
    · omega
    · omega
    · omega
  · intro hn; left; exact ⟨by omega, by omega, Or.inl hn⟩

theorem not_pos_neg {x : Z5} (hx : Pos x) : ¬ Pos (neg x) := by
  intro hnx
  simp only [Pos, neg] at hx hnx
  rcases hx with ⟨ha, hb, hab⟩ | ⟨ha, hb, hsq⟩ | ⟨ha, hb, hsq⟩
  · rcases hnx with ⟨ha', hb', hab'⟩ | ⟨ha', hb', _⟩ | ⟨ha', hb', _⟩ <;> omega
  · rcases hnx with ⟨ha', hb', _⟩ | ⟨ha', hb', _⟩ | ⟨ha', hb', hsq'⟩
    · omega
    · omega
    · have e1 : (-x.a) * (-x.a) = x.a * x.a := Int.neg_mul_neg _ _
      have e2 : 5 * (-x.b) * (-x.b) = 5 * x.b * x.b := by
        rw [Int.mul_assoc, Int.neg_mul_neg, ← Int.mul_assoc]
      rw [e1, e2] at hsq'; omega
  · rcases hnx with ⟨ha', hb', _⟩ | ⟨ha', hb', hsq'⟩ | ⟨ha', hb', _⟩
    · omega
    · have e1 : (-x.a) * (-x.a) = x.a * x.a := Int.neg_mul_neg _ _
      have e2 : 5 * (-x.b) * (-x.b) = 5 * x.b * x.b := by
        rw [Int.mul_assoc, Int.neg_mul_neg, ← Int.mul_assoc]
      rw [e1, e2] at hsq'; omega
    · omega

theorem pos_scale {c : Int} {x : Z5} (hc : 0 < c) (hx : Pos x) : Pos (scale c x) := by
  simp only [Pos, scale] at hx ⊢
  have hc0 : 0 ≤ c := by omega
  have hcc : 0 < c * c := Int.mul_pos hc hc
  have sq_a : (c * x.a) * (c * x.a) = (c * c) * (x.a * x.a) := by
    rw [Int.mul_assoc, ← Int.mul_assoc x.a c, Int.mul_comm x.a c, Int.mul_assoc c, ← Int.mul_assoc c c]
  have sq_b : 5 * (c * x.b) * (c * x.b) = (c * c) * (5 * x.b * x.b) := by
    have t1 : (c * x.b) * (c * x.b) = (c * c) * (x.b * x.b) := by
      rw [Int.mul_assoc, ← Int.mul_assoc x.b c, Int.mul_comm x.b c, Int.mul_assoc c, ← Int.mul_assoc c c]
    rw [Int.mul_assoc 5, t1, ← Int.mul_assoc 5, Int.mul_comm 5 (c * c), Int.mul_assoc (c * c), Int.mul_assoc 5]
  rcases hx with ⟨ha, hb, hab⟩ | ⟨ha, hb, hsq⟩ | ⟨ha, hb, hsq⟩
  · left; refine ⟨Int.mul_nonneg hc0 ha, Int.mul_nonneg hc0 hb, ?_⟩
    rcases hab with ha' | hb'
    · exact Or.inl (Int.mul_pos hc ha')
    · exact Or.inr (Int.mul_pos hc hb')
  · right; left; refine ⟨Int.mul_pos hc ha, ?_, ?_⟩
    · have h1 : 0 < c * (-x.b) := Int.mul_pos hc (by omega); rw [Int.mul_neg] at h1; omega
    · rw [sq_a, sq_b]; exact mul_lt_mul_pos_left hcc hsq
  · right; right; refine ⟨?_, Int.mul_pos hc hb, ?_⟩
    · have h1 : 0 < c * (-x.a) := Int.mul_pos hc (by omega); rw [Int.mul_neg] at h1; omega
    · rw [sq_a, sq_b]; exact mul_lt_mul_pos_left hcc hsq

private theorem mul_5bd_sq (b d : Int) :
    (5 * b * d) * (5 * b * d) = (5 * b * b) * (5 * d * d) := by
  have t1 : (b * d) * (b * d) = (b * b) * (d * d) := by
    rw [Int.mul_assoc b d, ← Int.mul_assoc d b, Int.mul_comm d b, Int.mul_assoc b d, ← Int.mul_assoc b b]
  have lhs : (5 * b * d) * (5 * b * d) = 25 * ((b * d) * (b * d)) := by
    rw [Int.mul_assoc 5 b d, Int.mul_assoc 5, ← Int.mul_assoc (b * d) 5, Int.mul_comm (b * d) 5,
        Int.mul_assoc 5 (b * d), ← Int.mul_assoc 5 5]; rfl
  have rhs : (5 * b * b) * (5 * d * d) = 25 * ((b * b) * (d * d)) := by
    rw [Int.mul_assoc 5 b b, Int.mul_assoc 5 d d, Int.mul_assoc 5, ← Int.mul_assoc (b * b) 5,
        Int.mul_comm (b * b) 5, Int.mul_assoc 5 (b * b), ← Int.mul_assoc 5 5]; rfl
  rw [lhs, rhs, t1]

private theorem exp_5_add_sq (b d : Int) :
    5 * (b + d) * (b + d) = 5 * b * b + 2 * (5 * b * d) + 5 * d * d := by
  have h1 : (b + d) * (b + d) = b * b + 2 * (b * d) + d * d := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm d b]; omega
  rw [Int.mul_assoc 5, h1, Int.mul_add, Int.mul_add, ← Int.mul_assoc 5 b b, ← Int.mul_assoc 5 d d,
      ← Int.mul_assoc 5 2, Int.mul_comm 5 2, Int.mul_assoc 2, ← Int.mul_assoc 5 b d]

private theorem pos_add_aux1 {a b c d : Int} (ha : 0 < a) (hb : b < 0) (hc : 0 < c) (hd : d < 0)
    (h1 : 5 * b * b < a * a) (h2 : 5 * d * d < c * c) :
    5 * (b + d) * (b + d) < (a + c) * (a + c) := by
  have hac : 0 < a * c := Int.mul_pos ha hc
  have hbd : 0 < (-b) * (-d) := Int.mul_pos (by omega) (by omega)
  have h5bd : 5 * b * d = 5 * ((-b) * (-d)) := by rw [Int.neg_mul_neg, Int.mul_assoc]
  have hsq2 : (a * c) * (a * c) = (a * a) * (c * c) := by
    rw [Int.mul_assoc a c, ← Int.mul_assoc c a, Int.mul_comm c a, Int.mul_assoc a c, ← Int.mul_assoc a a]
  have h5dd_p : 0 < 5 * d * d := by
    have : 0 < (-d) * (-d) := Int.mul_pos (by omega) (by omega)
    rw [Int.neg_mul_neg] at this; rw [Int.mul_assoc]; exact Int.mul_pos (by omega) this
  have haa_p : 0 < a * a := Int.mul_pos ha ha
  have hprod : (5 * b * d) * (5 * b * d) < (a * c) * (a * c) := by
    rw [mul_5bd_sq, hsq2]
    have t1 : (5 * b * b) * (5 * d * d) < (a * a) * (5 * d * d) := by
      rw [Int.mul_comm (5 * b * b), Int.mul_comm (a * a)]
      exact mul_lt_mul_pos_left h5dd_p h1
    have t2 : (a * a) * (5 * d * d) < (a * a) * (c * c) := mul_lt_mul_pos_left haa_p h2
    omega
  have hcross : 5 * b * d < a * c := lt_of_sq_lt_sq (by rw [h5bd]; omega) (by omega) hprod
  have hexp1 : (a + c) * (a + c) = a * a + 2 * (a * c) + c * c := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm c a]; omega
  rw [hexp1, exp_5_add_sq]; omega

private theorem pos_add_aux2 {a b c d : Int} (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d)
    (h1 : a * a < 5 * b * b) (h2 : c * c < 5 * d * d) :
    (a + c) * (a + c) < 5 * (b + d) * (b + d) := by
  have hac : 0 < (-a) * (-c) := Int.mul_pos (by omega) (by omega)
  have hbd : 0 < b * d := Int.mul_pos hb hd
  have hsq1 : (a * c) * (a * c) = (a * a) * (c * c) := by
    rw [Int.mul_assoc a c, ← Int.mul_assoc c a, Int.mul_comm c a, Int.mul_assoc a c, ← Int.mul_assoc a a]
  have hcc_p : 0 < c * c := by
    have : 0 < (-c) * (-c) := Int.mul_pos (by omega) (by omega)
    rw [Int.neg_mul_neg] at this; exact this
  have h5bb_p : 0 < 5 * b * b := by rw [Int.mul_assoc]; exact Int.mul_pos (by omega) (Int.mul_pos hb hb)
  have hprod : (a * c) * (a * c) < (5 * b * d) * (5 * b * d) := by
    rw [hsq1, mul_5bd_sq]
    have t1 : (a * a) * (c * c) < (5 * b * b) * (c * c) := by
      rw [Int.mul_comm (a * a), Int.mul_comm (5 * b * b)]
      exact mul_lt_mul_pos_left hcc_p h1
    have t2 : (5 * b * b) * (c * c) < (5 * b * b) * (5 * d * d) := mul_lt_mul_pos_left h5bb_p h2
    omega
  have hac_eq : a * c = (-a) * (-c) := (Int.neg_mul_neg a c).symm
  have hcross : a * c < 5 * b * d :=
    lt_of_sq_lt_sq (by rw [hac_eq]; omega) (by rw [Int.mul_assoc]; omega) hprod
  have hexp1 : (a + c) * (a + c) = a * a + 2 * (a * c) + c * c := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm c a]; omega
  rw [hexp1, exp_5_add_sq]; omega

private theorem pos_add_aux3 {a b c d : Int} (ha : 0 < a) (hb : b < 0) (hc : c < 0) (hd : 0 < d)
    (h1 : 5 * b * b < a * a) (h2 : c * c < 5 * d * d) :
    Pos ⟨a + c, b + d⟩ := by
  simp only [Pos]
  have haa_p : 0 < a * a := Int.mul_pos ha ha
  have hbc_lt_ad : b * c < a * d := by
    have h5bc_sq : 5 * ((b * c) * (b * c)) < 5 * ((a * d) * (a * d)) := by
      have e1 : 5 * ((b * c) * (b * c)) = (5 * b * b) * (c * c) := by
        rw [Int.mul_assoc b c, ← Int.mul_assoc c b, Int.mul_comm c b, Int.mul_assoc b c,
            ← Int.mul_assoc b b, ← Int.mul_assoc 5, Int.mul_assoc 5 b b]
      have e2 : 5 * ((a * d) * (a * d)) = (a * a) * (5 * d * d) := by
        rw [Int.mul_assoc a d, ← Int.mul_assoc d a, Int.mul_comm d a, Int.mul_assoc a d,
            ← Int.mul_assoc a a, Int.mul_comm 5, Int.mul_assoc (a * a), Int.mul_comm (d * d) 5,
            ← Int.mul_assoc 5 d d]
      rw [e1, e2]
      have hcc_p : 0 < c * c := by
        have : 0 < (-c) * (-c) := Int.mul_pos (by omega) (by omega)
        rw [Int.neg_mul_neg] at this; exact this
      have t1 : (5 * b * b) * (c * c) < (a * a) * (c * c) := by
        rw [Int.mul_comm (5 * b * b), Int.mul_comm (a * a)]
        exact mul_lt_mul_pos_left hcc_p h1
      have t2 : (a * a) * (c * c) < (a * a) * (5 * d * d) := mul_lt_mul_pos_left haa_p h2
      omega
    have hbc_nn : 0 ≤ b * c := by rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)
    have had_nn : 0 ≤ a * d := Int.mul_nonneg (by omega) (by omega)
    exact lt_of_sq_lt_sq hbc_nn had_nn (by omega)
  by_cases hac : 0 ≤ a + c
  · by_cases hbd : 0 ≤ b + d
    · by_cases hboth : a + c = 0 ∧ b + d = 0
      · have e1 : a * a = c * c := by
          have ha_eq : a = -c := by omega
          rw [ha_eq, Int.neg_mul_neg]
        have e2 : 5 * b * b = 5 * d * d := by
          have hb_eq : b = -d := by omega
          rw [hb_eq, Int.mul_assoc, Int.neg_mul_neg, ← Int.mul_assoc]
        omega
      · left; exact ⟨hac, hbd, by omega⟩
    · have hBgtD : d < -b := by omega
      have h5DD_lt_5BB : 5 * d * d < 5 * b * b := by
        have hdd_lt_bb : d * d < (-b) * (-b) := sq_lt_sq_of_nonneg (by omega) hBgtD
        rw [Int.neg_mul_neg] at hdd_lt_bb
        rw [Int.mul_assoc, Int.mul_assoc]; exact mul_lt_mul_pos_left (by omega) hdd_lt_bb
      have hC_lt_A : -c < a := by
        have hcc_lt_aa : (-c) * (-c) < a * a := by rw [Int.neg_mul_neg]; omega
        exact lt_of_sq_lt_sq (by omega) (by omega) hcc_lt_aa
      have hkey : a * (-(b + d)) < (-b) * (a + c) := by
        have e1 : a * (-(b + d)) = -(a * b) - a * d := by rw [Int.mul_neg, Int.mul_add]; omega
        have e2 : (-b) * (a + c) = -(a * b) - b * c := by rw [Int.neg_mul, Int.mul_add, Int.mul_comm b a]; omega
        rw [e1, e2]; omega
      have hkey_sq : (a * (-(b + d))) * (a * (-(b + d))) < ((-b) * (a + c)) * ((-b) * (a + c)) :=
        sq_lt_sq_of_nonneg (Int.mul_nonneg (by omega) (by omega)) hkey
      have h5key : (a * a) * (5 * (b + d) * (b + d)) < (5 * b * b) * ((a + c) * (a + c)) := by
        have e1 : (a * a) * (5 * (b + d) * (b + d)) = 5 * ((a * (-(b + d))) * (a * (-(b + d)))) := by
          have t1 : (-(b + d)) * (-(b + d)) = (b + d) * (b + d) := Int.neg_mul_neg _ _
          have t2 : (a * (-(b + d))) * (a * (-(b + d))) = (a * a) * ((b + d) * (b + d)) := by
            rw [Int.mul_assoc a, ← Int.mul_assoc (-(b + d)) a, Int.mul_comm (-(b + d)) a,
                Int.mul_assoc a, ← Int.mul_assoc a a, t1]
          rw [t2, ← Int.mul_assoc 5, Int.mul_comm 5 (a * a), Int.mul_assoc (a * a), Int.mul_assoc 5]
        have e2 : (5 * b * b) * ((a + c) * (a + c)) = 5 * (((-b) * (a + c)) * ((-b) * (a + c))) := by
          have t1 : ((-b) * (a + c)) * ((-b) * (a + c)) = (b * b) * ((a + c) * (a + c)) := by
            rw [Int.mul_assoc (-b), ← Int.mul_assoc (a + c) (-b), Int.mul_comm (a + c) (-b),
                Int.mul_assoc (-b), ← Int.mul_assoc (-b) (-b), Int.neg_mul_neg]
          rw [t1, ← Int.mul_assoc 5, Int.mul_assoc 5 b b]
        rw [e1, e2]; exact mul_lt_mul_pos_left (by omega) hkey_sq
      have hac_sq_p : 0 < (a + c) * (a + c) := Int.mul_pos (by omega) (by omega)
      have hstep : (5 * b * b) * ((a + c) * (a + c)) < (a * a) * ((a + c) * (a + c)) := by
        rw [Int.mul_comm (5 * b * b), Int.mul_comm (a * a)]
        exact mul_lt_mul_pos_left hac_sq_p h1
      have hfinal : 5 * (b + d) * (b + d) < (a + c) * (a + c) := by
        by_cases hlt : 5 * (b + d) * (b + d) < (a + c) * (a + c)
        · exact hlt
        · have hge : (a * a) * ((a + c) * (a + c)) ≤ (a * a) * (5 * (b + d) * (b + d)) :=
            mul_le_mul_nonneg_left (by omega) (by omega)
          omega
      right; left; exact ⟨by omega, by omega, hfinal⟩
  · have hA_lt_C : a < -c := by omega
    have h5BB_lt_5DD : 5 * b * b < 5 * d * d := by
      have haa_lt_cc : a * a < (-c) * (-c) := sq_lt_sq_of_nonneg (by omega) hA_lt_C
      rw [Int.neg_mul_neg] at haa_lt_cc; omega
    have hB_lt_D : -b < d := by
      have hbb_lt_dd : (-b) * (-b) < d * d := by
        rw [Int.neg_mul_neg]
        rw [Int.mul_assoc 5, Int.mul_assoc 5] at h5BB_lt_5DD
        omega
      exact lt_of_sq_lt_sq (by omega) (by omega) hbb_lt_dd
    have hkey : d * (-(a + c)) < (-c) * (b + d) := by
      have e1 : d * (-(a + c)) = -(c * d) - a * d := by
        rw [Int.mul_neg, Int.mul_add, Int.mul_comm d a, Int.mul_comm d c]; omega
      have e2 : (-c) * (b + d) = -(c * d) - b * c := by
        rw [Int.neg_mul, Int.mul_add, Int.mul_comm c b]; omega
      rw [e1, e2]; omega
    have hkey_sq : (d * (-(a + c))) * (d * (-(a + c))) < ((-c) * (b + d)) * ((-c) * (b + d)) :=
      sq_lt_sq_of_nonneg (Int.mul_nonneg (by omega) (by omega)) hkey
    have h5key : (5 * d * d) * ((a + c) * (a + c)) < (c * c) * (5 * (b + d) * (b + d)) := by
      have e1 : (5 * d * d) * ((a + c) * (a + c)) = 5 * ((d * (-(a + c))) * (d * (-(a + c)))) := by
        have t1 : (-(a + c)) * (-(a + c)) = (a + c) * (a + c) := Int.neg_mul_neg _ _
        have t2 : (d * (-(a + c))) * (d * (-(a + c))) = (d * d) * ((a + c) * (a + c)) := by
          rw [Int.mul_assoc d, ← Int.mul_assoc (-(a + c)) d, Int.mul_comm (-(a + c)) d,
              Int.mul_assoc d, ← Int.mul_assoc d d, t1]
        rw [t2, ← Int.mul_assoc 5, Int.mul_assoc 5 d d]
      have e2 : (c * c) * (5 * (b + d) * (b + d)) = 5 * (((-c) * (b + d)) * ((-c) * (b + d))) := by
        have t1 : ((-c) * (b + d)) * ((-c) * (b + d)) = (c * c) * ((b + d) * (b + d)) := by
          rw [Int.mul_assoc (-c), ← Int.mul_assoc (b + d) (-c), Int.mul_comm (b + d) (-c),
              Int.mul_assoc (-c), ← Int.mul_assoc (-c) (-c), Int.neg_mul_neg]
        rw [t1, ← Int.mul_assoc 5, Int.mul_comm 5 (c * c), Int.mul_assoc (c * c), Int.mul_assoc 5]
      rw [e1, e2]; exact mul_lt_mul_pos_left (by omega) hkey_sq
    have hbd_sq_p : 0 < 5 * (b + d) * (b + d) := by
      rw [Int.mul_assoc]; exact Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega))
    have hstep : (c * c) * (5 * (b + d) * (b + d)) < (5 * d * d) * (5 * (b + d) * (b + d)) := by
      rw [Int.mul_comm (c * c), Int.mul_comm (5 * d * d)]
      exact mul_lt_mul_pos_left hbd_sq_p h2
    have hfinal : (a + c) * (a + c) < 5 * (b + d) * (b + d) := by
      by_cases hlt : (a + c) * (a + c) < 5 * (b + d) * (b + d)
      · exact hlt
      · have hge : (5 * d * d) * (5 * (b + d) * (b + d)) ≤ (5 * d * d) * ((a + c) * (a + c)) :=
          mul_le_mul_nonneg_left (by rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))) (by omega)
        omega
    right; right; exact ⟨by omega, by omega, hfinal⟩

theorem pos_add_nonneg {x y : Z5} (hx : Pos x) (hya : 0 ≤ y.a) (hyb : 0 ≤ y.b) :
    Pos (add x y) := by
  simp only [Pos, add] at hx ⊢
  rcases hx with ⟨ha, hb, hab⟩ | ⟨ha, hb, hsq⟩ | ⟨ha, hb, hsq⟩
  · left; exact ⟨by omega, by omega, by omega⟩
  · by_cases hby : 0 ≤ x.b + y.b
    · left; exact ⟨by omega, hby, Or.inl (by omega)⟩
    · right; left; refine ⟨by omega, by omega, ?_⟩
      have h1 : (-(x.b + y.b)) * (-(x.b + y.b)) ≤ (-x.b) * (-x.b) :=
        sq_le_sq_of_nonneg (by omega) (by omega)
      rw [Int.neg_mul_neg, Int.neg_mul_neg] at h1
      have h2 : x.a * x.a ≤ (x.a + y.a) * (x.a + y.a) := sq_le_sq_of_nonneg (by omega) (by omega)
      rw [Int.mul_assoc 5] at hsq
      rw [Int.mul_assoc 5]
      omega
  · by_cases hay : 0 ≤ x.a + y.a
    · left; exact ⟨hay, by omega, Or.inr (by omega)⟩
    · right; right; refine ⟨by omega, by omega, ?_⟩
      have h1 : (-(x.a + y.a)) * (-(x.a + y.a)) ≤ (-x.a) * (-x.a) :=
        sq_le_sq_of_nonneg (by omega) (by omega)
      rw [Int.neg_mul_neg, Int.neg_mul_neg] at h1
      have h2 : x.b * x.b ≤ (x.b + y.b) * (x.b + y.b) := sq_le_sq_of_nonneg (by omega) (by omega)
      rw [Int.mul_assoc 5] at hsq
      rw [Int.mul_assoc 5]
      omega

theorem pos_add {x y : Z5} (hx : Pos x) (hy : Pos y) : Pos (add x y) := by
  rcases hx with ⟨ha, hb, hab⟩ | ⟨ha, hb, h1⟩ | ⟨ha, hb, h1⟩
  · have hcomm : add x y = add y x := by simp only [add]; congr 1 <;> omega
    rw [hcomm]; exact pos_add_nonneg hy ha hb
  · rcases hy with ⟨hc, hd, _⟩ | ⟨hc, hd, h2⟩ | ⟨hc, hd, h2⟩
    · exact pos_add_nonneg (Or.inr (Or.inl ⟨ha, hb, h1⟩)) hc hd
    · simp only [Pos, add]; right; left; exact ⟨by omega, by omega, pos_add_aux1 ha hb hc hd h1 h2⟩
    · exact pos_add_aux3 ha hb hc hd h1 h2
  · rcases hy with ⟨hc, hd, _⟩ | ⟨hc, hd, h2⟩ | ⟨hc, hd, h2⟩
    · exact pos_add_nonneg (Or.inr (Or.inr ⟨ha, hb, h1⟩)) hc hd
    · have hcomm : add x y = add y x := by simp only [add]; congr 1 <;> omega
      rw [hcomm]; exact pos_add_aux3 hc hd ha hb h2 h1
    · simp only [Pos, add]; right; right; exact ⟨by omega, by omega, pos_add_aux2 ha hb hc hd h1 h2⟩

/-- Multiplying by `2*phi = 1 + sqrt(5)` preserves `Pos`. -/
theorem pos_mul_phi2_1 {x : Z5} (hx : Pos x) : Pos (mul ⟨1, 1⟩ x) := by
  simp only [Pos, mul, Int.one_mul, Int.mul_one] at hx ⊢
  have hnorm : (x.a + 5 * x.b) * (x.a + 5 * x.b) - 5 * (x.b + x.a) * (x.b + x.a) =
      -4 * (x.a * x.a - 5 * x.b * x.b) := by
    have hcomm : x.b + x.a = x.a + x.b := by omega
    rw [hcomm, Int.mul_assoc 5 (x.a + x.b)]
    exact int_sq_add_5 x.a x.b
  rcases hx with ⟨ha, hb, hab⟩ | ⟨ha, hb, hsq⟩ | ⟨ha, hb, hsq⟩
  · left; exact ⟨by omega, by omega, by omega⟩
  · have hgt : 2 * (-x.b) < x.a := by
      have h4 : (2 * (-x.b)) * (2 * (-x.b)) < x.a * x.a := by
        rw [int_mul4_sq, Int.neg_mul_neg]
        have hb2 : 0 < x.b * x.b := by
          have : 0 < (-x.b) * (-x.b) := Int.mul_pos (by omega) (by omega)
          rw [Int.neg_mul_neg] at this; exact this
        rw [Int.mul_assoc 5] at hsq; omega
      exact lt_of_sq_lt_sq (by omega) (by omega) h4
    by_cases h1 : 0 ≤ x.a + 5 * x.b
    · left; exact ⟨h1, by omega, Or.inr (by omega)⟩
    · right; right; exact ⟨by omega, by omega, by omega⟩
  · have hlt : -x.a < 3 * x.b := by
      have h9 : (-x.a) * (-x.a) < (3 * x.b) * (3 * x.b) := by
        have e : (3 * x.b) * (3 * x.b) = 9 * (x.b * x.b) := by
          rw [Int.mul_assoc 3, ← Int.mul_assoc x.b 3, Int.mul_comm x.b 3, Int.mul_assoc 3,
              ← Int.mul_assoc 3 3]; rfl
        have hb2 : 0 < x.b * x.b := Int.mul_pos hb hb
        rw [Int.neg_mul_neg, e]; rw [Int.mul_assoc 5] at hsq; omega
      exact lt_of_sq_lt_sq (by omega) (by omega) h9
    by_cases h2 : 0 ≤ x.b + x.a
    · left; exact ⟨by omega, h2, Or.inl (by omega)⟩
    · right; left; exact ⟨by omega, by omega, by omega⟩

/-- Multiplying by `2*phi^{-1} = -1 + sqrt(5)` preserves `Pos`. -/
theorem pos_mul_phiInv2_1 {x : Z5} (hx : Pos x) : Pos (mul ⟨-1, 1⟩ x) := by
  simp only [Pos, mul, Int.one_mul, Int.mul_one, Int.neg_mul] at hx ⊢
  have hnorm : (-x.a + 5 * x.b) * (-x.a + 5 * x.b) - 5 * (-x.b + x.a) * (-x.b + x.a) =
      -4 * (x.a * x.a - 5 * x.b * x.b) := by
    have h1 := int_sq_add_5 (-x.a) x.b
    have e1 : (-x.a) * (-x.a) = x.a * x.a := Int.neg_mul_neg _ _
    have e2 : (-x.a + x.b) * (-x.a + x.b) = (-x.b + x.a) * (-x.b + x.a) := by
      have s : -x.a + x.b = -(-x.b + x.a) := by omega
      rw [s, Int.neg_mul_neg]
    rw [e1, e2] at h1
    rw [Int.mul_assoc 5 (-x.b + x.a)]
    exact h1
  rcases hx with ⟨ha, hb, hab⟩ | ⟨ha, hb, hsq⟩ | ⟨ha, hb, hsq⟩
  · by_cases h1 : 0 ≤ -x.a + 5 * x.b
    · by_cases h2 : 0 ≤ -x.b + x.a
      · left; exact ⟨h1, h2, by omega⟩
      · have hsq' : x.a * x.a < 5 * x.b * x.b := by
          have t1 : x.a * x.a < x.b * x.b := sq_lt_sq_of_nonneg ha (by omega)
          have hb2 : 0 < x.b * x.b := Int.mul_pos (by omega) (by omega)
          rw [Int.mul_assoc 5]; omega
        right; left; exact ⟨by omega, by omega, by omega⟩
    · have hsq' : 5 * x.b * x.b < x.a * x.a := by
        have t1 : (5 * x.b) * (5 * x.b) < x.a * x.a := sq_lt_sq_of_nonneg (by omega) (by omega)
        have e : (5 * x.b) * (5 * x.b) = 25 * (x.b * x.b) := by
          rw [Int.mul_assoc 5, ← Int.mul_assoc x.b 5, Int.mul_comm x.b 5, Int.mul_assoc 5, ← Int.mul_assoc 5 5]; rfl
        have hb2 : 0 ≤ x.b * x.b := Int.mul_nonneg hb hb
        rw [e] at t1; rw [Int.mul_assoc 5]; omega
      right; right; exact ⟨by omega, by omega, by omega⟩
  · right; right; exact ⟨by omega, by omega, by omega⟩
  · right; left; exact ⟨by omega, by omega, by omega⟩

theorem pos_of_scale {c : Int} {x : Z5} (hc : 0 < c) (h : Pos (scale c x)) : Pos x := by
  by_cases hx : Pos x
  · exact hx
  · have htrich : x = ⟨0, 0⟩ ∨ Pos (neg x) := by
      by_cases hz : x.a = 0 ∧ x.b = 0
      · left; cases x; simp only at hz; rcases hz with ⟨rfl, rfl⟩; rfl
      · right; simp only [Pos] at hx; simp only [Pos, neg]
        by_cases ha : 0 ≤ x.a
        · by_cases hb : 0 ≤ x.b
          · exfalso; apply hx; left; exact ⟨ha, hb, by omega⟩
          · by_cases ha0 : x.a = 0
            · left; exact ⟨by omega, by omega, Or.inr (by omega)⟩
            · have hle : x.a * x.a ≤ 5 * x.b * x.b := by
                by_cases hlt : 5 * x.b * x.b < x.a * x.a
                · exfalso; apply hx; right; left; exact ⟨by omega, by omega, hlt⟩
                · omega
              exfalso; simp only [Pos, scale] at h
              have hca : 0 < c * x.a := Int.mul_pos hc (by omega)
              have hcb : c * x.b < 0 := by
                have t : 0 < c * (-x.b) := Int.mul_pos hc (by omega); rw [Int.mul_neg] at t; omega
              rcases h with ⟨_, hcb', _⟩ | ⟨_, _, hsq⟩ | ⟨hca', _, _⟩
              · omega
              · have sq_a : (c * x.a) * (c * x.a) = (c * c) * (x.a * x.a) := by
                  rw [Int.mul_assoc, ← Int.mul_assoc x.a c, Int.mul_comm x.a c, Int.mul_assoc c, ← Int.mul_assoc c c]
                have sq_b : 5 * (c * x.b) * (c * x.b) = (c * c) * (5 * x.b * x.b) := by
                  have t1 : (c * x.b) * (c * x.b) = (c * c) * (x.b * x.b) := by
                    rw [Int.mul_assoc, ← Int.mul_assoc x.b c, Int.mul_comm x.b c, Int.mul_assoc c, ← Int.mul_assoc c c]
                  rw [Int.mul_assoc 5, t1, ← Int.mul_assoc 5, Int.mul_comm 5 (c * c), Int.mul_assoc (c * c), Int.mul_assoc 5]
                rw [sq_a, sq_b] at hsq
                have hle2 : (c * c) * (x.a * x.a) ≤ (c * c) * (5 * x.b * x.b) :=
                  mul_le_mul_nonneg_left (Int.mul_nonneg (by omega) (by omega)) hle
                omega
              · omega
        · by_cases hb : 0 ≤ x.b
          · by_cases hb0 : x.b = 0
            · left; exact ⟨by omega, by omega, Or.inl (by omega)⟩
            · have hle : 5 * x.b * x.b ≤ x.a * x.a := by
                by_cases hlt : x.a * x.a < 5 * x.b * x.b
                · exfalso; apply hx; right; right; exact ⟨by omega, by omega, hlt⟩
                · omega
              exfalso; simp only [Pos, scale] at h
              have hca : c * x.a < 0 := by
                have t : 0 < c * (-x.a) := Int.mul_pos hc (by omega); rw [Int.mul_neg] at t; omega
              have hcb : 0 < c * x.b := Int.mul_pos hc (by omega)
              rcases h with ⟨hca', _, _⟩ | ⟨hca', _, _⟩ | ⟨_, _, hsq⟩
              · omega
              · omega
              · have sq_a : (c * x.a) * (c * x.a) = (c * c) * (x.a * x.a) := by
                  rw [Int.mul_assoc, ← Int.mul_assoc x.a c, Int.mul_comm x.a c, Int.mul_assoc c, ← Int.mul_assoc c c]
                have sq_b : 5 * (c * x.b) * (c * x.b) = (c * c) * (5 * x.b * x.b) := by
                  have t1 : (c * x.b) * (c * x.b) = (c * c) * (x.b * x.b) := by
                    rw [Int.mul_assoc, ← Int.mul_assoc x.b c, Int.mul_comm x.b c, Int.mul_assoc c, ← Int.mul_assoc c c]
                  rw [Int.mul_assoc 5, t1, ← Int.mul_assoc 5, Int.mul_comm 5 (c * c), Int.mul_assoc (c * c), Int.mul_assoc 5]
                rw [sq_a, sq_b] at hsq
                have hle2 : (c * c) * (5 * x.b * x.b) ≤ (c * c) * (x.a * x.a) :=
                  mul_le_mul_nonneg_left (Int.mul_nonneg (by omega) (by omega)) hle
                omega
          · left; exact ⟨by omega, by omega, Or.inl (by omega)⟩
    rcases htrich with rfl | hnx
    · exfalso; simp only [Pos, scale, Int.mul_zero] at h
      rcases h with ⟨_, _, h1 | h2⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩ <;> omega
    · exfalso
      have h1 : Pos (scale c (neg x)) := pos_scale hc hnx
      have h2 : scale c (neg x) = neg (scale c x) := by simp only [scale, neg, Int.mul_neg]
      rw [h2] at h1
      exact not_pos_neg h h1

theorem pos_of_mul_phi2_1 {x : Z5} (h : Pos (mul ⟨1, 1⟩ x)) : Pos x := by
  have h1 : Pos (mul ⟨-1, 1⟩ (mul ⟨1, 1⟩ x)) := pos_mul_phiInv2_1 h
  have h2 : mul ⟨-1, 1⟩ (mul ⟨1, 1⟩ x) = scale 4 x := by
    simp only [mul, scale]; congr 1 <;> omega
  rw [h2] at h1; exact pos_of_scale (by omega) h1

end Z5

/-! ## Section 3: Powers of `phi` and `phi^{-1}` in `Z5` -/

/-- `phi2 n = ⟨L n, F n⟩` represents `2 * phi^n`. -/
def phi2 (n : Nat) : Z5 := ⟨L n, F n⟩

/-- `phiInv2 n = ⟨sign n * L n, -sign n * F n⟩` represents `2 * phi^{-n} = 2 * (-1)^n * psi^n`. -/
def phiInv2 (n : Nat) : Z5 := ⟨sign n * L n, -(sign n * F n)⟩

theorem mul_phi2_1_phi2 (n : Nat) : Z5.mul ⟨1, 1⟩ (phi2 n) = Z5.scale 2 (phi2 (n + 1)) := by
  simp only [Z5.mul, Z5.scale, phi2, Int.one_mul, Int.mul_one]
  have h1 := L_add_5F n; have h2 := L_add_F n
  congr 1 <;> omega

theorem mul_phiInv2_1_phiInv2 (n : Nat) :
    Z5.mul ⟨-1, 1⟩ (phiInv2 n) = Z5.scale 2 (phiInv2 (n + 1)) := by
  simp only [Z5.mul, Z5.scale, phiInv2, Int.one_mul, Int.mul_one, Int.neg_mul]
  have h1 := L_add_5F n; have h2 := L_add_F n
  rw [sign_succ n]
  have e1 : -sign n * L (n + 1) = -(sign n * L (n + 1)) := Int.neg_mul _ _
  have e2 : -sign n * F (n + 1) = -(sign n * F (n + 1)) := Int.neg_mul _ _
  rw [e1, e2]
  have s1 : sign n * (L n + 5 * F n) = sign n * (2 * L (n + 1)) := by rw [h1]
  have s2 : sign n * (L n + F n) = sign n * (2 * F (n + 1)) := by rw [h2]
  rw [Int.mul_add] at s1 s2
  have t1 : 5 * -(sign n * F n) = -(sign n * (5 * F n)) := by
    rw [Int.mul_neg, ← Int.mul_assoc, Int.mul_comm 5 (sign n), Int.mul_assoc]
  have t2 : sign n * (2 * L (n + 1)) = 2 * (sign n * L (n + 1)) := by
    rw [← Int.mul_assoc, Int.mul_comm (sign n) 2, Int.mul_assoc]
  have t3 : sign n * (2 * F (n + 1)) = 2 * (sign n * F (n + 1)) := by
    rw [← Int.mul_assoc, Int.mul_comm (sign n) 2, Int.mul_assoc]
  rw [t1]; rw [t2] at s1; rw [t3] at s2
  congr 1 <;> omega

theorem mul_phi2_phi2 (m n : Nat) : Z5.mul (phi2 m) (phi2 n) = Z5.scale 2 (phi2 (m + n)) := by
  induction m with
  | zero =>
    simp only [phi2, L_zero, F_zero, Z5.mul, Z5.scale, Nat.zero_add]; congr 1 <;> omega
  | succ k ih =>
    have hidx : k + 1 + n = k + n + 1 := by omega
    rw [hidx]
    have hmain : Z5.scale 2 (Z5.mul (phi2 (k + 1)) (phi2 n)) =
        Z5.scale 2 (Z5.scale 2 (phi2 (k + n + 1))) := by
      rw [← Z5.mul_scale_left, ← mul_phi2_1_phi2 k, Z5.mul_assoc, ih, Z5.mul_scale_right,
          mul_phi2_1_phi2 (k + n)]
    cases hleft : Z5.mul (phi2 (k + 1)) (phi2 n) with
    | mk a1 b1 =>
      rw [hleft] at hmain
      simp only [Z5.scale, phi2] at hmain ⊢
      injection hmain with ha hb
      congr 1 <;> omega

theorem mul_phi2_phiInv2 (n : Nat) : Z5.mul (phi2 n) (phiInv2 n) = ⟨4, 0⟩ := by
  simp only [Z5.mul, phi2, phiInv2]
  have hnorm := lucas_norm n
  have hs : sign n * sign n = 1 := by simp only [sign]; split <;> decide
  have e1 : L n * (sign n * L n) = sign n * (L n * L n) := by
    rw [← Int.mul_assoc, Int.mul_comm (L n) (sign n), Int.mul_assoc]
  have e2 : 5 * F n * -(sign n * F n) = -(sign n * (5 * F n * F n)) := by
    rw [Int.mul_neg, ← Int.mul_assoc, Int.mul_comm (5 * F n) (sign n), Int.mul_assoc]
  have e3 : L n * -(sign n * F n) + F n * (sign n * L n) = 0 := by
    have t1 : L n * -(sign n * F n) = -(sign n * (L n * F n)) := by
      rw [Int.mul_neg, ← Int.mul_assoc, Int.mul_comm (L n) (sign n), Int.mul_assoc]
    have t2 : F n * (sign n * L n) = sign n * (L n * F n) := by
      rw [← Int.mul_assoc, Int.mul_comm (F n) (sign n), Int.mul_assoc, Int.mul_comm (F n) (L n)]
    rw [t1, t2]; omega
  rw [e1, e2, e3]
  have e4 : sign n * (L n * L n) + -(sign n * (5 * F n * F n)) = sign n * (4 * sign n) := by
    rw [← hnorm, Int.mul_sub]; omega
  have e5 : sign n * (4 * sign n) = 4 := by
    rw [← Int.mul_assoc, Int.mul_comm (sign n) 4, Int.mul_assoc, hs]; omega
  rw [e4, e5]

theorem pos_mul_phi2_iff (m : Nat) (x : Z5) : Z5.Pos (Z5.mul (phi2 m) x) ↔ Z5.Pos x := by
  induction m with
  | zero =>
    have h : Z5.mul (phi2 0) x = Z5.scale 2 x := by
      simp only [phi2, L_zero, F_zero, Z5.mul, Z5.scale]; congr 1 <;> omega
    rw [h]
    exact ⟨Z5.pos_of_scale (by omega), Z5.pos_scale (by omega)⟩
  | succ k ih =>
    have hstep : Z5.scale 2 (Z5.mul (phi2 (k + 1)) x) = Z5.mul ⟨1, 1⟩ (Z5.mul (phi2 k) x) := by
      rw [← Z5.mul_scale_left, ← mul_phi2_1_phi2 k, Z5.mul_assoc]
    constructor
    · intro h
      have h2 : Z5.Pos (Z5.scale 2 (Z5.mul (phi2 (k + 1)) x)) := Z5.pos_scale (by omega) h
      rw [hstep] at h2
      exact ih.mp (Z5.pos_of_mul_phi2_1 h2)
    · intro h
      have h2 : Z5.Pos (Z5.mul ⟨1, 1⟩ (Z5.mul (phi2 k) x)) := Z5.pos_mul_phi2_1 (ih.mpr h)
      rw [← hstep] at h2
      exact Z5.pos_of_scale (by omega) h2

theorem pos_phi2 (n : Nat) : Z5.Pos (phi2 n) := by
  simp only [Z5.Pos, phi2]
  left
  exact ⟨by have := L_pos n; omega, F_nonneg n, Or.inl (L_pos n)⟩

theorem pos_phiInv2 (n : Nat) : Z5.Pos (phiInv2 n) := by
  have hp : Z5.Pos (Z5.mul (phi2 n) (phiInv2 n)) := by
    rw [mul_phi2_phiInv2 n]; exact (Z5.pos_ofInt_iff 4).mpr (by omega)
  exact (pos_mul_phi2_iff n (phiInv2 n)).mp hp

theorem phi2_lt_succ (n : Nat) : Z5.Pos (Z5.sub (phi2 (n + 1)) (phi2 n)) := by
  cases n with
  | zero => right; right; decide
  | succ k =>
    have h : Z5.sub (phi2 (k + 2)) (phi2 (k + 1)) = phi2 k := by
      simp only [Z5.sub, phi2, L_succ_succ, F_succ_succ]; congr 1 <;> omega
    rw [h]; exact pos_phi2 k

theorem phi2_le {a b : Nat} (h : a ≤ b) :
    a = b ∨ Z5.Pos (Z5.sub (phi2 b) (phi2 a)) := by
  induction b with
  | zero => left; omega
  | succ k ih =>
    by_cases heq : a = k + 1
    · left; exact heq
    · right
      rcases ih (by omega) with heqk | hpos
      · rw [heqk]; exact phi2_lt_succ k
      · have hsplit : Z5.sub (phi2 (k + 1)) (phi2 a) =
            Z5.add (Z5.sub (phi2 (k + 1)) (phi2 k)) (Z5.sub (phi2 k) (phi2 a)) := by
          simp only [Z5.add, Z5.sub]; congr 1 <;> omega
        rw [hsplit]; exact Z5.pos_add (phi2_lt_succ k) hpos

theorem phiInv2_lt_succ (n : Nat) : Z5.Pos (Z5.sub (phiInv2 n) (phiInv2 (n + 1))) := by
  rw [← pos_mul_phi2_iff (n + 1), Z5.mul_sub_right, mul_phi2_phiInv2 (n + 1)]
  have h1 : Z5.mul (phi2 (n + 1)) (phiInv2 n) = ⟨2, 2⟩ := by
    have hmul : Z5.mul (phi2 1) (phi2 n) = Z5.scale 2 (phi2 (n + 1)) := by
      have h := mul_phi2_phi2 1 n
      have hc : 1 + n = n + 1 := by omega
      rw [hc] at h
      exact h
    have h4 : Z5.scale 2 (Z5.mul (phi2 (n + 1)) (phiInv2 n)) = ⟨4, 4⟩ := by
      rw [← Z5.mul_scale_left, ← hmul, Z5.mul_assoc, mul_phi2_phiInv2 n]
      simp only [Z5.mul, phi2, L_one, F_one]; decide
    cases hres : Z5.mul (phi2 (n + 1)) (phiInv2 n) with
    | mk a b =>
      rw [hres] at h4; simp only [Z5.scale] at h4
      injection h4 with ha hb; congr 1 <;> omega
  rw [h1]; right; right; decide

theorem phiInv2_le {a b : Nat} (h : a ≤ b) :
    a = b ∨ Z5.Pos (Z5.sub (phiInv2 a) (phiInv2 b)) := by
  induction b with
  | zero => left; omega
  | succ k ih =>
    by_cases heq : a = k + 1
    · left; exact heq
    · right
      rcases ih (by omega) with heqk | hpos
      · rw [heqk]; exact phiInv2_lt_succ k
      · have hsplit : Z5.sub (phiInv2 a) (phiInv2 (k + 1)) =
            Z5.add (Z5.sub (phiInv2 a) (phiInv2 k)) (Z5.sub (phiInv2 k) (phiInv2 (k + 1))) := by
          simp only [Z5.add, Z5.sub]; congr 1 <;> omega
        rw [hsplit]; exact Z5.pos_add hpos (phiInv2_lt_succ k)

/-! ## Section 4: Row membership in the Kimberling array `floor(k * phi^m)` -/

/-- `inRowWith N m k` means `N < k * phi^m < N + 1` (i.e. `floor(k * phi^m) = N`),
    encoded exactly in `Z5` via `2 * N < k * (2 * phi^m) < 2 * (N + 1)`. -/
def inRowWith (N m k : Nat) : Prop :=
  1 ≤ k ∧
  Z5.Pos (Z5.sub (Z5.scale (k : Int) (phi2 m)) ⟨2 * (N : Int), 0⟩) ∧
  Z5.Pos (Z5.sub ⟨2 * ((N : Int) + 1), 0⟩ (Z5.scale (k : Int) (phi2 m)))

/-- `inRow N m` means `N ∈ R_m = {floor(k * phi^m) : k ≥ 1}`. -/
def inRow (N m : Nat) : Prop := ∃ k : Nat, inRowWith N m k

/-! ## Section 5: Disjointness of consecutive rows (Ashburn Corollary 8(1)) -/

/-- For every `m ≥ 1`, `R_m ∩ R_{m+1} = ∅`.
    One-line proof via `F_{m+1} * phi + F_m = phi^{m+1}`. -/
theorem consecutive_rows_disjoint {N m : Nat} (hm : 1 ≤ m) :
    ¬ (inRow N m ∧ inRow N (m + 1)) := by
  intro ⟨⟨k, _, hkLo, hkHi⟩, ⟨l, _, hlLo, hlHi⟩⟩
  have hFm1 : 0 < F (m + 1) := F_pos (by omega)
  have hFm : 0 < F m := F_pos hm
  have h1Lo := Z5.pos_scale hFm1 (Z5.pos_mul_phi2_1 hkLo)
  have h1Hi := Z5.pos_scale hFm1 (Z5.pos_mul_phi2_1 hkHi)
  have h2Lo := Z5.pos_scale (by omega : 0 < 2 * F m) hlLo
  have h2Hi := Z5.pos_scale (by omega : 0 < 2 * F m) hlHi
  have hSumLo := Z5.pos_add h1Lo h2Lo
  have hSumHi := Z5.pos_add h1Hi h2Hi
  have hLm1 : F (m + 1) + 2 * F m = L (m + 1) := by have := L_sub_F m; omega
  let M : Int := (k : Int) * F (m + 1) + (l : Int) * F m
  -- Clean algebraic collapse: F(m+1)*⟨1,1⟩*(k*phi2 m - c) + 2*F m*(l*phi2(m+1) - c)
  --   = (2*M - c) * phi2(m+1)  for any integer c!
  have hcomb : ∀ c : Int,
      Z5.add
        (Z5.scale (F (m + 1)) (Z5.mul ⟨1, 1⟩ (Z5.sub (Z5.scale (k : Int) (phi2 m)) ⟨c, 0⟩)))
        (Z5.scale (2 * F m) (Z5.sub (Z5.scale (l : Int) (phi2 (m + 1))) ⟨c, 0⟩)) =
      Z5.scale (2 * M - c) (phi2 (m + 1)) := by
    intro c
    have hL5 := L_add_5F m
    have hLF := L_add_F m
    simp only [Z5.add, Z5.sub, Z5.scale, Z5.mul, phi2, Int.one_mul, Int.mul_one, Int.sub_zero]
    congr 1
    · have t1 : (k : Int) * L m + 5 * ((k : Int) * F m) = (k : Int) * (2 * L (m + 1)) := by
        rw [← hL5, Int.mul_add, ← Int.mul_assoc 5, Int.mul_comm 5 (k : Int), Int.mul_assoc]
      have t2 : F (m + 1) * ((k : Int) * L m - c + 5 * ((k : Int) * F m)) =
          2 * ((k : Int) * F (m + 1)) * L (m + 1) - c * F (m + 1) := by
        have s : (k : Int) * L m - c + 5 * ((k : Int) * F m) = (k : Int) * (2 * L (m + 1)) - c := by omega
        rw [s, Int.mul_sub]
        have a1 : F (m + 1) * ((k : Int) * (2 * L (m + 1))) = 2 * ((k : Int) * F (m + 1)) * L (m + 1) := by
          rw [← Int.mul_assoc, Int.mul_comm (F (m + 1)) (k : Int), ← Int.mul_assoc ((k : Int) * F (m + 1)) 2,
              Int.mul_comm ((k : Int) * F (m + 1)) 2]
        rw [a1, Int.mul_comm (F (m + 1)) c]
      have t3 : 2 * F m * ((l : Int) * L (m + 1) - c) =
          2 * ((l : Int) * F m) * L (m + 1) - c * (2 * F m) := by
        rw [Int.mul_sub]
        have a1 : 2 * F m * ((l : Int) * L (m + 1)) = 2 * ((l : Int) * F m) * L (m + 1) := by
          rw [← Int.mul_assoc (2 * F m), Int.mul_assoc 2, Int.mul_comm (F m) (l : Int)]
        rw [a1, Int.mul_comm (2 * F m) c]
      have t4 : c * F (m + 1) + c * (2 * F m) = c * L (m + 1) := by rw [← Int.mul_add, hLm1]
      have t5 : (2 * M - c) * L (m + 1) =
          2 * ((k : Int) * F (m + 1)) * L (m + 1) + 2 * ((l : Int) * F m) * L (m + 1) - c * L (m + 1) := by
        simp only [M]; rw [Int.sub_mul, Int.mul_add, Int.add_mul]
      rw [t2, t3, t5]; omega
    · have t1 : (k : Int) * L m + (k : Int) * F m = (k : Int) * (2 * F (m + 1)) := by
        rw [← hLF, Int.mul_add]
      have t2 : F (m + 1) * ((k : Int) * F m + ((k : Int) * L m - c)) =
          2 * ((k : Int) * F (m + 1)) * F (m + 1) - c * F (m + 1) := by
        have s : (k : Int) * F m + ((k : Int) * L m - c) = (k : Int) * (2 * F (m + 1)) - c := by omega
        rw [s, Int.mul_sub]
        have a1 : F (m + 1) * ((k : Int) * (2 * F (m + 1))) = 2 * ((k : Int) * F (m + 1)) * F (m + 1) := by
          rw [← Int.mul_assoc, Int.mul_comm (F (m + 1)) (k : Int), ← Int.mul_assoc ((k : Int) * F (m + 1)) 2,
              Int.mul_comm ((k : Int) * F (m + 1)) 2]
        rw [a1, Int.mul_comm (F (m + 1)) c]
      have t3 : 2 * F m * ((l : Int) * F (m + 1)) = 2 * ((l : Int) * F m) * F (m + 1) := by
        rw [← Int.mul_assoc (2 * F m), Int.mul_assoc 2, Int.mul_comm (F m) (l : Int)]
      have t5 : (2 * M - c) * F (m + 1) =
          2 * ((k : Int) * F (m + 1)) * F (m + 1) + 2 * ((l : Int) * F m) * F (m + 1) - c * F (m + 1) := by
        simp only [M]; rw [Int.sub_mul, Int.mul_add, Int.add_mul]
      rw [t2, t3, t5]; omega
  have hLoEq := hcomb (2 * (N : Int))
  -- For Hi, negate: scale (c - 2*M) (phi2 (m+1))
  have hHiEq : Z5.add
      (Z5.scale (F (m + 1)) (Z5.mul ⟨1, 1⟩ (Z5.sub ⟨2 * ((N : Int) + 1), 0⟩ (Z5.scale (k : Int) (phi2 m)))))
      (Z5.scale (2 * F m) (Z5.sub ⟨2 * ((N : Int) + 1), 0⟩ (Z5.scale (l : Int) (phi2 (m + 1))))) =
      Z5.scale (2 * ((N : Int) + 1) - 2 * M) (phi2 (m + 1)) := by
    have hc := hcomb (2 * ((N : Int) + 1))
    have hneg_l : Z5.add
        (Z5.scale (F (m + 1)) (Z5.mul ⟨1, 1⟩ (Z5.sub ⟨2 * ((N : Int) + 1), 0⟩ (Z5.scale (k : Int) (phi2 m)))))
        (Z5.scale (2 * F m) (Z5.sub ⟨2 * ((N : Int) + 1), 0⟩ (Z5.scale (l : Int) (phi2 (m + 1))))) =
        Z5.neg (Z5.add
          (Z5.scale (F (m + 1)) (Z5.mul ⟨1, 1⟩ (Z5.sub (Z5.scale (k : Int) (phi2 m)) ⟨2 * ((N : Int) + 1), 0⟩)))
          (Z5.scale (2 * F m) (Z5.sub (Z5.scale (l : Int) (phi2 (m + 1))) ⟨2 * ((N : Int) + 1), 0⟩))) := by
      simp only [Z5.add, Z5.sub, Z5.scale, Z5.mul, Z5.neg, phi2,
                 Int.one_mul, Int.mul_one, Int.sub_zero, Int.zero_sub,
                 Int.mul_add, Int.mul_sub, Int.mul_neg]
      congr 1 <;> omega
    rw [hneg_l, hc]
    simp only [Z5.neg, Z5.scale]
    congr 1 <;> (rw [← Int.neg_mul]; congr 1; omega)
  rw [hLoEq] at hSumLo
  rw [hHiEq] at hSumHi
  have hpos_c : ∀ c : Int, Z5.Pos (Z5.scale c (phi2 (m + 1))) → 0 < c := by
    intro c hc
    by_cases hcp : 0 < c
    · exact hcp
    · exfalso
      have hLm1_p : 0 < L (m + 1) := L_pos (m + 1)
      have hFm1_p : 0 < F (m + 1) := F_pos (by omega)
      have h1 : c * L (m + 1) ≤ 0 := by
        have t : 0 ≤ (-c) * L (m + 1) := Int.mul_nonneg (by omega) (by omega)
        rw [Int.neg_mul] at t; omega
      have h2 : c * F (m + 1) ≤ 0 := by
        have t : 0 ≤ (-c) * F (m + 1) := Int.mul_nonneg (by omega) (by omega)
        rw [Int.neg_mul] at t; omega
      simp only [Z5.Pos, Z5.scale, phi2] at hc
      rcases hc with ⟨_, _, ha | hb⟩ | ⟨ha, _, _⟩ | ⟨_, hb, _⟩ <;> omega
  have hMN1 := hpos_c _ hSumLo
  have hMN2 := hpos_c _ hSumHi
  omega

/-! ## Section 6: The Pairwise Intersection Theorem (`min(R_i ∩ R_j) ≥ L_{2i+1}`) -/

theorem phi2_add_sign_phiInv2 (m : Nat) :
    Z5.add (phi2 m) (Z5.scale (sign m) (phiInv2 m)) = ⟨2 * L m, 0⟩ := by
  simp only [Z5.add, Z5.scale, phi2, phiInv2]
  have hs : sign m * sign m = 1 := by simp only [sign]; split <;> decide
  have e1 : sign m * (sign m * L m) = L m := by rw [← Int.mul_assoc, hs, Int.one_mul]
  have e2 : sign m * -(sign m * F m) = -F m := by rw [Int.mul_neg, ← Int.mul_assoc, hs, Int.one_mul]
  rw [e1, e2]; congr 1 <;> omega

theorem phi2_odd_gt_2L (m : Nat) (hodd : m % 2 = 1) :
    Z5.Pos (Z5.sub (phi2 m) ⟨2 * L m, 0⟩) := by
  have hs : sign m = -1 := by simp only [sign]; omega
  have heq : Z5.sub (phi2 m) ⟨2 * L m, 0⟩ = phiInv2 m := by
    have h := phi2_add_sign_phiInv2 m
    rw [hs] at h
    simp only [Z5.add, Z5.scale, Z5.sub, phi2, phiInv2, Int.neg_mul, Int.one_mul] at h ⊢
    injection h with ha hb
    congr 1 <;> omega
  rw [heq]; exact pos_phiInv2 m

private theorem mul_phi2_2m_phiInv2 (m : Nat) :
    Z5.mul (phi2 (2 * m)) (phiInv2 m) = Z5.scale 2 (phi2 m) := by
  have hsplit : Z5.mul (phi2 m) (phi2 m) = Z5.scale 2 (phi2 (2 * m)) := by
    have h := mul_phi2_phi2 m m
    have h2 : m + m = 2 * m := by omega
    rw [h2] at h
    exact h
  have h4 : Z5.scale 2 (Z5.mul (phi2 (2 * m)) (phiInv2 m)) = Z5.scale 4 (phi2 m) := by
    rw [← Z5.mul_scale_left, ← hsplit, Z5.mul_assoc, mul_phi2_phiInv2 m]
    simp only [Z5.mul, Z5.scale]; congr 1 <;> omega
  cases hres : Z5.mul (phi2 (2 * m)) (phiInv2 m) with
  | mk a b =>
    rw [hres] at h4; simp only [Z5.scale] at h4 ⊢
    injection h4 with ha hb; congr 1 <;> omega

theorem conj_bound_i {i k : Nat}
    (hlt : Z5.Pos (Z5.sub (phi2 (2 * i + 1)) (Z5.scale (k : Int) (phi2 i)))) :
    Z5.Pos (Z5.sub ⟨1, 1⟩ (Z5.scale (k : Int) (phiInv2 i))) := by
  rw [← pos_mul_phi2_iff (2 * i), Z5.mul_sub_right, Z5.mul_scale_right, mul_phi2_2m_phiInv2 i]
  have h1 : Z5.mul (phi2 (2 * i)) ⟨1, 1⟩ = Z5.scale 2 (phi2 (2 * i + 1)) := by
    rw [Z5.mul_comm, mul_phi2_1_phi2 (2 * i)]
  rw [h1]
  have heq : Z5.sub (Z5.scale 2 (phi2 (2 * i + 1))) (Z5.scale (k : Int) (Z5.scale 2 (phi2 i))) =
      Z5.scale 2 (Z5.sub (phi2 (2 * i + 1)) (Z5.scale (k : Int) (phi2 i))) := by
    simp only [Z5.sub, Z5.scale]
    congr 1 <;> (rw [Int.mul_sub, ← Int.mul_assoc (k : Int) 2, Int.mul_comm (k : Int) 2, Int.mul_assoc 2])
  rw [heq]; exact Z5.pos_scale (by omega) hlt

theorem conj_bound_j {i j k : Nat} (hij : i < j)
    (hlt : Z5.Pos (Z5.sub (phi2 (2 * i + 1)) (Z5.scale (k : Int) (phi2 j)))) :
    Z5.Pos (Z5.sub ⟨-1, 1⟩ (Z5.scale (k : Int) (phiInv2 j))) := by
  have hlt2 : Z5.Pos (Z5.sub (phi2 (2 * j - 1)) (Z5.scale (k : Int) (phi2 j))) := by
    rcases phi2_le (a := 2 * i + 1) (b := 2 * j - 1) (by omega) with heq | hpos
    · rw [← heq]; exact hlt
    · have hsplit : Z5.sub (phi2 (2 * j - 1)) (Z5.scale (k : Int) (phi2 j)) =
          Z5.add (Z5.sub (phi2 (2 * j - 1)) (phi2 (2 * i + 1)))
                 (Z5.sub (phi2 (2 * i + 1)) (Z5.scale (k : Int) (phi2 j))) := by
        simp only [Z5.add, Z5.sub]; congr 1 <;> omega
      rw [hsplit]; exact Z5.pos_add hpos hlt
  rw [← pos_mul_phi2_iff (2 * j), Z5.mul_sub_right, Z5.mul_scale_right, mul_phi2_2m_phiInv2 j]
  have h1 : Z5.mul (phi2 (2 * j)) ⟨-1, 1⟩ = Z5.scale 2 (phi2 (2 * j - 1)) := by
    have hex : ∃ t : Nat, 2 * j = t + 1 ∧ 2 * j - 1 = t := ⟨2 * j - 1, by omega, rfl⟩
    rcases hex with ⟨t, ht1, ht2⟩
    rw [ht2, ht1]
    simp only [Z5.mul, Z5.scale, phi2, Int.mul_one, Int.mul_neg]
    have hL := L_sub_5F t; have hF := L_sub_F t
    congr 1 <;> omega
  rw [h1]
  have heq : Z5.sub (Z5.scale 2 (phi2 (2 * j - 1))) (Z5.scale (k : Int) (Z5.scale 2 (phi2 j))) =
      Z5.scale 2 (Z5.sub (phi2 (2 * j - 1)) (Z5.scale (k : Int) (phi2 j))) := by
    simp only [Z5.sub, Z5.scale]
    congr 1 <;> (rw [Int.mul_sub, ← Int.mul_assoc (k : Int) 2, Int.mul_comm (k : Int) 2, Int.mul_assoc 2])
  rw [heq]; exact Z5.pos_scale (by omega) hlt2

/-- **Pairwise Intersection Theorem**:
    For all integers `1 ≤ i < j` and `N ≥ 1`, if `N ∈ R_i ∩ R_j`, then `N ≥ L_{2i + 1}`. -/
theorem pairwise_intersection_lower_bound {N i j : Nat}
    (_hi : 1 ≤ i) (hij : i < j) (hRi : inRow N i) (hRj : inRow N j) :
    lucas (2 * i + 1) ≤ N := by
  by_cases hge : lucas (2 * i + 1) ≤ N
  · exact hge
  · exfalso
    rcases hRi with ⟨ki, hki1, hkiLo, hkiHi⟩
    rcases hRj with ⟨kj, hkj1, hkjLo, hkjHi⟩
    have hNlt : (N : Int) + 1 ≤ L (2 * i + 1) := by simp only [L]; omega
    have hphi_gt : Z5.Pos (Z5.sub (phi2 (2 * i + 1)) ⟨2 * ((N : Int) + 1), 0⟩) := by
      have h1 := phi2_odd_gt_2L (2 * i + 1) (by omega)
      have hsplit : Z5.sub (phi2 (2 * i + 1)) ⟨2 * ((N : Int) + 1), 0⟩ =
          Z5.add (Z5.sub (phi2 (2 * i + 1)) ⟨2 * L (2 * i + 1), 0⟩)
                 ⟨2 * (L (2 * i + 1) - ((N : Int) + 1)), 0⟩ := by
        simp only [Z5.add, Z5.sub]; congr 1 <;> omega
      rw [hsplit]
      exact Z5.pos_add_nonneg h1 (by dsimp only; omega) (by dsimp only; omega)
    have hki_lt_phi : Z5.Pos (Z5.sub (phi2 (2 * i + 1)) (Z5.scale (ki : Int) (phi2 i))) := by
      have hsplit : Z5.sub (phi2 (2 * i + 1)) (Z5.scale (ki : Int) (phi2 i)) =
          Z5.add (Z5.sub (phi2 (2 * i + 1)) ⟨2 * ((N : Int) + 1), 0⟩)
                 (Z5.sub ⟨2 * ((N : Int) + 1), 0⟩ (Z5.scale (ki : Int) (phi2 i))) := by
        simp only [Z5.add, Z5.sub]; congr 1 <;> omega
      rw [hsplit]; exact Z5.pos_add hphi_gt hkiHi
    have hkj_lt_phi : Z5.Pos (Z5.sub (phi2 (2 * i + 1)) (Z5.scale (kj : Int) (phi2 j))) := by
      have hsplit : Z5.sub (phi2 (2 * i + 1)) (Z5.scale (kj : Int) (phi2 j)) =
          Z5.add (Z5.sub (phi2 (2 * i + 1)) ⟨2 * ((N : Int) + 1), 0⟩)
                 (Z5.sub ⟨2 * ((N : Int) + 1), 0⟩ (Z5.scale (kj : Int) (phi2 j))) := by
        simp only [Z5.add, Z5.sub]; congr 1 <;> omega
      rw [hsplit]; exact Z5.pos_add hphi_gt hkjHi
    have hci : Z5.Pos (Z5.sub ⟨1, 1⟩ (Z5.scale (ki : Int) (phiInv2 i))) := conj_bound_i hki_lt_phi
    have hcj : Z5.Pos (Z5.sub ⟨-1, 1⟩ (Z5.scale (kj : Int) (phiInv2 j))) := conj_bound_j hij hkj_lt_phi
    have hci_pos : Z5.Pos (Z5.scale (ki : Int) (phiInv2 i)) := Z5.pos_scale (by omega) (pos_phiInv2 i)
    have hcj_pos : Z5.Pos (Z5.scale (kj : Int) (phiInv2 j)) := Z5.pos_scale (by omega) (pos_phiInv2 j)
    have hphi_lt_4 : Z5.Pos (Z5.sub ⟨4, 0⟩ ⟨1, 1⟩) := by right; left; decide
    have hphiInv_lt_2 : Z5.Pos (Z5.sub ⟨2, 0⟩ ⟨-1, 1⟩) := by right; left; decide
    have hci_lt_4 : Z5.Pos (Z5.sub ⟨4, 0⟩ (Z5.scale (ki : Int) (phiInv2 i))) := by
      have hsplit : Z5.sub ⟨4, 0⟩ (Z5.scale (ki : Int) (phiInv2 i)) =
          Z5.add (Z5.sub ⟨4, 0⟩ ⟨1, 1⟩) (Z5.sub ⟨1, 1⟩ (Z5.scale (ki : Int) (phiInv2 i))) := by
        simp only [Z5.add, Z5.sub]; congr 1 <;> omega
      rw [hsplit]; exact Z5.pos_add hphi_lt_4 hci
    have hcj_lt_2 : Z5.Pos (Z5.sub ⟨2, 0⟩ (Z5.scale (kj : Int) (phiInv2 j))) := by
      have hsplit : Z5.sub ⟨2, 0⟩ (Z5.scale (kj : Int) (phiInv2 j)) =
          Z5.add (Z5.sub ⟨2, 0⟩ ⟨-1, 1⟩) (Z5.sub ⟨-1, 1⟩ (Z5.scale (kj : Int) (phiInv2 j))) := by
        simp only [Z5.add, Z5.sub]; congr 1 <;> omega
      rw [hsplit]; exact Z5.pos_add hphiInv_lt_2 hcj
    have hrep : ∀ (k m : Nat),
        Z5.add (Z5.scale (k : Int) (phi2 m)) (Z5.scale (sign m) (Z5.scale (k : Int) (phiInv2 m))) =
        ⟨2 * ((k : Int) * L m), 0⟩ := by
      intro k m
      have h := phi2_add_sign_phiInv2 m
      simp only [Z5.add, Z5.scale] at h ⊢
      injection h with ha hb
      congr 1
      · have e : sign m * ((k : Int) * (phiInv2 m).a) = (k : Int) * (sign m * (phiInv2 m).a) := by
          rw [← Int.mul_assoc, Int.mul_comm (sign m) (k : Int), Int.mul_assoc]
        rw [e, ← Int.mul_add, ha, ← Int.mul_assoc, Int.mul_comm (k : Int) 2, Int.mul_assoc]
      · have e : sign m * ((k : Int) * (phiInv2 m).b) = (k : Int) * (sign m * (phiInv2 m).b) := by
          rw [← Int.mul_assoc, Int.mul_comm (sign m) (k : Int), Int.mul_assoc]
        rw [e, ← Int.mul_add, hb, Int.mul_zero]
    have hN_kj : (j % 2 = 1 ∧ (N : Int) = (kj : Int) * L j) ∨
                 (j % 2 = 0 ∧ (N : Int) = (kj : Int) * L j - 1) := by
      have hr := hrep kj j
      by_cases hj : j % 2 = 0
      · right; refine ⟨hj, ?_⟩
        have hs : sign j = 1 := by simp only [sign, hj]; rfl
        rw [hs] at hr
        have h1 : Z5.Pos ⟨2 * ((kj : Int) * L j - (N : Int)), 0⟩ := by
          have heq : (⟨2 * ((kj : Int) * L j - (N : Int)), 0⟩ : Z5) =
              Z5.add (Z5.sub (Z5.scale (kj : Int) (phi2 j)) ⟨2 * (N : Int), 0⟩)
                     (Z5.scale (kj : Int) (phiInv2 j)) := by
            simp only [Z5.add, Z5.sub, Z5.scale, Int.one_mul] at hr ⊢
            injection hr with ha hb; congr 1 <;> omega
          rw [heq]; exact Z5.pos_add hkjLo hcj_pos
        have h2 : Z5.Pos ⟨2 * ((N : Int) + 2 - (kj : Int) * L j), 0⟩ := by
          have heq : (⟨2 * ((N : Int) + 2 - (kj : Int) * L j), 0⟩ : Z5) =
              Z5.add (Z5.sub ⟨2 * ((N : Int) + 1), 0⟩ (Z5.scale (kj : Int) (phi2 j)))
                     (Z5.sub ⟨2, 0⟩ (Z5.scale (kj : Int) (phiInv2 j))) := by
            simp only [Z5.add, Z5.sub, Z5.scale, Int.one_mul] at hr ⊢
            injection hr with ha hb; congr 1 <;> omega
          rw [heq]; exact Z5.pos_add hkjHi hcj_lt_2
        have g1 := (Z5.pos_ofInt_iff _).mp h1
        have g2 := (Z5.pos_ofInt_iff _).mp h2
        omega
      · left; refine ⟨by omega, ?_⟩
        have hs : sign j = -1 := by simp only [sign, hj]; rfl
        rw [hs] at hr
        have h1 : Z5.Pos ⟨2 * ((N : Int) + 1 - (kj : Int) * L j), 0⟩ := by
          have heq : (⟨2 * ((N : Int) + 1 - (kj : Int) * L j), 0⟩ : Z5) =
              Z5.add (Z5.sub ⟨2 * ((N : Int) + 1), 0⟩ (Z5.scale (kj : Int) (phi2 j)))
                     (Z5.scale (kj : Int) (phiInv2 j)) := by
            simp only [Z5.add, Z5.sub, Z5.scale, Int.neg_mul, Int.one_mul] at hr ⊢
            injection hr with ha hb; congr 1 <;> omega
          rw [heq]; exact Z5.pos_add hkjHi hcj_pos
        have h2 : Z5.Pos ⟨2 * ((kj : Int) * L j + 1 - (N : Int)), 0⟩ := by
          have heq : (⟨2 * ((kj : Int) * L j + 1 - (N : Int)), 0⟩ : Z5) =
              Z5.add (Z5.sub (Z5.scale (kj : Int) (phi2 j)) ⟨2 * (N : Int), 0⟩)
                     (Z5.sub ⟨2, 0⟩ (Z5.scale (kj : Int) (phiInv2 j))) := by
            simp only [Z5.add, Z5.sub, Z5.scale, Int.neg_mul, Int.one_mul] at hr ⊢
            injection hr with ha hb; congr 1 <;> omega
          rw [heq]; exact Z5.pos_add hkjLo hcj_lt_2
        have g1 := (Z5.pos_ofInt_iff _).mp h1
        have g2 := (Z5.pos_ofInt_iff _).mp h2
        omega
    have hN_ki : -1 ≤ (ki : Int) * L i - (N : Int) ∧ (ki : Int) * L i - (N : Int) ≤ 2 := by
      have hr := hrep ki i
      by_cases hi2 : i % 2 = 0
      · have hs : sign i = 1 := by simp only [sign, hi2]; rfl
        rw [hs] at hr
        have h1 : Z5.Pos ⟨2 * ((ki : Int) * L i - (N : Int)), 0⟩ := by
          have heq : (⟨2 * ((ki : Int) * L i - (N : Int)), 0⟩ : Z5) =
              Z5.add (Z5.sub (Z5.scale (ki : Int) (phi2 i)) ⟨2 * (N : Int), 0⟩)
                     (Z5.scale (ki : Int) (phiInv2 i)) := by
            simp only [Z5.add, Z5.sub, Z5.scale, Int.one_mul] at hr ⊢
            injection hr with ha hb; congr 1 <;> omega
          rw [heq]; exact Z5.pos_add hkiLo hci_pos
        have h2 : Z5.Pos ⟨2 * ((N : Int) + 3 - (ki : Int) * L i), 0⟩ := by
          have heq : (⟨2 * ((N : Int) + 3 - (ki : Int) * L i), 0⟩ : Z5) =
              Z5.add (Z5.sub ⟨2 * ((N : Int) + 1), 0⟩ (Z5.scale (ki : Int) (phi2 i)))
                     (Z5.sub ⟨4, 0⟩ (Z5.scale (ki : Int) (phiInv2 i))) := by
            simp only [Z5.add, Z5.sub, Z5.scale, Int.one_mul] at hr ⊢
            injection hr with ha hb; congr 1 <;> omega
          rw [heq]; exact Z5.pos_add hkiHi hci_lt_4
        have g1 := (Z5.pos_ofInt_iff _).mp h1
        have g2 := (Z5.pos_ofInt_iff _).mp h2
        omega
      · have hs : sign i = -1 := by simp only [sign, hi2]; rfl
        rw [hs] at hr
        have h1 : Z5.Pos ⟨2 * ((N : Int) + 1 - (ki : Int) * L i), 0⟩ := by
          have heq : (⟨2 * ((N : Int) + 1 - (ki : Int) * L i), 0⟩ : Z5) =
              Z5.add (Z5.sub ⟨2 * ((N : Int) + 1), 0⟩ (Z5.scale (ki : Int) (phi2 i)))
                     (Z5.scale (ki : Int) (phiInv2 i)) := by
            simp only [Z5.add, Z5.sub, Z5.scale, Int.neg_mul, Int.one_mul] at hr ⊢
            injection hr with ha hb; congr 1 <;> omega
          rw [heq]; exact Z5.pos_add hkiHi hci_pos
        have h2 : Z5.Pos ⟨2 * ((ki : Int) * L i + 2 - (N : Int)), 0⟩ := by
          have heq : (⟨2 * ((ki : Int) * L i + 2 - (N : Int)), 0⟩ : Z5) =
              Z5.add (Z5.sub (Z5.scale (ki : Int) (phi2 i)) ⟨2 * (N : Int), 0⟩)
                     (Z5.sub ⟨4, 0⟩ (Z5.scale (ki : Int) (phiInv2 i))) := by
            simp only [Z5.add, Z5.sub, Z5.scale, Int.neg_mul, Int.one_mul] at hr ⊢
            injection hr with ha hb; congr 1 <;> omega
          rw [heq]; exact Z5.pos_add hkiLo hci_lt_4
        have g1 := (Z5.pos_ofInt_iff _).mp h1
        have g2 := (Z5.pos_ofInt_iff _).mp h2
        omega
    let t : Int := (ki : Int) * L i - (kj : Int) * L j
    let u : Int := (ki : Int) * F i - (kj : Int) * F j
    have ht_range : -2 ≤ t ∧ t ≤ 2 := by
      rcases hN_kj with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> omega
    have htu_parity : t % 2 = u % 2 := by
      have hp1 := L_F_parity i
      have hp2 := L_F_parity j
      have h1 : ((ki : Int) * L i - (ki : Int) * F i) % 2 = 0 := by
        rw [← Int.mul_sub, Int.mul_emod]
        have hd : (L i - F i) % 2 = 0 := by omega
        rw [hd]; simp
      have h2 : ((kj : Int) * L j - (kj : Int) * F j) % 2 = 0 := by
        rw [← Int.mul_sub, Int.mul_emod]
        have hd : (L j - F j) % 2 = 0 := by omega
        rw [hd]; simp
      omega
    have hdiff_lt : Z5.Pos ⟨2 - t, -u⟩ := by
      have heq : (⟨2 - t, -u⟩ : Z5) =
          Z5.add (Z5.sub ⟨2 * ((N : Int) + 1), 0⟩ (Z5.scale (ki : Int) (phi2 i)))
                 (Z5.sub (Z5.scale (kj : Int) (phi2 j)) ⟨2 * (N : Int), 0⟩) := by
        simp only [Z5.add, Z5.sub, Z5.scale, phi2, t, u]; congr 1 <;> omega
      rw [heq]; exact Z5.pos_add hkiHi hkjLo
    have hdiff_gt : Z5.Pos ⟨2 + t, u⟩ := by
      have heq : (⟨2 + t, u⟩ : Z5) =
          Z5.add (Z5.sub (Z5.scale (ki : Int) (phi2 i)) ⟨2 * (N : Int), 0⟩)
                 (Z5.sub ⟨2 * ((N : Int) + 1), 0⟩ (Z5.scale (kj : Int) (phi2 j))) := by
        simp only [Z5.add, Z5.sub, Z5.scale, phi2, t, u]; congr 1 <;> omega
      rw [heq]; exact Z5.pos_add hkiLo hkjHi
    have h_not_zero : ¬ (t = 0 ∧ u = 0) := by
      intro ⟨ht0, hu0⟩
      have hkiL : (ki : Int) * L i = (kj : Int) * L j := by omega
      have hkiF : (ki : Int) * F i = (kj : Int) * F j := by omega
      have hdet : (ki : Int) * (L i * F j - F i * L j) = 0 := by
        rw [Int.mul_sub, ← Int.mul_assoc, hkiL, ← Int.mul_assoc, hkiF,
            Int.mul_assoc, Int.mul_comm (L j) (F j), ← Int.mul_assoc]; omega
      have hd_eq : j = i + (j - i) := by omega
      have hcp := cross_product i (j - i)
      rw [← hd_eq] at hcp; rw [hcp] at hdet
      have hFpos : 0 < F (j - i) := F_pos (by omega)
      have hki_p : 0 < (ki : Int) := by omega
      have hnz : 2 * sign i * F (j - i) ≠ 0 := by simp only [sign]; split <;> omega
      have hmul_nz : (ki : Int) * (2 * sign i * F (j - i)) ≠ 0 := by
        by_cases hp : 0 < 2 * sign i * F (j - i)
        · have := Int.mul_pos hki_p hp; omega
        · have := Int.mul_pos hki_p (by omega : 0 < -(2 * sign i * F (j - i)))
          rw [Int.mul_neg] at this; omega
      exact hmul_nz hdet
    have hsq_bound : ∀ (c v : Int), 0 < c → v < 0 → Z5.Pos ⟨c, v⟩ → 5 * v * v < c * c := by
      intro c v hc hv hp; simp only [Z5.Pos] at hp
      rcases hp with ⟨_, hb, _⟩ | ⟨_, _, hsq⟩ | ⟨ha, _, _⟩
      · omega
      · exact hsq
      · omega
    have hpos11 : Z5.Pos ⟨1, 1⟩ := by left; decide
    have hcases : t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with ht | ht | ht | ht | ht
    · rw [ht] at hdiff_lt hdiff_gt htu_parity
      have hu_pos : 0 < u := by
        simp only [Z5.Pos] at hdiff_gt
        rcases hdiff_gt with ⟨_, _, h1 | h2⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
      have h5u : 5 * (-u) * (-u) < 4 * 4 := hsq_bound 4 (-u) (by omega) (by omega) hdiff_lt
      have he : 5 * (-u) * (-u) = 5 * (u * u) := by rw [Int.mul_assoc, Int.neg_mul_neg]
      rw [he] at h5u
      have hu_le : u ≤ 1 := by
        by_cases h2 : 2 ≤ u
        · have : 2 * 2 ≤ u * u := Z5.sq_le_sq_of_nonneg (by omega) h2; omega
        · omega
      omega
    · rw [ht] at hdiff_lt hdiff_gt htu_parity
      have hu_nn : 0 ≤ u := by
        by_cases hneg : u < 0
        · have h5u := hsq_bound 1 u (by omega) hneg hdiff_gt
          have hu2 : 1 ≤ u * u := by
            have := Z5.sq_le_sq_of_nonneg (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) ≤ -u)
            rw [Int.neg_mul_neg] at this; exact this
          rw [Int.mul_assoc 5] at h5u; omega
        · omega
      have hu_eq : u = 1 := by
        by_cases h2 : 2 ≤ u
        · have h5u := hsq_bound 3 (-u) (by omega) (by omega) hdiff_lt
          have he : 5 * (-u) * (-u) = 5 * (u * u) := by rw [Int.mul_assoc, Int.neg_mul_neg]
          rw [he] at h5u
          have : 2 * 2 ≤ u * u := Z5.sq_le_sq_of_nonneg (by omega) h2; omega
        · omega
      rcases hN_kj with ⟨hj_odd, _⟩ | ⟨hj_even, hN_eq⟩
      · have hsj : sign j = -1 := by simp only [sign]; omega
        have hri := hrep ki i; have hrj := hrep kj j; rw [hsj] at hrj
        have hconj_eq : Z5.add ⟨1, 1⟩ (Z5.scale (sign i) (Z5.scale (ki : Int) (phiInv2 i))) =
            Z5.neg (Z5.scale (kj : Int) (phiInv2 j)) := by
          simp only [Z5.add, Z5.scale, Z5.neg, phi2] at hri hrj ⊢
          injection hri with hia hib; injection hrj with hja hjb
          congr 1 <;> omega
        have hLHS_pos : Z5.Pos (Z5.add ⟨1, 1⟩ (Z5.scale (sign i) (Z5.scale (ki : Int) (phiInv2 i)))) := by
          simp only [sign]
          split
          · have e : Z5.scale 1 (Z5.scale (ki : Int) (phiInv2 i)) = Z5.scale (ki : Int) (phiInv2 i) := by
              simp only [Z5.scale, Int.one_mul]
            rw [e]; exact Z5.pos_add hpos11 hci_pos
          · have e : Z5.add ⟨1, 1⟩ (Z5.scale (-1) (Z5.scale (ki : Int) (phiInv2 i))) =
                Z5.sub ⟨1, 1⟩ (Z5.scale (ki : Int) (phiInv2 i)) := by
              simp only [Z5.add, Z5.sub, Z5.scale, Int.neg_mul, Int.one_mul]; congr 1 <;> omega
            rw [e]; exact hci
        rw [hconj_eq] at hLHS_pos; exact Z5.not_pos_neg hcj_pos hLHS_pos
      · have hsj : sign j = 1 := by simp only [sign, hj_even]; rfl
        have hrj := hrep kj j; rw [hsj] at hrj
        have hcontra : Z5.sub ⟨2 * ((N : Int) + 1), 0⟩ (Z5.scale (ki : Int) (phi2 i)) =
            Z5.neg (Z5.sub ⟨-1, 1⟩ (Z5.scale (kj : Int) (phiInv2 j))) := by
          simp only [Z5.add, Z5.sub, Z5.scale, Z5.neg, phi2, Int.one_mul] at hrj ⊢
          injection hrj with hja hjb; congr 1 <;> omega
        rw [hcontra] at hkiHi; exact Z5.not_pos_neg hcj hkiHi
    · rw [ht] at hdiff_lt hdiff_gt
      have hu0 : u = 0 := by
        by_cases hp : 0 < u
        · have h5u := hsq_bound 2 (-u) (by omega) (by omega) hdiff_lt
          have he : 5 * (-u) * (-u) = 5 * (u * u) := by rw [Int.mul_assoc, Int.neg_mul_neg]
          rw [he] at h5u
          have : 1 * 1 ≤ u * u := Z5.sq_le_sq_of_nonneg (by omega) (by omega); omega
        · by_cases hn : u < 0
          · have h5u := hsq_bound 2 u (by omega) hn hdiff_gt
            have : 1 * 1 ≤ (-u) * (-u) := Z5.sq_le_sq_of_nonneg (by omega) (by omega)
            rw [Int.neg_mul_neg] at this; rw [Int.mul_assoc 5] at h5u; omega
          · omega
      exact h_not_zero ⟨ht, hu0⟩
    · rw [ht] at hdiff_lt hdiff_gt htu_parity
      have hu_np : u ≤ 0 := by
        by_cases hp : 0 < u
        · have h5u := hsq_bound 1 (-u) (by omega) (by omega) hdiff_lt
          have he : 5 * (-u) * (-u) = 5 * (u * u) := by rw [Int.mul_assoc, Int.neg_mul_neg]
          rw [he] at h5u
          have : 1 * 1 ≤ u * u := Z5.sq_le_sq_of_nonneg (by omega) (by omega); omega
        · omega
      have hu_eq : u = -1 := by
        by_cases h2 : u ≤ -2
        · have h5u := hsq_bound 3 u (by omega) (by omega) hdiff_gt
          have : 2 * 2 ≤ (-u) * (-u) := Z5.sq_le_sq_of_nonneg (by omega) (by omega)
          rw [Int.neg_mul_neg] at this; rw [Int.mul_assoc 5] at h5u; omega
        · omega
      rcases hN_kj with ⟨hj_odd, hN_eq⟩ | ⟨hj_even, _⟩
      · have hsj : sign j = -1 := by simp only [sign]; omega
        have hrj := hrep kj j; rw [hsj] at hrj
        have hcontra : Z5.sub (Z5.scale (ki : Int) (phi2 i)) ⟨2 * (N : Int), 0⟩ =
            Z5.neg (Z5.sub ⟨-1, 1⟩ (Z5.scale (kj : Int) (phiInv2 j))) := by
          simp only [Z5.add, Z5.sub, Z5.scale, Z5.neg, phi2, Int.neg_mul, Int.one_mul] at hrj ⊢
          injection hrj with hja hjb; congr 1 <;> omega
        rw [hcontra] at hkiLo; exact Z5.not_pos_neg hcj hkiLo
      · have hsj : sign j = 1 := by simp only [sign, hj_even]; rfl
        have hri := hrep ki i; have hrj := hrep kj j; rw [hsj] at hrj
        have hconj_eq : Z5.sub ⟨1, 1⟩ (Z5.scale (sign i) (Z5.scale (ki : Int) (phiInv2 i))) =
            Z5.neg (Z5.scale (kj : Int) (phiInv2 j)) := by
          simp only [Z5.add, Z5.sub, Z5.scale, Z5.neg, phi2, Int.one_mul] at hri hrj ⊢
          injection hri with hia hib; injection hrj with hja hjb
          congr 1 <;> omega
        have hLHS_pos : Z5.Pos (Z5.sub ⟨1, 1⟩ (Z5.scale (sign i) (Z5.scale (ki : Int) (phiInv2 i)))) := by
          simp only [sign]
          split
          · have e : Z5.scale 1 (Z5.scale (ki : Int) (phiInv2 i)) = Z5.scale (ki : Int) (phiInv2 i) := by
              simp only [Z5.scale, Int.one_mul]
            rw [e]; exact hci
          · have e : Z5.sub ⟨1, 1⟩ (Z5.scale (-1) (Z5.scale (ki : Int) (phiInv2 i))) =
                Z5.add ⟨1, 1⟩ (Z5.scale (ki : Int) (phiInv2 i)) := by
              simp only [Z5.add, Z5.sub, Z5.scale, Int.neg_mul, Int.one_mul]; congr 1 <;> omega
            rw [e]; exact Z5.pos_add hpos11 hci_pos
        rw [hconj_eq] at hLHS_pos; exact Z5.not_pos_neg hcj_pos hLHS_pos
    · rw [ht] at hdiff_lt hdiff_gt htu_parity
      have hu_neg : u < 0 := by
        simp only [Z5.Pos] at hdiff_lt
        rcases hdiff_lt with ⟨_, _, h1 | h2⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
      have h5u := hsq_bound 4 u (by omega) hu_neg hdiff_gt
      have hu_ge : -1 ≤ u := by
        by_cases h2 : u ≤ -2
        · have : 2 * 2 ≤ (-u) * (-u) := Z5.sq_le_sq_of_nonneg (by omega) (by omega)
          rw [Int.neg_mul_neg] at this; rw [Int.mul_assoc 5] at h5u; omega
        · omega
      omega

/-! ## Section 7: Exact occurrence set of `L_m` for odd `m ≥ 3` (Ashburn Proposition 10) -/

theorem lucas_in_row_self {m : Nat} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    inRow (lucas m) m := by
  refine ⟨1, Nat.le_refl 1, ?_, ?_⟩
  · have h1 : Z5.scale ((1 : Nat) : Int) (phi2 m) = phi2 m := by
      simp only [Z5.scale, phi2]; congr 1 <;> omega
    rw [h1]; exact phi2_odd_gt_2L m hodd
  · have hs : sign m = -1 := by simp only [sign]; omega
    have hrep := phi2_add_sign_phiInv2 m; rw [hs] at hrep
    have heq : Z5.sub ⟨2 * ((lucas m : Int) + 1), 0⟩ (Z5.scale ((1 : Nat) : Int) (phi2 m)) =
        Z5.sub ⟨2, 0⟩ (phiInv2 m) := by
      simp only [Z5.add, Z5.sub, Z5.scale, Int.neg_mul, Int.one_mul, L] at hrep ⊢
      injection hrep with ha hb; congr 1 <;> omega
    rw [heq]
    have h1 : Z5.Pos (Z5.sub ⟨2, 0⟩ (phiInv2 1)) := by
      simp only [phiInv2, sign, L_one, F_one, Z5.sub]; right; left; decide
    rcases phiInv2_le (a := 1) (b := m) (by omega) with heq1 | hpos
    · rw [← heq1]; exact h1
    · have hsplit : Z5.sub ⟨2, 0⟩ (phiInv2 m) =
          Z5.add (Z5.sub ⟨2, 0⟩ (phiInv2 1)) (Z5.sub (phiInv2 1) (phiInv2 m)) := by
        simp only [Z5.add, Z5.sub]; congr 1 <;> omega
      rw [hsplit]; exact Z5.pos_add h1 hpos

private theorem mul_phiInv2_add_phi2 (a b : Nat) :
    Z5.mul (phiInv2 (a + b)) (phi2 b) = Z5.scale 2 (phiInv2 a) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, phi2, L_zero, F_zero, Z5.mul, Z5.scale]; congr 1 <;> omega
  | succ k ih =>
    have hidx : a + (k + 1) = a + k + 1 := by omega
    rw [hidx]
    have h4 : Z5.scale 4 (Z5.mul (phiInv2 (a + k + 1)) (phi2 (k + 1))) = Z5.scale 8 (phiInv2 a) := by
      have hsc : Z5.mul (Z5.scale 2 (phiInv2 (a + k + 1))) (Z5.scale 2 (phi2 (k + 1))) =
          Z5.scale 4 (Z5.mul (phiInv2 (a + k + 1)) (phi2 (k + 1))) := by
        rw [Z5.mul_scale_left, Z5.mul_scale_right, Z5.scale_scale]; rfl
      rw [← hsc, ← mul_phiInv2_1_phiInv2 (a + k), ← mul_phi2_1_phi2 k]
      have hpair : ∀ x y : Z5, Z5.mul (Z5.mul ⟨-1, 1⟩ x) (Z5.mul ⟨1, 1⟩ y) = Z5.scale 4 (Z5.mul x y) := by
        intro x y
        rw [Z5.mul_assoc, ← Z5.mul_assoc x ⟨1, 1⟩ y, Z5.mul_comm x ⟨1, 1⟩, Z5.mul_assoc ⟨1, 1⟩ x y,
            ← Z5.mul_assoc ⟨-1, 1⟩ ⟨1, 1⟩]
        have h40 : Z5.mul ⟨-1, 1⟩ ⟨1, 1⟩ = ⟨4, 0⟩ := by decide
        rw [h40]; simp only [Z5.mul, Z5.scale]; congr 1 <;> omega
      rw [hpair, ih, Z5.scale_scale]; rfl
    cases hres : Z5.mul (phiInv2 (a + k + 1)) (phi2 (k + 1)) with
    | mk u v =>
      rw [hres] at h4; simp only [Z5.scale] at h4 ⊢
      injection h4 with hu hv; congr 1 <;> omega

/-- Algebraic identity: `L_{m - i} * phi2 i = phi2 m + sign (m - i) * phiInv2 (m - 2*i)`
    when `2*i ≤ m`. -/
theorem lucas_mul_phi2_identity {m i : Nat} (h2i : 2 * i ≤ m) :
    Z5.scale (L (m - i)) (phi2 i) =
      Z5.add (phi2 m) (Z5.scale (sign (m - i)) (phiInv2 (m - 2 * i))) := by
  have h1 := phi2_add_sign_phiInv2 (m - i)
  have h2 : Z5.mul (phi2 (m - i)) (phi2 i) = Z5.scale 2 (phi2 m) := by
    have h := mul_phi2_phi2 (m - i) i
    have hi : m - i + i = m := by omega
    rw [hi] at h
    exact h
  have h3 : Z5.mul (phiInv2 (m - i)) (phi2 i) = Z5.scale 2 (phiInv2 (m - 2 * i)) := by
    have h := mul_phiInv2_add_phi2 (m - 2 * i) i
    have hi : m - 2 * i + i = m - i := by omega
    rw [hi] at h; exact h
  have hcomb : Z5.mul ⟨2 * L (m - i), 0⟩ (phi2 i) =
      Z5.scale 2 (Z5.add (phi2 m) (Z5.scale (sign (m - i)) (phiInv2 (m - 2 * i)))) := by
    rw [← h1, Z5.add_mul_right, Z5.mul_scale_left, h2, h3]
    simp only [Z5.add, Z5.scale]
    congr 1
    · rw [Int.mul_add, ← Int.mul_assoc (sign (m - i)) 2, Int.mul_comm (sign (m - i)) 2, Int.mul_assoc 2]
    · rw [Int.mul_add, ← Int.mul_assoc (sign (m - i)) 2, Int.mul_comm (sign (m - i)) 2, Int.mul_assoc 2]
  simp only [Z5.mul, Z5.scale, Z5.add, Int.mul_zero, Int.zero_mul, Int.add_zero] at hcomb ⊢
  injection hcomb with ha hb
  rw [Int.mul_assoc] at ha hb
  congr 1 <;> omega

/-- **Proposition 10 (Exact characterization of `M(L_m)` for odd `m ≥ 3`)**:
    For every odd `m ≥ 3` and every `i ≥ 1`,
    `L_m ∈ R_i ↔ (i is odd ∧ 2*i + 1 ≤ m) ∨ i = m`. -/
theorem proposition_10 {m i : Nat} (hm : 3 ≤ m) (hodd : m % 2 = 1) (hi : 1 ≤ i) :
    inRow (lucas m) i ↔ (i % 2 = 1 ∧ 2 * i + 1 ≤ m) ∨ i = m := by
  constructor
  · intro hIn
    by_cases him : i = m
    · exact Or.inr him
    · by_cases hgt : m < i
      · exfalso
        rcases hIn with ⟨k, hk1, _, hkHi⟩
        have h1 : Z5.Pos (Z5.sub (phi2 m) ⟨2 * L m, 0⟩) := phi2_odd_gt_2L m hodd
        have h2 : Z5.Pos (Z5.sub (phi2 2) ⟨2, 0⟩) := by
          simp only [phi2, L, F, lucas, fib, Z5.sub]; left; decide
        have h3 : Z5.Pos (Z5.sub (phi2 (m - 1)) ⟨2, 0⟩) := by
          rcases phi2_le (a := 2) (b := m - 1) (by omega) with heq | hpos
          · rw [← heq]; exact h2
          · have hsplit : Z5.sub (phi2 (m - 1)) ⟨2, 0⟩ =
                Z5.add (Z5.sub (phi2 (m - 1)) (phi2 2)) (Z5.sub (phi2 2) ⟨2, 0⟩) := by
              simp only [Z5.add, Z5.sub]; congr 1 <;> omega
            rw [hsplit]; exact Z5.pos_add hpos h2
        have hmp1 : Z5.Pos (Z5.sub (phi2 (m + 1)) ⟨2 * (L m + 1), 0⟩) := by
          have hstep : phi2 (m + 1) = Z5.add (phi2 m) (phi2 (m - 1)) := by
            have heq : m + 1 = (m - 1) + 2 := by omega
            have heq2 : m = (m - 1) + 1 := by omega
            rw [heq]; simp only [phi2, L_succ_succ, F_succ_succ, Z5.add]; rw [← heq2]
          have hsplit : Z5.sub (phi2 (m + 1)) ⟨2 * (L m + 1), 0⟩ =
              Z5.add (Z5.sub (phi2 m) ⟨2 * L m, 0⟩) (Z5.sub (phi2 (m - 1)) ⟨2, 0⟩) := by
            rw [hstep]; simp only [Z5.add, Z5.sub]; congr 1 <;> omega
          rw [hsplit]; exact Z5.pos_add h1 h3
        have hki_ge : Z5.Pos (Z5.sub (Z5.scale (k : Int) (phi2 i)) ⟨2 * (L m + 1), 0⟩) := by
          have hi_ge : Z5.Pos (Z5.sub (phi2 i) ⟨2 * (L m + 1), 0⟩) := by
            rcases phi2_le (a := m + 1) (b := i) (by omega) with heq | hpos
            · rw [← heq]; exact hmp1
            · have hsplit : Z5.sub (phi2 i) ⟨2 * (L m + 1), 0⟩ =
                  Z5.add (Z5.sub (phi2 i) (phi2 (m + 1))) (Z5.sub (phi2 (m + 1)) ⟨2 * (L m + 1), 0⟩) := by
                simp only [Z5.add, Z5.sub]; congr 1 <;> omega
              rw [hsplit]; exact Z5.pos_add hpos hmp1
          have hsplit : Z5.sub (Z5.scale (k : Int) (phi2 i)) ⟨2 * (L m + 1), 0⟩ =
              Z5.add (Z5.sub (phi2 i) ⟨2 * (L m + 1), 0⟩)
                     (Z5.scale ((k : Int) - 1) (phi2 i)) := by
            simp only [Z5.add, Z5.sub, Z5.scale]; congr 1
            · rw [Int.sub_mul, Int.one_mul]; omega
            · rw [Int.sub_mul, Int.one_mul]; omega
          rw [hsplit]
          have hLi : 0 ≤ L i := by have := L_pos i; omega
          have hFi : 0 ≤ F i := F_nonneg i
          exact Z5.pos_add_nonneg hi_ge
            (by simp only [Z5.scale, phi2]; exact Int.mul_nonneg (by omega) hLi)
            (by simp only [Z5.scale, phi2]; exact Int.mul_nonneg (by omega) hFi)
        have hneg : Z5.sub ⟨2 * ((lucas m : Int) + 1), 0⟩ (Z5.scale (k : Int) (phi2 i)) =
            Z5.neg (Z5.sub (Z5.scale (k : Int) (phi2 i)) ⟨2 * (L m + 1), 0⟩) := by
          simp only [Z5.sub, Z5.neg, L]; congr 1 <;> omega
        rw [hneg] at hkHi
        exact Z5.not_pos_neg hki_ge hkHi
      · have hlt : i < m := by omega
        have hLm_m : inRow (lucas m) m := lucas_in_row_self hm hodd
        have hleL : lucas (2 * i + 1) ≤ lucas m :=
          pairwise_intersection_lower_bound hi hlt hIn hLm_m
        have h2i1 : 2 * i + 1 ≤ m := by
          by_cases h : 2 * i + 1 ≤ m
          · exact h
          · exfalso
            have hltL : lucas m < lucas (2 * i + 1) := by
              have h1 := lucas_mono (a := m + 1) (b := 2 * i + 1) (by omega) (by omega)
              have h2 : lucas m < lucas (m + 1) := by
                have hm2 : m + 1 = (m - 1) + 2 := by omega
                have hm1 : m = (m - 1) + 1 := by omega
                rw [hm2]; simp only [lucas]; rw [← hm1]
                have := L_pos (m - 1); simp only [L] at this; omega
              omega
            omega
        by_cases hio : i % 2 = 1
        · exact Or.inl ⟨hio, h2i1⟩
        · exfalso
          rcases hIn with ⟨k, _, hkLo, hkHi⟩
          have hid := lucas_mul_phi2_identity (m := m) (i := i) (by omega)
          have hs_mi : sign (m - i) = -1 := by simp only [sign]; omega
          have hs_m : sign m = -1 := by simp only [sign]; omega
          rw [hs_mi] at hid
          have hrep := phi2_add_sign_phiInv2 m; rw [hs_m] at hrep
          have hLo_bound : Z5.Pos (Z5.sub ⟨2 * L m, 0⟩ (Z5.scale (L (m - i)) (phi2 i))) := by
            have heq : Z5.sub ⟨2 * L m, 0⟩ (Z5.scale (L (m - i)) (phi2 i)) =
                Z5.sub (phiInv2 (m - 2 * i)) (phiInv2 m) := by
              rw [hid]
              simp only [Z5.add, Z5.sub, Z5.scale, Int.neg_mul, Int.one_mul] at hrep ⊢
              injection hrep with ha hb; congr 1 <;> omega
            rw [heq]
            rcases phiInv2_le (a := m - 2 * i) (b := m) (by omega) with hbad | hpos
            · omega
            · exact hpos
          have hHi_bound : Z5.Pos (Z5.sub (Z5.scale (L (m - i) + 1) (phi2 i)) ⟨2 * (L m + 1), 0⟩) := by
            have heq : Z5.sub (Z5.scale (L (m - i) + 1) (phi2 i)) ⟨2 * (L m + 1), 0⟩ =
                Z5.add (Z5.add (Z5.sub (phi2 i) (phi2 2))
                               (Z5.sub (phiInv2 1) (phiInv2 (m - 2 * i))))
                       (Z5.add ⟨2, 0⟩ (phiInv2 m)) := by
              have hsc : Z5.scale (L (m - i) + 1) (phi2 i) =
                  Z5.add (Z5.scale (L (m - i)) (phi2 i)) (phi2 i) := by
                simp only [Z5.scale, Z5.add]; congr 1 <;> (rw [Int.add_mul, Int.one_mul])
              rw [hsc, hid]
              simp only [Z5.add, Z5.sub, Z5.scale, phi2, phiInv2, sign, L, F, lucas, fib,
                         Int.neg_mul, Int.one_mul] at hrep ⊢
              injection hrep with ha hb; congr 1 <;> omega
            rw [heq]
            have hbase : Z5.Pos (Z5.add ⟨2, 0⟩ (phiInv2 m)) :=
              Z5.pos_add ((Z5.pos_ofInt_iff 2).mpr (by omega)) (pos_phiInv2 m)
            have hpart1 : Z5.sub (phi2 i) (phi2 2) = ⟨0, 0⟩ ∨ Z5.Pos (Z5.sub (phi2 i) (phi2 2)) := by
              rcases phi2_le (a := 2) (b := i) (by omega) with heq2 | hpos
              · left; rw [← heq2]; simp only [Z5.sub]; congr 1 <;> omega
              · right; exact hpos
            have hpart2 : Z5.sub (phiInv2 1) (phiInv2 (m - 2 * i)) = ⟨0, 0⟩ ∨
                Z5.Pos (Z5.sub (phiInv2 1) (phiInv2 (m - 2 * i))) := by
              rcases phiInv2_le (a := 1) (b := m - 2 * i) (by omega) with heq1 | hpos
              · left; rw [← heq1]; simp only [Z5.sub]; congr 1 <;> omega
              · right; exact hpos
            rcases hpart1 with h1 | h1 <;> rcases hpart2 with h2 | h2
            · rw [h1, h2]
              have hz : Z5.add (Z5.add ⟨0, 0⟩ ⟨0, 0⟩) (Z5.add ⟨2, 0⟩ (phiInv2 m)) =
                  Z5.add ⟨2, 0⟩ (phiInv2 m) := by simp only [Z5.add]; congr 1 <;> omega
              rw [hz]; exact hbase
            · rw [h1, Z5.zero_add]; exact Z5.pos_add h2 hbase
            · rw [h2, Z5.add_zero]; exact Z5.pos_add h1 hbase
            · exact Z5.pos_add (Z5.pos_add h1 h2) hbase
          have hLi_nn : 0 ≤ L i := by have := L_pos i; omega
          have hFi_nn : 0 ≤ F i := F_nonneg i
          by_cases hk_le : (k : Int) ≤ L (m - i)
          · have hsum := Z5.pos_add hLo_bound hkLo
            have heq : Z5.add (Z5.sub ⟨2 * L m, 0⟩ (Z5.scale (L (m - i)) (phi2 i)))
                (Z5.sub (Z5.scale (k : Int) (phi2 i)) ⟨2 * (lucas m : Int), 0⟩) =
                Z5.scale ((k : Int) - L (m - i)) (phi2 i) := by
              simp only [Z5.add, Z5.sub, Z5.scale, L]; congr 1
              · rw [Int.sub_mul]; omega
              · rw [Int.sub_mul]; omega
            rw [heq] at hsum
            have h1 : ((k : Int) - L (m - i)) * L i ≤ 0 := by
              have t := Int.mul_nonneg (by omega : 0 ≤ L (m - i) - (k : Int)) hLi_nn
              rw [Int.sub_mul] at t ⊢; omega
            have h2 : ((k : Int) - L (m - i)) * F i ≤ 0 := by
              have t := Int.mul_nonneg (by omega : 0 ≤ L (m - i) - (k : Int)) hFi_nn
              rw [Int.sub_mul] at t ⊢; omega
            simp only [Z5.Pos, Z5.scale, phi2] at hsum
            rcases hsum with ⟨_, _, ha | hb⟩ | ⟨ha, _, _⟩ | ⟨_, hb, _⟩ <;> omega
          · have hsum := Z5.pos_add hHi_bound hkHi
            have heq : Z5.add (Z5.sub (Z5.scale (L (m - i) + 1) (phi2 i)) ⟨2 * (L m + 1), 0⟩)
                (Z5.sub ⟨2 * ((lucas m : Int) + 1), 0⟩ (Z5.scale (k : Int) (phi2 i))) =
                Z5.scale (L (m - i) + 1 - (k : Int)) (phi2 i) := by
              simp only [Z5.add, Z5.sub, Z5.scale, L]; congr 1
              · rw [Int.sub_mul]; omega
              · rw [Int.sub_mul]; omega
            rw [heq] at hsum
            have h1 : (L (m - i) + 1 - (k : Int)) * L i ≤ 0 := by
              have t := Int.mul_nonneg (by omega : 0 ≤ (k : Int) - (L (m - i) + 1)) hLi_nn
              rw [Int.sub_mul] at t ⊢; omega
            have h2 : (L (m - i) + 1 - (k : Int)) * F i ≤ 0 := by
              have t := Int.mul_nonneg (by omega : 0 ≤ (k : Int) - (L (m - i) + 1)) hFi_nn
              rw [Int.sub_mul] at t ⊢; omega
            simp only [Z5.Pos, Z5.scale, phi2] at hsum
            rcases hsum with ⟨_, _, ha | hb⟩ | ⟨ha, _, _⟩ | ⟨_, hb, _⟩ <;> omega
  · intro h
    rcases h with ⟨hio, h2i1⟩ | rfl
    · refine ⟨lucas (m - i), ?_, ?_, ?_⟩
      · have := L_pos (m - i); simp only [L] at this; omega
      · have hid := lucas_mul_phi2_identity (m := m) (i := i) (by omega)
        have hs_mi : sign (m - i) = 1 := by simp only [sign]; omega
        have hs_m : sign m = -1 := by simp only [sign]; omega
        rw [hs_mi] at hid
        have hrep := phi2_add_sign_phiInv2 m; rw [hs_m] at hrep
        have heq : Z5.sub (Z5.scale (lucas (m - i) : Int) (phi2 i)) ⟨2 * (lucas m : Int), 0⟩ =
            Z5.add (phiInv2 m) (phiInv2 (m - 2 * i)) := by
          have hLmi : (lucas (m - i) : Int) = L (m - i) := rfl
          rw [hLmi, hid]
          simp only [Z5.add, Z5.sub, Z5.scale, Int.neg_mul, Int.one_mul, L] at hrep ⊢
          injection hrep with ha hb; congr 1 <;> omega
        rw [heq]; exact Z5.pos_add (pos_phiInv2 m) (pos_phiInv2 (m - 2 * i))
      · have hid := lucas_mul_phi2_identity (m := m) (i := i) (by omega)
        have hs_mi : sign (m - i) = 1 := by simp only [sign]; omega
        have hs_m : sign m = -1 := by simp only [sign]; omega
        rw [hs_mi] at hid
        have hrep := phi2_add_sign_phiInv2 m; rw [hs_m] at hrep
        have heq : Z5.sub ⟨2 * ((lucas m : Int) + 1), 0⟩ (Z5.scale (lucas (m - i) : Int) (phi2 i)) =
            Z5.add (Z5.add (Z5.sub (phiInv2 3) (phiInv2 m))
                           (Z5.sub (phiInv2 1) (phiInv2 (m - 2 * i))))
                   (Z5.sub ⟨2, 0⟩ (Z5.add (phiInv2 3) (phiInv2 1))) := by
          have hLmi : (lucas (m - i) : Int) = L (m - i) := rfl
          rw [hLmi, hid]
          simp only [Z5.add, Z5.sub, Z5.scale, Int.neg_mul, Int.one_mul, L] at hrep ⊢
          injection hrep with ha hb; congr 1 <;> omega
        rw [heq]
        have hbase : Z5.Pos (Z5.sub ⟨2, 0⟩ (Z5.add (phiInv2 3) (phiInv2 1))) := by
          simp only [phiInv2, sign, L, F, lucas, fib, Z5.add, Z5.sub]; right; left; decide
        have hpart1 : Z5.sub (phiInv2 3) (phiInv2 m) = ⟨0, 0⟩ ∨
            Z5.Pos (Z5.sub (phiInv2 3) (phiInv2 m)) := by
          rcases phiInv2_le (a := 3) (b := m) hm with heq3 | hpos
          · left; rw [← heq3]; simp only [Z5.sub]; congr 1 <;> omega
          · right; exact hpos
        have hpart2 : Z5.sub (phiInv2 1) (phiInv2 (m - 2 * i)) = ⟨0, 0⟩ ∨
            Z5.Pos (Z5.sub (phiInv2 1) (phiInv2 (m - 2 * i))) := by
          rcases phiInv2_le (a := 1) (b := m - 2 * i) (by omega) with heq1 | hpos
          · left; rw [← heq1]; simp only [Z5.sub]; congr 1 <;> omega
          · right; exact hpos
        rcases hpart1 with h1 | h1 <;> rcases hpart2 with h2 | h2
        · rw [h1, h2]
          have hz : Z5.add (Z5.add ⟨0, 0⟩ ⟨0, 0⟩) (Z5.sub ⟨2, 0⟩ (Z5.add (phiInv2 3) (phiInv2 1))) =
              Z5.sub ⟨2, 0⟩ (Z5.add (phiInv2 3) (phiInv2 1)) := by simp only [Z5.add]; congr 1 <;> omega
          rw [hz]; exact hbase
        · rw [h1, Z5.zero_add]; exact Z5.pos_add h2 hbase
        · rw [h2, Z5.add_zero]; exact Z5.pos_add h1 hbase
        · exact Z5.pos_add (Z5.pos_add h1 h2) hbase
    · exact lucas_in_row_self hm hodd

/-! ## Section 8: Main Theorem — Proof of Ashburn's Conjecture 15 -/

theorem row_index_gap_bound {N v : Nat} {f : Nat → Nat}
    (hpos : ∀ r, r < v → 1 ≤ f r)
    (hmem : ∀ r, r < v → inRow N (f r))
    (hinc : ∀ r₁ r₂, r₁ < r₂ → r₂ < v → f r₁ < f r₂) :
    ∀ r, r < v → 2 * r + 1 ≤ f r := by
  intro r
  induction r with
  | zero => intro h0; have := hpos 0 h0; omega
  | succ k ih =>
    intro hk1
    have hprev := ih (by omega)
    have hlt := hinc k (k + 1) (by omega) hk1
    have hne : f (k + 1) ≠ f k + 1 := by
      intro heq
      have hdisj := consecutive_rows_disjoint (N := N) (m := f k) (hpos k (by omega))
      apply hdisj
      refine ⟨hmem k (by omega), ?_⟩
      rw [← heq]; exact hmem (k + 1) hk1
    omega

theorem conjecture_15_lower_bound {N v : Nat} (hv : 2 ≤ v)
    (f : Nat → Nat)
    (hpos : ∀ r, r < v → 1 ≤ f r)
    (hmem : ∀ r, r < v → inRow N (f r))
    (hinc : ∀ r₁ r₂, r₁ < r₂ → r₂ < v → f r₁ < f r₂) :
    lucas (4 * v - 5) ≤ N := by
  have hgap := row_index_gap_bound hpos hmem hinc (v - 2) (by omega)
  have hlt := hinc (v - 2) (v - 1) (by omega) (by omega)
  have hpair := pairwise_intersection_lower_bound (N := N)
    (hpos (v - 2) (by omega)) hlt (hmem (v - 2) (by omega)) (hmem (v - 1) (by omega))
  have hmono : lucas (4 * v - 5) ≤ lucas (2 * f (v - 2) + 1) :=
    lucas_mono (by omega) (by omega)
  exact Nat.le_trans hmono hpair

def lucasRows (v r : Nat) : Nat :=
  if r + 1 < v then 2 * r + 1 else 4 * v - 5

/-- **Main Theorem (Ashburn's Conjecture 15, arXiv:2610.05776v1)**:
    For every integer `v ≥ 2`, `N = L_{4v - 5}` appears in **exactly** `v` rows
    of the Kimberling array `floor(k * phi^n)` (namely `{1, 3, ..., 2v - 3, 4v - 5}`),
    and every positive integer appearing in at least `v` rows satisfies `N ≥ L_{4v - 5}`. -/
theorem ashburn_conjecture_15 (v : Nat) (hv : 2 ≤ v) :
    (∀ r₁ r₂, r₁ < r₂ → r₂ < v → lucasRows v r₁ < lucasRows v r₂) ∧
    (∀ r, r < v → 1 ≤ lucasRows v r ∧ inRow (lucas (4 * v - 5)) (lucasRows v r)) ∧
    (∀ i, 1 ≤ i → inRow (lucas (4 * v - 5)) i → ∃ r, r < v ∧ lucasRows v r = i) ∧
    (∀ N, ∀ f : Nat → Nat,
      (∀ r, r < v → 1 ≤ f r) →
      (∀ r, r < v → inRow N (f r)) →
      (∀ r₁ r₂, r₁ < r₂ → r₂ < v → f r₁ < f r₂) →
      lucas (4 * v - 5) ≤ N) := by
  have hm3 : 3 ≤ 4 * v - 5 := by omega
  have hmodd : (4 * v - 5) % 2 = 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r₁ r₂ h12 h2v
    simp only [lucasRows]; split <;> split <;> omega
  · intro r hrv
    simp only [lucasRows]
    split
    · refine ⟨by omega, ?_⟩
      exact (proposition_10 hm3 hmodd (by omega)).mpr (Or.inl ⟨by omega, by omega⟩)
    · refine ⟨by omega, ?_⟩
      exact (proposition_10 hm3 hmodd (by omega)).mpr (Or.inr rfl)
  · intro i hi hIn
    have hchar := (proposition_10 hm3 hmodd hi).mp hIn
    rcases hchar with ⟨hio, h2i1⟩ | rfl
    · refine ⟨(i - 1) / 2, by omega, ?_⟩
      simp only [lucasRows]
      have hlt : (i - 1) / 2 + 1 < v := by omega
      simp [hlt]; omega
    · refine ⟨v - 1, by omega, ?_⟩
      simp only [lucasRows]
      have hge : ¬ (v - 1 + 1 < v) := by omega
      simp [hge]
  · intro N f hpos hmem hinc
    exact conjecture_15_lower_bound hv f hpos hmem hinc

end KimberlingLucasMinimality

#print axioms KimberlingLucasMinimality.consecutive_rows_disjoint
#print axioms KimberlingLucasMinimality.pairwise_intersection_lower_bound
#print axioms KimberlingLucasMinimality.proposition_10
#print axioms KimberlingLucasMinimality.conjecture_15_lower_bound
#print axioms KimberlingLucasMinimality.ashburn_conjecture_15
