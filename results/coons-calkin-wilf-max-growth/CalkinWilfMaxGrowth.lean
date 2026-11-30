/-
  Formal Solution to Calkin-Wilf Open Problem CW2 & Coons's Limit-Inferior Question
  Source: Michael Coons, "The Calkin-Wilf problems on l-ary partition functions",
          arXiv:2611.08109v1 (November 5, 2026), Sections 1 and 3.
  Author: Rajath Gadagkar <rajathgadagkar@gmail.com>

  Pure Lean 4 core (zero Mathlib, zero sorry, zero native_decide).
  Proves for ALL integer bases l >= 2:
    1. Monotonicity: k1 <= k2 -> b_{k1, l}(n) <= b_{k2, l}(n).
    2. Exact linear threshold: b_{l^2 - 1, l}(n) = n / l + 1.
    3. Exact finite-interval maximum for k = l^2 - 2:
         forall m n, n < l^(m + 1) -> b_{l^2 - 2, l}(n) <= A_l(m),
       where A_l(0) = 1, A_l(1) = l, A_l(m + 2) = (l - 1) * (A_l(m + 1) + A_l(m)).
    4. Exact attainment for all m >= 0:
         l * qMax_l(m) < l^(m + 1) /\ b_{l^2 - 2, l}(l * qMax_l(m)) = A_l(m).
    5. Strict exponential sublinearity (affirmative resolution of CW2):
         forall k <= l^2 - 2, forall m n, n < l^(m + 1) ->
           (l + 1)^m * b_{k, l}(n) <= 2 * (l^2 + l - 1)^m,
       with l^2 + l - 1 < l * (l + 1).
    6. Refutation of Coons's strict liminf monotonicity question:
         forall k, l - 1 <= k -> k <= 2 * l - 2 -> forall m, b_{k, l}(l^m - 1) = 1.
-/

namespace CalkinWilfMaxGrowth

/-! ## Section 1: Range Sums -/

def sumRange (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumRange f a m + f (a + m)

theorem sumRange_congr {f g : Nat → Nat} {a len : Nat}
    (h : ∀ i, i < len → f (a + i) = g (a + i)) :
    sumRange f a len = sumRange g a len := by
  induction len with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumRange_le {f g : Nat → Nat} {a len : Nat}
    (h : ∀ i, i < len → f (a + i) ≤ g (a + i)) :
    sumRange f a len ≤ sumRange g a len := by
  induction len with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m))

theorem sumRange_const (c a len : Nat) :
    sumRange (fun _ => c) a len = len * c := by
  induction len with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, ih, Nat.succ_mul]

theorem sumRange_zero_fn {f : Nat → Nat} {a len : Nat}
    (h : ∀ i, i < len → f (a + i) = 0) :
    sumRange f a len = 0 := by
  induction len with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumRange_add (f : Nat → Nat) (a m n : Nat) :
    sumRange f a (m + n) = sumRange f a m + sumRange f (a + m) n := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [← Nat.add_assoc, sumRange, ih, sumRange, Nat.add_assoc, Nat.add_assoc]

theorem sumRange_split {f : Nat → Nat} {a len m n : Nat} (h : len = m + n) :
    sumRange f a len = sumRange f a m + sumRange f (a + m) n := by
  rw [h, sumRange_add]

theorem sumRange_one (f : Nat → Nat) (a : Nat) :
    sumRange f a 1 = f a := by
  simp [sumRange]

theorem sumRange_filter_ge (f : Nat → Nat) (lo hi : Nat) (h : lo ≤ hi) :
    sumRange (fun j => if lo ≤ j then f j else 0) 0 hi = sumRange f lo (hi - lo) := by
  have hsplit : hi = lo + (hi - lo) := by omega
  conv => lhs; rw [hsplit]
  rw [sumRange_add, Nat.zero_add]
  have hzero : sumRange (fun j => if lo ≤ j then f j else 0) 0 lo = 0 := by
    apply sumRange_zero_fn
    intro i hi'
    have hnot : ¬ (lo ≤ 0 + i) := by omega
    simp only [hnot, ↓reduceIte]
  rw [hzero, Nat.zero_add]
  apply sumRange_congr
  intro i _
  have hge : lo ≤ lo + i := by omega
  simp only [hge, ↓reduceIte]

/-! ## Section 2: Definition of b_{k, l}(n) and Basic Properties -/

def sumUpToDep {n : Nat} (f : (j : Nat) → j < n → Nat) : (m : Nat) → m ≤ n → Nat
  | 0, _ => 0
  | m + 1, hm =>
    sumUpToDep f m (Nat.le_of_succ_le hm) + f m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)

theorem sumUpToDep_eq_sumRange {n : Nat} (f : (j : Nat) → j < n → Nat) (g : Nat → Nat)
    (hfg : ∀ j (hj : j < n), f j hj = g j) :
    ∀ (m : Nat) (hm : m ≤ n), sumUpToDep f m hm = sumRange g 0 m
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [sumUpToDep, sumRange, Nat.zero_add]
    rw [sumUpToDep_eq_sumRange f g hfg m (Nat.le_of_succ_le hm), hfg m _]

def b (k l : Nat) (hl : l ≥ 2) (n : Nat) : Nat :=
  if hn : n = 0 then 1
  else
    sumUpToDep (n := n)
      (fun j _hj => if n ≤ j * l + k then b k l hl j else 0)
      (n / l + 1)
      (by
        have hlt : n / l < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
        omega)
termination_by n

theorem b_zero (k l : Nat) (hl : l ≥ 2) : b k l hl 0 = 1 := by
  unfold b
  simp only [↓reduceDIte]

theorem b_pos (k l : Nat) (hl : l ≥ 2) (n : Nat) (hn : n > 0) :
    b k l hl n = sumRange (fun j => if n ≤ j * l + k then b k l hl j else 0) 0 (n / l + 1) := by
  conv => lhs; unfold b
  have hne : n ≠ 0 := by omega
  simp only [hne, ↓reduceDIte]
  exact sumUpToDep_eq_sumRange
    (fun j _hj => if n ≤ j * l + k then b k l hl j else 0)
    (fun j => if n ≤ j * l + k then b k l hl j else 0)
    (fun _ _ => rfl) (n / l + 1) _

theorem b_mono_k (l : Nat) (hl : l ≥ 2) {k1 k2 : Nat} (hk : k1 ≤ k2) (n : Nat) :
    b k1 l hl n ≤ b k2 l hl n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [b_zero, b_zero]
      exact Nat.le_refl 1
    | succ n' =>
      rw [b_pos k1 l hl (n' + 1) (Nat.succ_pos n'), b_pos k2 l hl (n' + 1) (Nat.succ_pos n')]
      apply sumRange_le
      intro i hi
      simp only [Nat.zero_add]
      have hlt : i < n' + 1 := by
        have hdiv : (n' + 1) / l < n' + 1 := Nat.div_lt_self (Nat.succ_pos n') (by omega)
        omega
      by_cases h1 : n' + 1 ≤ i * l + k1
      · have h2 : n' + 1 ≤ i * l + k2 := by omega
        simp only [h1, h2, ↓reduceIte]
        exact ih i hlt
      · simp only [h1, ↓reduceIte]
        exact Nat.zero_le _

/-! ## Section 3: Exact Linear Formula at k = l^2 - 1 -/

theorem b_linear_at_l2_minus_1 (l : Nat) (hl : l ≥ 2) (n : Nat) :
    b (l * l - 1) l hl n = n / l + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [b_zero]
      simp
    | succ n' =>
      have hm : n' + 1 > 0 := Nat.succ_pos n'
      rw [b_pos (l * l - 1) l hl (n' + 1) hm]
      have hdiv_lt : (n' + 1) / l < n' + 1 := Nat.div_lt_self hm (by omega)
      have hcond : ∀ j, j < (n' + 1) / l + 1 →
          (if n' + 1 ≤ j * l + (l * l - 1) then b (l * l - 1) l hl j else 0) =
          (if (n' + 1) / l + 1 - l ≤ j then j / l + 1 else 0) := by
        intro j hj
        have hj_lt : j < n' + 1 := by omega
        have hq : n' + 1 = l * ((n' + 1) / l) + (n' + 1) % l := (Nat.div_add_mod (n' + 1) l).symm
        have hmod : (n' + 1) % l < l := Nat.mod_lt (n' + 1) (by omega)
        have hl2 : l * l ≥ 4 := by
          have : l * l ≥ 2 * 2 := Nat.mul_le_mul hl hl
          omega
        by_cases hc : (n' + 1) / l + 1 - l ≤ j
        · have hle : n' + 1 ≤ j * l + (l * l - 1) := by
            have h1 : (n' + 1) / l + 1 ≤ j + l := by omega
            have h2 : ((n' + 1) / l + 1) * l ≤ (j + l) * l := Nat.mul_le_mul_right l h1
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm ((n' + 1) / l) l] at h2
            omega
          simp only [hc, hle, ↓reduceIte]
          exact ih j hj_lt
        · have hnot : ¬ (n' + 1 ≤ j * l + (l * l - 1)) := by
            have h1 : j + l ≤ (n' + 1) / l := by omega
            have h2 : (j + l) * l ≤ ((n' + 1) / l) * l := Nat.mul_le_mul_right l h1
            rw [Nat.add_mul, Nat.mul_comm ((n' + 1) / l) l] at h2
            omega
          simp only [hc, hnot, ↓reduceIte]
      rw [sumRange_congr (fun i hi => by simp only [Nat.zero_add]; exact hcond i hi)]
      have hlo_le : (n' + 1) / l + 1 - l ≤ (n' + 1) / l + 1 := Nat.sub_le _ _
      rw [sumRange_filter_ge (fun j => j / l + 1) ((n' + 1) / l + 1 - l) ((n' + 1) / l + 1) hlo_le]
      by_cases hq_lt : (n' + 1) / l < l
      · have hlo0 : (n' + 1) / l + 1 - l = 0 := by omega
        rw [hlo0, Nat.sub_zero]
        have h1 : sumRange (fun j => j / l + 1) 0 ((n' + 1) / l + 1) =
            sumRange (fun _ => 1) 0 ((n' + 1) / l + 1) := by
          apply sumRange_congr
          intro i hi
          have hdiv0 : (0 + i) / l = 0 := Nat.div_eq_of_lt (by omega)
          rw [hdiv0]
        rw [h1, sumRange_const, Nat.mul_one]
      · have hlen : (n' + 1) / l + 1 - ((n' + 1) / l + 1 - l) = l := by omega
        rw [hlen]
        have hq_eq : (n' + 1) / l = l * (((n' + 1) / l) / l) + ((n' + 1) / l) % l :=
          (Nat.div_add_mod ((n' + 1) / l) l).symm
        have hv_lt : ((n' + 1) / l) % l < l := Nat.mod_lt ((n' + 1) / l) (by omega)
        have hu_pos : ((n' + 1) / l) / l ≥ 1 := by
          have : l * 1 ≤ (n' + 1) / l := by omega
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact this)
        have hsplit : l = (l - 1 - ((n' + 1) / l) % l) + (((n' + 1) / l) % l + 1) := by omega
        rw [sumRange_split hsplit]
        have hpart1 : sumRange (fun j => j / l + 1) ((n' + 1) / l + 1 - l) (l - 1 - ((n' + 1) / l) % l) =
            (l - 1 - ((n' + 1) / l) % l) * (((n' + 1) / l) / l) := by
          rw [← sumRange_const (((n' + 1) / l) / l) ((n' + 1) / l + 1 - l) (l - 1 - ((n' + 1) / l) % l)]
          apply sumRange_congr
          intro i hi
          have hj_eq : (n' + 1) / l + 1 - l + i = l * (((n' + 1) / l) / l - 1) + (((n' + 1) / l) % l + 1 + i) := by
            have hmul : l * (((n' + 1) / l) / l) = l * (((n' + 1) / l) / l - 1) + l := by
              have : ((n' + 1) / l) / l = (((n' + 1) / l) / l - 1) + 1 := by omega
              conv => lhs; rw [this, Nat.mul_add, Nat.mul_one]
            omega
          have hrem : ((n' + 1) / l) % l + 1 + i < l := by omega
          rw [hj_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem, Nat.add_zero]
          omega
        have hstart2 : (n' + 1) / l + 1 - l + (l - 1 - ((n' + 1) / l) % l) = l * (((n' + 1) / l) / l) := by omega
        rw [hpart1, hstart2]
        have hpart2 : sumRange (fun j => j / l + 1) (l * (((n' + 1) / l) / l)) (((n' + 1) / l) % l + 1) =
            (((n' + 1) / l) % l + 1) * (((n' + 1) / l) / l + 1) := by
          rw [← sumRange_const (((n' + 1) / l) / l + 1) (l * (((n' + 1) / l) / l)) (((n' + 1) / l) % l + 1)]
          apply sumRange_congr
          intro i hi
          have hrem : i < l := by omega
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem, Nat.add_zero]
        rw [hpart2]
        rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul]
        have hsum_coeff : l - 1 - ((n' + 1) / l) % l + (((n' + 1) / l) % l + 1) = l := by omega
        rw [hsum_coeff]
        omega

/-! ## Section 4: Block Constancy and Exact Transitions for k = l^2 - 2 -/

def xVal (l : Nat) (hl : l ≥ 2) (q : Nat) : Nat :=
  b (l * l - 2) l hl (l * q)

def yVal (l : Nat) (hl : l ≥ 2) (q : Nat) : Nat :=
  b (l * l - 2) l hl (l * q + (l - 1))

theorem b_l2m2_lt_sum (l : Nat) (hl : l ≥ 2) (q r : Nat) (hr : r ≤ l - 2) :
    b (l * l - 2) l hl (l * q + r) =
      sumRange (b (l * l - 2) l hl) (q + 1 - l) (q + 1 - (q + 1 - l)) := by
  by_cases hn : l * q + r = 0
  · have hq0 : q = 0 := by
      cases q with
      | zero => rfl
      | succ q' =>
        have : l * (q' + 1) ≥ 2 := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        omega
    have hr0 : r = 0 := by omega
    rw [hq0, hr0, Nat.mul_zero, Nat.zero_add, b_zero]
    have hsub : 0 + 1 - l = 0 := by omega
    rw [hsub, Nat.sub_zero, sumRange_one, b_zero]
  · have hpos : l * q + r > 0 := by omega
    rw [b_pos (l * l - 2) l hl (l * q + r) hpos]
    have hdiv : (l * q + r) / l = q := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hdiv]
    have hl2 : l * l ≥ 4 := by
      have : l * l ≥ 2 * 2 := Nat.mul_le_mul hl hl
      omega
    have hcongr :
        sumRange (fun j => if l * q + r ≤ j * l + (l * l - 2) then b (l * l - 2) l hl j else 0)
          0 (q + 1) =
        sumRange (fun j => if q + 1 - l ≤ j then b (l * l - 2) l hl j else 0) 0 (q + 1) := by
      apply sumRange_congr
      intro i _
      simp only [Nat.zero_add]
      by_cases hc : q + 1 - l ≤ i
      · have hle : l * q + r ≤ i * l + (l * l - 2) := by
          have h1 : q + 1 ≤ i + l := by omega
          have h2 : (q + 1) * l ≤ (i + l) * l := Nat.mul_le_mul_right l h1
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm q l] at h2
          omega
        simp only [hc, hle, ↓reduceIte]
      · have hnot : ¬ (l * q + r ≤ i * l + (l * l - 2)) := by
          have h1 : i + l ≤ q := by omega
          have h2 : (i + l) * l ≤ q * l := Nat.mul_le_mul_right l h1
          rw [Nat.add_mul, Nat.mul_comm q l] at h2
          omega
        simp only [hc, hnot, ↓reduceIte]
    rw [hcongr]
    exact sumRange_filter_ge _ (q + 1 - l) (q + 1) (by omega)

theorem block_const (l : Nat) (hl : l ≥ 2) (q r : Nat) (hr : r ≤ l - 2) :
    b (l * l - 2) l hl (l * q + r) = xVal l hl q := by
  unfold xVal
  rw [b_l2m2_lt_sum l hl q r hr]
  have h0 := b_l2m2_lt_sum l hl q 0 (by omega)
  rw [Nat.add_zero] at h0
  rw [h0]

theorem xVal_eq_sum (l : Nat) (hl : l ≥ 2) (q : Nat) :
    xVal l hl q = sumRange (b (l * l - 2) l hl) (q + 1 - l) (q + 1 - (q + 1 - l)) := by
  unfold xVal
  have h := b_l2m2_lt_sum l hl q 0 (by omega)
  rw [Nat.add_zero] at h
  exact h

theorem yVal_eq_sum (l : Nat) (hl : l ≥ 2) (q : Nat) :
    yVal l hl q = sumRange (b (l * l - 2) l hl) (q + 2 - l) (q + 1 - (q + 2 - l)) := by
  unfold yVal
  have hpos : l * q + (l - 1) > 0 := by omega
  rw [b_pos (l * l - 2) l hl (l * q + (l - 1)) hpos]
  have hdiv : (l * q + (l - 1)) / l = q := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  rw [hdiv]
  have hl2 : l * l ≥ 4 := by
    have : l * l ≥ 2 * 2 := Nat.mul_le_mul hl hl
    omega
  have hcongr :
      sumRange (fun j => if l * q + (l - 1) ≤ j * l + (l * l - 2) then b (l * l - 2) l hl j else 0)
        0 (q + 1) =
      sumRange (fun j => if q + 2 - l ≤ j then b (l * l - 2) l hl j else 0) 0 (q + 1) := by
    apply sumRange_congr
    intro i _
    simp only [Nat.zero_add]
    by_cases hc : q + 2 - l ≤ i
    · have hle : l * q + (l - 1) ≤ i * l + (l * l - 2) := by
        have h1 : q + 2 ≤ i + l := by omega
        have h2 : (q + 2) * l ≤ (i + l) * l := Nat.mul_le_mul_right l h1
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm q l] at h2
        omega
      simp only [hc, hle, ↓reduceIte]
    · have hnot : ¬ (l * q + (l - 1) ≤ i * l + (l * l - 2)) := by
        have h1 : i + l ≤ q + 1 := by omega
        have h2 : (i + l) * l ≤ (q + 1) * l := Nat.mul_le_mul_right l h1
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm q l] at h2
        omega
      simp only [hc, hnot, ↓reduceIte]
  rw [hcongr]
  exact sumRange_filter_ge _ (q + 2 - l) (q + 1) (by omega)

theorem xVal_zero (l : Nat) (hl : l ≥ 2) : xVal l hl 0 = 1 := by
  unfold xVal
  rw [Nat.mul_zero, b_zero]

theorem yVal_zero (l : Nat) (hl : l ≥ 2) : yVal l hl 0 = 1 := by
  rw [yVal_eq_sum]
  have h1 : 0 + 2 - l = 0 := by omega
  rw [h1, Nat.sub_zero, sumRange_one, b_zero]

theorem b_lt_l (l : Nat) (hl : l ≥ 2) (j : Nat) (hj : j < l) :
    b (l * l - 2) l hl j = 1 := by
  by_cases hlast : j = l - 1
  · rw [hlast]
    have h := yVal_zero l hl
    unfold yVal at h
    rw [Nat.mul_zero, Nat.zero_add] at h
    exact h
  · have h := block_const l hl 0 j (by omega)
    rw [Nat.mul_zero, Nat.zero_add, xVal_zero] at h
    exact h

theorem xVal_small (l : Nat) (hl : l ≥ 2) (r : Nat) (hr : r < l) :
    xVal l hl r = r + 1 := by
  rw [xVal_eq_sum]
  have h1 : r + 1 - l = 0 := by omega
  rw [h1, Nat.sub_zero]
  have h2 : sumRange (b (l * l - 2) l hl) 0 (r + 1) = sumRange (fun _ => 1) 0 (r + 1) := by
    apply sumRange_congr
    intro i hi
    rw [Nat.zero_add]
    exact b_lt_l l hl i (by omega)
  rw [h2, sumRange_const, Nat.mul_one]

theorem yVal_small_lt (l : Nat) (hl : l ≥ 2) (r : Nat) (hr : r ≤ l - 2) :
    yVal l hl r = r + 1 := by
  rw [yVal_eq_sum]
  have h1 : r + 2 - l = 0 := by omega
  rw [h1, Nat.sub_zero]
  have h2 : sumRange (b (l * l - 2) l hl) 0 (r + 1) = sumRange (fun _ => 1) 0 (r + 1) := by
    apply sumRange_congr
    intro i hi
    rw [Nat.zero_add]
    exact b_lt_l l hl i (by omega)
  rw [h2, sumRange_const, Nat.mul_one]

theorem yVal_small_last (l : Nat) (hl : l ≥ 2) :
    yVal l hl (l - 1) = l - 1 := by
  rw [yVal_eq_sum]
  have h1 : l - 1 + 2 - l = 1 := by omega
  have h2 : l - 1 + 1 - 1 = l - 1 := by omega
  rw [h1, h2]
  have h3 : sumRange (b (l * l - 2) l hl) 1 (l - 1) = sumRange (fun _ => 1) 1 (l - 1) := by
    apply sumRange_congr
    intro i hi
    exact b_lt_l l hl (1 + i) (by omega)
  rw [h3, sumRange_const, Nat.mul_one]

/-! ### Exact Block Transition Identities -/

theorem xVal_step_lt (l : Nat) (hl : l ≥ 2) (q r : Nat) (hr : r ≤ l - 2) :
    xVal l hl (l * (q + 1) + r) =
      (r + 1) * xVal l hl (q + 1) + (l - 2 - r) * xVal l hl q + yVal l hl q := by
  rw [xVal_eq_sum]
  have hmul : l * (q + 1) = l * q + l := by rw [Nat.mul_add, Nat.mul_one]
  have hstart : l * (q + 1) + r + 1 - l = l * q + r + 1 := by omega
  have hlen : l * (q + 1) + r + 1 - (l * (q + 1) + r + 1 - l) = l := by omega
  rw [hlen, hstart]
  have hsplit : l = ((l - 2 - r) + 1) + (r + 1) := by omega
  rw [sumRange_split hsplit, sumRange_add]
  have h1 : sumRange (b (l * l - 2) l hl) (l * q + r + 1) (l - 2 - r) =
      (l - 2 - r) * xVal l hl q := by
    rw [← sumRange_const (xVal l hl q) (l * q + r + 1) (l - 2 - r)]
    apply sumRange_congr
    intro i hi
    have hidx : l * q + r + 1 + i = l * q + (r + 1 + i) := by omega
    rw [hidx]
    exact block_const l hl q (r + 1 + i) (by omega)
  have h2 : sumRange (b (l * l - 2) l hl) (l * q + r + 1 + (l - 2 - r)) 1 = yVal l hl q := by
    rw [sumRange_one]
    have hidx : l * q + r + 1 + (l - 2 - r) = l * q + (l - 1) := by omega
    rw [hidx]
    rfl
  have h3 : sumRange (b (l * l - 2) l hl) (l * q + r + 1 + ((l - 2 - r) + 1)) (r + 1) =
      (r + 1) * xVal l hl (q + 1) := by
    rw [← sumRange_const (xVal l hl (q + 1)) (l * q + r + 1 + ((l - 2 - r) + 1)) (r + 1)]
    apply sumRange_congr
    intro i hi
    have hidx : l * q + r + 1 + ((l - 2 - r) + 1) + i = l * (q + 1) + i := by omega
    rw [hidx]
    exact block_const l hl (q + 1) i (by omega)
  rw [h1, h2, h3]
  omega

theorem xVal_step_last (l : Nat) (hl : l ≥ 2) (q : Nat) :
    xVal l hl (l * q + (l - 1)) = (l - 1) * xVal l hl q + yVal l hl q := by
  rw [xVal_eq_sum]
  have hstart : l * q + (l - 1) + 1 - l = l * q := by omega
  have hlen : l * q + (l - 1) + 1 - (l * q + (l - 1) + 1 - l) = l := by omega
  rw [hlen, hstart]
  have hsplit : l = (l - 1) + 1 := by omega
  rw [sumRange_split hsplit, sumRange_one]
  have h1 : sumRange (b (l * l - 2) l hl) (l * q) (l - 1) = (l - 1) * xVal l hl q := by
    rw [← sumRange_const (xVal l hl q) (l * q) (l - 1)]
    apply sumRange_congr
    intro i hi
    exact block_const l hl q i (by omega)
  rw [h1]
  rfl

theorem yVal_step_lt (l : Nat) (hl : l ≥ 2) (q r : Nat) (hr : r + 3 ≤ l) :
    yVal l hl (l * (q + 1) + r) =
      (r + 1) * xVal l hl (q + 1) + (l - 3 - r) * xVal l hl q + yVal l hl q := by
  rw [yVal_eq_sum]
  have hmul : l * (q + 1) = l * q + l := by rw [Nat.mul_add, Nat.mul_one]
  have hstart : l * (q + 1) + r + 2 - l = l * q + r + 2 := by omega
  have hlen : l * (q + 1) + r + 1 - (l * (q + 1) + r + 2 - l) = l - 1 := by omega
  rw [hlen, hstart]
  have hsplit : l - 1 = ((l - 3 - r) + 1) + (r + 1) := by omega
  conv => lhs; rw [hsplit]
  rw [sumRange_add, sumRange_add]
  have h1 : sumRange (b (l * l - 2) l hl) (l * q + r + 2) (l - 3 - r) =
      (l - 3 - r) * xVal l hl q := by
    rw [← sumRange_const (xVal l hl q) (l * q + r + 2) (l - 3 - r)]
    apply sumRange_congr
    intro i hi
    have hidx : l * q + r + 2 + i = l * q + (r + 2 + i) := by omega
    rw [hidx]
    exact block_const l hl q (r + 2 + i) (by omega)
  have h2 : sumRange (b (l * l - 2) l hl) (l * q + r + 2 + (l - 3 - r)) 1 = yVal l hl q := by
    rw [sumRange_one]
    have hidx : l * q + r + 2 + (l - 3 - r) = l * q + (l - 1) := by omega
    rw [hidx]
    rfl
  have h3 : sumRange (b (l * l - 2) l hl) (l * q + r + 2 + ((l - 3 - r) + 1)) (r + 1) =
      (r + 1) * xVal l hl (q + 1) := by
    rw [← sumRange_const (xVal l hl (q + 1)) (l * q + r + 2 + ((l - 3 - r) + 1)) (r + 1)]
    apply sumRange_congr
    intro i hi
    have hidx : l * q + r + 2 + ((l - 3 - r) + 1) + i = l * (q + 1) + i := by omega
    rw [hidx]
    exact block_const l hl (q + 1) i (by omega)
  rw [h1, h2, h3]
  omega

theorem yVal_step_penult (l : Nat) (hl : l ≥ 2) (q : Nat) :
    yVal l hl (l * q + (l - 2)) = (l - 1) * xVal l hl q := by
  rw [yVal_eq_sum]
  have hstart : l * q + (l - 2) + 2 - l = l * q := by omega
  have hlen : l * q + (l - 2) + 1 - (l * q + (l - 2) + 2 - l) = l - 1 := by omega
  rw [hlen, hstart]
  rw [← sumRange_const (xVal l hl q) (l * q) (l - 1)]
  apply sumRange_congr
  intro i hi
  exact block_const l hl q i (by omega)

theorem yVal_step_last (l : Nat) (hl : l ≥ 2) (q : Nat) :
    yVal l hl (l * q + (l - 1)) = (l - 2) * xVal l hl q + yVal l hl q := by
  rw [yVal_eq_sum]
  have hstart : l * q + (l - 1) + 2 - l = l * q + 1 := by omega
  have hlen : l * q + (l - 1) + 1 - (l * q + (l - 1) + 2 - l) = l - 1 := by omega
  rw [hlen, hstart]
  have hsplit : l - 1 = (l - 2) + 1 := by omega
  conv => lhs; rw [hsplit]
  rw [sumRange_add, sumRange_one]
  have h1 : sumRange (b (l * l - 2) l hl) (l * q + 1) (l - 2) = (l - 2) * xVal l hl q := by
    rw [← sumRange_const (xVal l hl q) (l * q + 1) (l - 2)]
    apply sumRange_congr
    intro i hi
    have hidx : l * q + 1 + i = l * q + (1 + i) := by omega
    rw [hidx]
    exact block_const l hl q (1 + i) (by omega)
  have hidx2 : l * q + 1 + (l - 2) = l * q + (l - 1) := by omega
  rw [h1, hidx2]
  rfl

/-! ## Section 5: Generalized Fibonacci Upper Bound and Exact Attainment -/

def A (l : Nat) : Nat → Nat
  | 0 => 1
  | 1 => l
  | m + 2 => (l - 1) * (A l (m + 1) + A l m)

def B (l : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => (l - 1) * A l m

theorem A_succ (l : Nat) (hl : l ≥ 2) (m : Nat) :
    A l (m + 1) = (l - 1) * A l m + B l m := by
  cases m with
  | zero =>
    simp only [A, B, Nat.mul_one]
    omega
  | succ m' =>
    simp only [A, B, Nat.mul_add]

theorem B_le_A (l : Nat) (hl : l ≥ 2) (m : Nat) :
    B l m ≤ A l m := by
  cases m with
  | zero => exact Nat.le_refl 1
  | succ m' =>
    rw [A_succ l hl m']
    simp only [B]
    exact Nat.le_add_right _ _

theorem upper_bound_xy (l : Nat) (hl : l ≥ 2) (m : Nat) :
    ∀ q, q < l ^ m → xVal l hl q ≤ A l m ∧ yVal l hl q ≤ B l m := by
  induction m with
  | zero =>
    intro q hq
    have hq0 : q = 0 := by simp at hq; omega
    rw [hq0, xVal_zero, yVal_zero]
    exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
  | succ m ih =>
    intro q' hq'
    have hq'_eq : q' = l * (q' / l) + q' % l := (Nat.div_add_mod q' l).symm
    have hr_lt : q' % l < l := Nat.mod_lt q' (by omega)
    have hq_lt : q' / l < l ^ m := by
      have hpow : l ^ (m + 1) = l ^ m * l := Nat.pow_succ l m
      rw [hpow, Nat.mul_comm] at hq'
      exact Nat.div_lt_of_lt_mul hq'
    have ⟨hx_q, hy_q⟩ := ih (q' / l) hq_lt
    have hBA : B l m ≤ A l m := B_le_A l hl m
    have hA1 : A l (m + 1) = (l - 1) * A l m + B l m := A_succ l hl m
    have hB1 : B l (m + 1) = (l - 1) * A l m := rfl
    have hA_ge1 : A l m ≥ 1 := by
      have ⟨hx0, _⟩ := ih 0 (Nat.pow_pos (by omega))
      rw [xVal_zero] at hx0
      exact hx0
    have hB_ge1 : B l m ≥ 1 := by
      have ⟨_, hy0⟩ := ih 0 (Nat.pow_pos (by omega))
      rw [yVal_zero] at hy0
      exact hy0
    rw [hq'_eq]
    by_cases hlast : q' % l = l - 1
    · rw [hlast, xVal_step_last, yVal_step_last, hA1, hB1]
      constructor
      · exact Nat.add_le_add (Nat.mul_le_mul_left (l - 1) hx_q) hy_q
      · have h1 : (l - 2) * xVal l hl (q' / l) + yVal l hl (q' / l) ≤
            (l - 2) * A l m + B l m :=
          Nat.add_le_add (Nat.mul_le_mul_left (l - 2) hx_q) hy_q
        have h2 : (l - 2) * A l m + B l m ≤ (l - 2) * A l m + A l m :=
          Nat.add_le_add_left hBA _
        have h3 : (l - 2) * A l m + A l m = (l - 1) * A l m := by
          have hs : l - 1 = (l - 2) + 1 := by omega
          conv => rhs; rw [hs, Nat.add_mul, Nat.one_mul]
        omega
    · -- q' % l <= l - 2
      have hr_le : q' % l ≤ l - 2 := by omega
      cases hq_case : q' / l with
      | zero =>
        rw [Nat.mul_zero, Nat.zero_add, xVal_small l hl (q' % l) hr_lt,
            yVal_small_lt l hl (q' % l) hr_le, hA1, hB1]
        have hmul_ge : (l - 1) * A l m ≥ l - 1 := by
          have := Nat.mul_le_mul_left (l - 1) hA_ge1
          rw [Nat.mul_one] at this
          exact this
        omega
      | succ q0 =>
        have hq0_lt : q0 < l ^ m := by omega
        have ⟨hx_q0, hy_q0⟩ := ih q0 hq0_lt
        have ⟨hx_q1, _⟩ := ih (q0 + 1) (by omega)
        constructor
        · rw [xVal_step_lt l hl q0 (q' % l) hr_le, hA1]
          have h1 : (q' % l + 1) * xVal l hl (q0 + 1) ≤ (q' % l + 1) * A l m :=
            Nat.mul_le_mul_left _ hx_q1
          have h2 : (l - 2 - q' % l) * xVal l hl q0 ≤ (l - 2 - q' % l) * A l m :=
            Nat.mul_le_mul_left _ hx_q0
          have h3 : (q' % l + 1) * A l m + (l - 2 - q' % l) * A l m = (l - 1) * A l m := by
            rw [← Nat.add_mul]
            have hs : q' % l + 1 + (l - 2 - q' % l) = l - 1 := by omega
            rw [hs]
          omega
        · by_cases hpen : q' % l = l - 2
          · rw [hpen, yVal_step_penult, hB1]
            exact Nat.mul_le_mul_left (l - 1) hx_q1
          · have hr3 : q' % l + 3 ≤ l := by omega
            rw [yVal_step_lt l hl q0 (q' % l) hr3, hB1]
            have h1 : (q' % l + 1) * xVal l hl (q0 + 1) ≤ (q' % l + 1) * A l m :=
              Nat.mul_le_mul_left _ hx_q1
            have h2 : (l - 3 - q' % l) * xVal l hl q0 ≤ (l - 3 - q' % l) * A l m :=
              Nat.mul_le_mul_left _ hx_q0
            have h3 : (q' % l + 1) * A l m + (l - 3 - q' % l) * A l m = (l - 2) * A l m := by
              rw [← Nat.add_mul]
              have hs : q' % l + 1 + (l - 3 - q' % l) = l - 2 := by omega
              rw [hs]
            have h4 : (l - 2) * A l m + A l m = (l - 1) * A l m := by
              have hs : l - 1 = (l - 2) + 1 := by omega
              conv => rhs; rw [hs, Nat.add_mul, Nat.one_mul]
            omega

theorem upper_bound_b (l : Nat) (hl : l ≥ 2) (m n : Nat) (hn : n < l ^ (m + 1)) :
    b (l * l - 2) l hl n ≤ A l m := by
  have hn_eq : n = l * (n / l) + n % l := (Nat.div_add_mod n l).symm
  have hr_lt : n % l < l := Nat.mod_lt n (by omega)
  have hq_lt : n / l < l ^ m := by
    have hpow : l ^ (m + 1) = l ^ m * l := Nat.pow_succ l m
    rw [hpow, Nat.mul_comm] at hn
    exact Nat.div_lt_of_lt_mul hn
  have ⟨hx, hy⟩ := upper_bound_xy l hl m (n / l) hq_lt
  rw [hn_eq]
  by_cases hlast : n % l = l - 1
  · rw [hlast]
    exact Nat.le_trans hy (B_le_A l hl m)
  · rw [block_const l hl (n / l) (n % l) (by omega)]
    exact hx

/-! ### Exact Alternating-Digit Maximizers -/

def qMax (l : Nat) : Nat → Nat
  | 0 => 0
  | 1 => l - 1
  | m + 2 =>
    if m % 2 = 0 then l * qMax l (m + 1) + (l - 2)
    else l * qMax l (m + 1) + (l - 1)

theorem qMax_lt (l : Nat) (hl : l ≥ 2) (m : Nat) : qMax l m < l ^ m := by
  induction m with
  | zero => simp [qMax]
  | succ m ih =>
    cases m with
    | zero =>
      simp only [qMax, Nat.zero_add, Nat.pow_one]
      omega
    | succ m' =>
      simp only [qMax]
      have hpow : l ^ (m' + 2) = l * l ^ (m' + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hmul : l * (qMax l (m' + 1) + 1) ≤ l * l ^ (m' + 1) :=
        Nat.mul_le_mul_left l ih
      rw [Nat.mul_add, Nat.mul_one] at hmul
      split <;> omega

theorem qMax_pos (l : Nat) (hl : l ≥ 2) (m : Nat) : qMax l (m + 1) ≥ 1 := by
  induction m with
  | zero =>
    simp only [qMax]
    omega
  | succ m' ih =>
    simp only [qMax]
    have : l * qMax l (m' + 1) ≥ 2 := by
      have := Nat.mul_le_mul hl ih
      omega
    split <;> omega

theorem attainment_inv (l : Nat) (hl : l ≥ 2) (m : Nat) :
    xVal l hl (qMax l (m + 1)) = A l (m + 1) ∧
    (if m % 2 = 0 then yVal l hl (qMax l (m + 1) - 1) = B l (m + 1)
     else yVal l hl (qMax l (m + 1)) = B l (m + 1)) := by
  induction m with
  | zero =>
    simp only [qMax, Nat.zero_mod, ↓reduceIte, A, B, Nat.mul_one]
    constructor
    · rw [xVal_small l hl (l - 1) (by omega)]; omega
    · rw [yVal_small_lt l hl (l - 1 - 1) (by omega)]; omega
  | succ m' ih =>
    have ⟨ih_x, ih_y⟩ := ih
    have hpos : qMax l (m' + 1) ≥ 1 := qMax_pos l hl m'
    have hq_pred : qMax l (m' + 1) = (qMax l (m' + 1) - 1) + 1 := by omega
    by_cases hpar : m' % 2 = 0
    · -- m' even => m' + 1 odd, so qMax (m' + 2) = l * qMax (m' + 1) + (l - 2)
      have hpar1 : (m' + 1) % 2 ≠ 0 := by omega
      simp only [hpar, ↓reduceIte] at ih_y
      simp only [qMax, hpar, hpar1, ↓reduceIte]
      constructor
      · conv => lhs; rw [hq_pred]
        rw [xVal_step_lt l hl (qMax l (m' + 1) - 1) (l - 2) (Nat.le_refl _)]
        rw [← hq_pred]
        have h0 : l - 2 - (l - 2) = 0 := by omega
        have h1 : l - 2 + 1 = l - 1 := by omega
        rw [h0, h1, Nat.zero_mul, Nat.add_zero, ih_x, ih_y, A_succ l hl (m' + 1)]
      · rw [yVal_step_penult l hl (qMax l (m' + 1)), ih_x]
        rfl
    · -- m' odd => m' + 1 even, so qMax (m' + 2) = l * qMax (m' + 1) + (l - 1)
      have hpar1 : (m' + 1) % 2 = 0 := by omega
      simp only [hpar, ↓reduceIte] at ih_y
      simp only [qMax, hpar, hpar1, ↓reduceIte]
      constructor
      · rw [xVal_step_last l hl (qMax l (m' + 1)), ih_x, ih_y, A_succ l hl (m' + 1)]
      · have hsub : l * qMax l (m' + 1) + (l - 1) - 1 = l * qMax l (m' + 1) + (l - 2) := by omega
        rw [hsub, yVal_step_penult l hl (qMax l (m' + 1)), ih_x]
        rfl

theorem exact_max_attained (l : Nat) (hl : l ≥ 2) (m : Nat) :
    l * qMax l m < l ^ (m + 1) ∧ b (l * l - 2) l hl (l * qMax l m) = A l m := by
  constructor
  · have hpow : l ^ (m + 1) = l * l ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    exact Nat.mul_lt_mul_of_pos_left (qMax_lt l hl m) (by omega)
  · cases m with
    | zero =>
      simp only [qMax, Nat.mul_zero, b_zero, A]
    | succ m' =>
      exact (attainment_inv l hl m').1

/-! ## Section 6: Strict Exponential Sublinearity (Resolution of CW2) -/

theorem poly_step_identity (l : Nat) (hl : l ≥ 2) :
    (l - 1) * (l + 1) * (l * l + 2 * l) + 1 = (l * l + l - 1) * (l * l + l - 1) := by
  have ht : l = (l - 2) + 2 := by omega
  generalize l - 2 = t at ht
  subst ht
  have h1 : t + 2 - 1 = t + 1 := by omega
  have h2 : t + 2 + 1 = t + 3 := by omega
  have h3 : (t + 2) * (t + 2) + (t + 2) - 1 = t * t + 5 * t + 5 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have h4 : (t + 2) * (t + 2) + 2 * (t + 2) = t * t + 6 * t + 8 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  rw [h1, h2, h3, h4]
  -- Both sides equal t^4 + 10 t^3 + 35 t^2 + 50 t + 25
  have hlhs : (t + 1) * (t + 3) * (t * t + 6 * t + 8) + 1 =
      t * (t * (t * t)) + 10 * (t * (t * t)) + 35 * (t * t) + 50 * t + 25 := by
    have ha : (t + 1) * (t + 3) = t * t + 4 * t + 3 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [ha]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    have c1 : t * (6 * t) = 6 * (t * t) := by rw [← Nat.mul_assoc, Nat.mul_comm t 6, Nat.mul_assoc]
    have c2 : t * (t * (6 * t)) = 6 * (t * (t * t)) := by rw [c1, ← Nat.mul_assoc, Nat.mul_comm t 6, Nat.mul_assoc]
    have c5 : 4 * (t * (6 * t)) = 24 * (t * t) := by rw [c1, ← Nat.mul_assoc]
    have c6 : 4 * (t * 8) = 32 * t := by rw [Nat.mul_comm t 8, ← Nat.mul_assoc]
    have c7 : 3 * (6 * t) = 18 * t := by rw [← Nat.mul_assoc]
    have c8 : t * (t * 8) = 8 * (t * t) := by rw [← Nat.mul_assoc, Nat.mul_comm (t * t) 8]
    rw [c2, c5, c6, c7, c8]
    omega
  have hrhs : (t * t + 5 * t + 5) * (t * t + 5 * t + 5) =
      t * (t * (t * t)) + 10 * (t * (t * t)) + 35 * (t * t) + 50 * t + 25 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    have c1 : t * (5 * t) = 5 * (t * t) := by rw [← Nat.mul_assoc, Nat.mul_comm t 5, Nat.mul_assoc]
    have c2 : t * (t * (5 * t)) = 5 * (t * (t * t)) := by rw [c1, ← Nat.mul_assoc, Nat.mul_comm t 5, Nat.mul_assoc]
    have c3 : t * (t * 5) = 5 * (t * t) := by rw [← Nat.mul_assoc, Nat.mul_comm (t * t) 5]
    have c4 : 5 * (t * (5 * t)) = 25 * (t * t) := by rw [c1, ← Nat.mul_assoc]
    have c5 : 5 * (t * 5) = 25 * t := by rw [Nat.mul_comm t 5, ← Nat.mul_assoc]
    have c6 : 5 * (5 * t) = 25 * t := by rw [← Nat.mul_assoc]
    rw [c2, c3, c4, c5, c6]
    omega
  rw [hlhs, hrhs]

private theorem mul_reassoc4 (a b c d : Nat) : (a * b) * (c * d) = (c * b) * (a * d) := by
  rw [Nat.mul_assoc, Nat.mul_left_comm b c d, ← Nat.mul_assoc, Nat.mul_comm a c,
      Nat.mul_assoc, Nat.mul_left_comm a b d, ← Nat.mul_assoc]

theorem A_exp_bound (l : Nat) (hl : l ≥ 2) (m : Nat) :
    (l + 1) ^ m * A l m ≤ 2 * (l * l + l - 1) ^ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 =>
      simp only [Nat.pow_zero, A, Nat.mul_one]
      omega
    | 1 =>
      simp only [Nat.pow_one, A]
      have hl2 : l * l ≥ 4 := by
        have : l * l ≥ 2 * 2 := Nat.mul_le_mul hl hl
        omega
      rw [Nat.add_mul, Nat.one_mul]
      omega
    | m' + 2 =>
      have ih1 := ih (m' + 1) (by omega)
      have ih0 := ih m' (by omega)
      simp only [A, Nat.mul_add]
      have hp1 : (l + 1) ^ (m' + 2) = (l + 1) ^ (m' + 1) * (l + 1) := Nat.pow_succ (l + 1) (m' + 1)
      have hp0 : (l + 1) ^ (m' + 1) = (l + 1) ^ m' * (l + 1) := Nat.pow_succ (l + 1) m'
      have t1 : (l + 1) ^ (m' + 2) * ((l - 1) * A l (m' + 1)) =
          (l - 1) * (l + 1) * ((l + 1) ^ (m' + 1) * A l (m' + 1)) := by
        rw [hp1]
        exact mul_reassoc4 ((l + 1) ^ (m' + 1)) (l + 1) (l - 1) (A l (m' + 1))
      have t2 : (l + 1) ^ (m' + 2) * ((l - 1) * A l m') =
          (l - 1) * ((l + 1) * (l + 1)) * ((l + 1) ^ m' * A l m') := by
        rw [hp1, hp0, Nat.mul_assoc ((l + 1) ^ m') (l + 1) (l + 1)]
        exact mul_reassoc4 ((l + 1) ^ m') ((l + 1) * (l + 1)) (l - 1) (A l m')
      rw [t1, t2]
      have hle1 : (l - 1) * (l + 1) * ((l + 1) ^ (m' + 1) * A l (m' + 1)) ≤
          (l - 1) * (l + 1) * (2 * (l * l + l - 1) ^ (m' + 1)) :=
        Nat.mul_le_mul_left _ ih1
      have hle2 : (l - 1) * ((l + 1) * (l + 1)) * ((l + 1) ^ m' * A l m') ≤
          (l - 1) * ((l + 1) * (l + 1)) * (2 * (l * l + l - 1) ^ m') :=
        Nat.mul_le_mul_left _ ih0
      have hcomb := Nat.add_le_add hle1 hle2
      have hfac :
          (l - 1) * (l + 1) * (2 * (l * l + l - 1) ^ (m' + 1)) +
          (l - 1) * ((l + 1) * (l + 1)) * (2 * (l * l + l - 1) ^ m') =
          2 * (l * l + l - 1) ^ m' * ((l - 1) * (l + 1) * (l * l + 2 * l)) := by
        have hP1 : (l * l + l - 1) ^ (m' + 1) = (l * l + l - 1) ^ m' * (l * l + l - 1) :=
          Nat.pow_succ _ m'
        rw [hP1]
        have hsum : (l * l + l - 1) + (l + 1) = l * l + 2 * l := by
          have hl2 : l * l ≥ 4 := by
            have : l * l ≥ 2 * 2 := Nat.mul_le_mul hl hl
            omega
          omega
        have s1 : (l - 1) * (l + 1) * (2 * ((l * l + l - 1) ^ m' * (l * l + l - 1))) =
            2 * (l * l + l - 1) ^ m' * ((l - 1) * (l + 1) * (l * l + l - 1)) := by
          rw [← Nat.mul_assoc 2 ((l * l + l - 1) ^ m') (l * l + l - 1),
              Nat.mul_left_comm ((l - 1) * (l + 1)) (2 * (l * l + l - 1) ^ m') (l * l + l - 1)]
        have s2 : (l - 1) * ((l + 1) * (l + 1)) * (2 * (l * l + l - 1) ^ m') =
            2 * (l * l + l - 1) ^ m' * ((l - 1) * (l + 1) * (l + 1)) := by
          rw [Nat.mul_comm ((l - 1) * ((l + 1) * (l + 1))) (2 * (l * l + l - 1) ^ m'),
              ← Nat.mul_assoc (l - 1) (l + 1) (l + 1)]
        rw [s1, s2, ← Nat.mul_add, ← Nat.mul_add, hsum]
      have hid := poly_step_identity l hl
      have hineq : (l - 1) * (l + 1) * (l * l + 2 * l) ≤ (l * l + l - 1) * (l * l + l - 1) := by
        omega
      have hfinal :
          2 * (l * l + l - 1) ^ m' * ((l - 1) * (l + 1) * (l * l + 2 * l)) ≤
          2 * (l * l + l - 1) ^ (m' + 2) := by
        have hP2 : (l * l + l - 1) ^ (m' + 2) =
            (l * l + l - 1) ^ m' * ((l * l + l - 1) * (l * l + l - 1)) := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
        rw [hP2, ← Nat.mul_assoc 2 ((l * l + l - 1) ^ m') ((l * l + l - 1) * (l * l + l - 1))]
        exact Nat.mul_le_mul_left (2 * (l * l + l - 1) ^ m') hineq
      exact Nat.le_trans hcomb (by rw [hfac]; exact hfinal)

theorem cw2_resolved (l : Nat) (hl : l ≥ 2) (k : Nat) (hk : k ≤ l * l - 2)
    (m n : Nat) (hn : n < l ^ (m + 1)) :
    (l + 1) ^ m * b k l hl n ≤ 2 * (l * l + l - 1) ^ m ∧ l * l + l - 1 < l * (l + 1) := by
  constructor
  · have hmono : b k l hl n ≤ b (l * l - 2) l hl n := b_mono_k l hl hk n
    have hub : b (l * l - 2) l hl n ≤ A l m := upper_bound_b l hl m n hn
    have hmul : (l + 1) ^ m * b k l hl n ≤ (l + 1) ^ m * A l m :=
      Nat.mul_le_mul_left _ (Nat.le_trans hmono hub)
    exact Nat.le_trans hmul (A_exp_bound l hl m)
  · rw [Nat.mul_add, Nat.mul_one]
    have hl2 : l * l ≥ 4 := by
      have : l * l ≥ 2 * 2 := Nat.mul_le_mul hl hl
      omega
    omega

/-! ## Section 7: Refutation of Coons's Limit-Inferior Strict Monotonicity Question -/

theorem b_liminf_one (l : Nat) (hl : l ≥ 2) (k : Nat) (hk1 : l - 1 ≤ k) (hk2 : k ≤ 2 * l - 2)
    (m : Nat) : b k l hl (l ^ m - 1) = 1 := by
  induction m with
  | zero =>
    simp only [Nat.pow_zero, Nat.sub_self, b_zero]
  | succ m' ih =>
    have hpow_pos : l ^ m' ≥ 1 := Nat.pow_pos (by omega)
    have hpow_succ : l ^ (m' + 1) = l * l ^ m' := by rw [Nat.pow_succ, Nat.mul_comm]
    have hn_eq : l ^ (m' + 1) - 1 = l * (l ^ m' - 1) + (l - 1) := by
      have : l * l ^ m' = l * (l ^ m' - 1) + l := by
        have hs : l ^ m' = (l ^ m' - 1) + 1 := by omega
        conv => lhs; rw [hs, Nat.mul_add, Nat.mul_one]
      omega
    have hpos : l ^ (m' + 1) - 1 > 0 := by omega
    rw [b_pos k l hl (l ^ (m' + 1) - 1) hpos]
    have hdiv : (l ^ (m' + 1) - 1) / l = l ^ m' - 1 := by
      rw [hn_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hdiv]
    -- Split sumRange at q = l^m' - 1: all j < q contribute 0, j = q contributes b(q) = 1
    rw [sumRange]
    have hzero : sumRange (fun j => if l ^ (m' + 1) - 1 ≤ j * l + k then b k l hl j else 0)
        0 (l ^ m' - 1) = 0 := by
      apply sumRange_zero_fn
      intro i hi
      simp only [Nat.zero_add]
      have hnot : ¬ (l ^ (m' + 1) - 1 ≤ i * l + k) := by
        have h1 : i + 1 ≤ l ^ m' - 1 := by omega
        have h2 : (i + 1) * l ≤ (l ^ m' - 1) * l := Nat.mul_le_mul_right l h1
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (l ^ m' - 1) l] at h2
        omega
      simp only [hnot, ↓reduceIte]
    rw [hzero, Nat.zero_add, Nat.zero_add]
    have hlast : l ^ (m' + 1) - 1 ≤ (l ^ m' - 1) * l + k := by
      rw [Nat.mul_comm (l ^ m' - 1) l]
      omega
    simp only [hlast, ↓reduceIte]
    exact ih

#print axioms b_mono_k
#print axioms b_linear_at_l2_minus_1
#print axioms upper_bound_b
#print axioms exact_max_attained
#print axioms A_exp_bound
#print axioms cw2_resolved
#print axioms b_liminf_one

end CalkinWilfMaxGrowth
