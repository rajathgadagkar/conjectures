/-!
# Affirmative Resolution of Open Problem 5.1 of Gaiser and Zavhorodko (arXiv:2612.02949v1)

For every integer `k ≥ 2` and every integer `l ≥ k^3 + 12 * k^2 + 10`, every 2-coloring
`Δ : [1, (k + 1) * l] → {Red, Blue}` contains either a monochromatic Red solution to
`L_k : x_1 + ... + x_k = x_{k+1}` or a monochromatic Blue solution to
`U_l : 1/x_1 + ... + 1/x_l = 1/x_{l+1}`.

Pure Lean 4 core (v4.36.0), zero Mathlib, zero `sorry`, standard axioms only.
-/

namespace OffDiagonalRadoUnitFractions

/-- Exact rational sum `∑_{x ∈ xs} 1/x` represented as `(num, den)` with `den > 0`. -/
def unitFracFrac : List Nat → Nat × Nat
  | [] => (0, 1)
  | x :: xs =>
    let p := unitFracFrac xs
    (p.2 + x * p.1, x * p.2)

/-- A monochromatic Red (`true`) solution to `L_k : x_1 + ... + x_k = x_{k+1}` in `[1, N]`. -/
def HasRedL (k N : Nat) (Δ : Nat → Bool) : Prop :=
  ∃ xs : List Nat, ∃ y : Nat,
    xs.length = k ∧
    (∀ x ∈ xs, 1 ≤ x ∧ x ≤ N ∧ Δ x = true) ∧
    1 ≤ y ∧ y ≤ N ∧ Δ y = true ∧
    xs.sum = y

/-- A monochromatic Blue (`false`) solution to `U_l : ∑_{i=1}^l 1/x_i = 1/y` in `[1, N]`. -/
def HasBlueU (l N : Nat) (Δ : Nat → Bool) : Prop :=
  ∃ xs : List Nat, ∃ y : Nat,
    xs.length = l ∧
    (∀ x ∈ xs, 1 ≤ x ∧ x ≤ N ∧ Δ x = false) ∧
    1 ≤ y ∧ y ≤ N ∧ Δ y = false ∧
    y * (unitFracFrac xs).1 = (unitFracFrac xs).2

/-- An avoiding 2-coloring on `[1, N]` has neither a Red `L_k` nor a Blue `U_l`. -/
def Avoiding (k l N : Nat) (Δ : Nat → Bool) : Prop :=
  ¬ HasRedL k N Δ ∧ ¬ HasBlueU l N Δ

/-! ## Section 1: Exact Unit-Fraction Arithmetic -/

private theorem sum_replicate (n a : Nat) : (List.replicate n a).sum = n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

private theorem unitFracFrac_replicate (c x : Nat) :
    (unitFracFrac (List.replicate c x)).1 * x = c * (unitFracFrac (List.replicate c x)).2 := by
  induction c with
  | zero => simp [unitFracFrac]
  | succ c ih =>
    simp only [List.replicate_succ, unitFracFrac]
    rw [Nat.add_mul]
    have h2 : x * (unitFracFrac (List.replicate c x)).1 * x =
        x * ((unitFracFrac (List.replicate c x)).1 * x) := Nat.mul_assoc _ _ _
    rw [h2, ih]
    have h3 : (unitFracFrac (List.replicate c x)).2 * x =
        x * (unitFracFrac (List.replicate c x)).2 := Nat.mul_comm _ _
    have h4 : x * (c * (unitFracFrac (List.replicate c x)).2) =
        c * (x * (unitFracFrac (List.replicate c x)).2) := by
      rw [← Nat.mul_assoc, Nat.mul_comm x c, Nat.mul_assoc]
    rw [h3, h4, Nat.add_comm, Nat.succ_mul]

private theorem unitFracFrac_append (xs ys : List Nat) :
    (unitFracFrac (xs ++ ys)).1 =
      (unitFracFrac xs).1 * (unitFracFrac ys).2 + (unitFracFrac ys).1 * (unitFracFrac xs).2 ∧
    (unitFracFrac (xs ++ ys)).2 =
      (unitFracFrac xs).2 * (unitFracFrac ys).2 := by
  induction xs with
  | nil => simp [unitFracFrac]
  | cons x xs ih =>
    simp only [List.cons_append, unitFracFrac]
    rcases ih with ⟨ih1, ih2⟩
    constructor
    · rw [ih1, ih2, Nat.add_mul, Nat.mul_add]
      have hb : x * ((unitFracFrac ys).1 * (unitFracFrac xs).2) =
          (unitFracFrac ys).1 * (x * (unitFracFrac xs).2) := by
        rw [← Nat.mul_assoc, Nat.mul_comm x (unitFracFrac ys).1, Nat.mul_assoc]
      have ha : x * (unitFracFrac xs).1 * (unitFracFrac ys).2 =
          x * ((unitFracFrac xs).1 * (unitFracFrac ys).2) := Nat.mul_assoc _ _ _
      rw [hb, ha, Nat.add_assoc]
    · rw [ih2, Nat.mul_assoc]

private theorem hasBlueU_oneTerm {l N : Nat} {Δ : Nat → Bool} (hl : 1 ≤ l)
    {b : Nat} (hb1 : 1 ≤ b) (hbl : b * l ≤ N)
    (hb : Δ b = false) (hblc : Δ (b * l) = false) :
    HasBlueU l N Δ := by
  refine ⟨List.replicate l (b * l), b, List.length_replicate, ?_, hb1, ?_, hb, ?_⟩
  · intro x hx
    rw [List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩
    exact ⟨Nat.le_trans hb1 (Nat.le_mul_of_pos_right b hl), hbl, hblc⟩
  · exact Nat.le_trans (Nat.le_mul_of_pos_right b hl) hbl
  · have hrep := unitFracFrac_replicate l (b * l)
    have hmul : b * (unitFracFrac (List.replicate l (b * l))).1 * l =
        (unitFracFrac (List.replicate l (b * l))).2 * l := by
      have h1 : b * (unitFracFrac (List.replicate l (b * l))).1 * l =
          (unitFracFrac (List.replicate l (b * l))).1 * (b * l) := by
        rw [Nat.mul_comm b, Nat.mul_assoc]
      rw [h1, hrep, Nat.mul_comm]
    exact Nat.eq_of_mul_eq_mul_right (Nat.lt_of_lt_of_le Nat.zero_lt_one hl) hmul

private theorem hasBlueU_twoTerm {l N : Nat} {Δ : Nat → Bool}
    {b c1 x1 c2 x2 : Nat}
    (hc : c1 + c2 = l)
    (hb1 : 1 ≤ b) (hbN : b ≤ N) (hb : Δ b = false)
    (hx1_1 : 1 ≤ x1) (hx1_N : x1 ≤ N) (hx1 : Δ x1 = false)
    (hx2_1 : 1 ≤ x2) (hx2_N : x2 ≤ N) (hx2 : Δ x2 = false)
    (heq : b * (c1 * x2 + c2 * x1) = x1 * x2) :
    HasBlueU l N Δ := by
  let xs := List.replicate c1 x1 ++ List.replicate c2 x2
  refine ⟨xs, b, ?_, ?_, hb1, hbN, hb, ?_⟩
  · simp [xs, hc]
  · intro x hx
    simp only [xs, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨hx1_1, hx1_N, hx1⟩
    · exact ⟨hx2_1, hx2_N, hx2⟩
  · have happ := unitFracFrac_append (List.replicate c1 x1) (List.replicate c2 x2)
    have hr1 := unitFracFrac_replicate c1 x1
    have hr2 := unitFracFrac_replicate c2 x2
    let p1 := unitFracFrac (List.replicate c1 x1)
    let p2 := unitFracFrac (List.replicate c2 x2)
    have hx12_pos : 0 < x1 * x2 := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hx1_1)
      (Nat.lt_of_lt_of_le Nat.zero_lt_one hx2_1)
    have hmul : (b * (unitFracFrac xs).1) * (x1 * x2) = (unitFracFrac xs).2 * (x1 * x2) := by
      change (b * (unitFracFrac (List.replicate c1 x1 ++ List.replicate c2 x2)).1) * (x1 * x2) =
        (unitFracFrac (List.replicate c1 x1 ++ List.replicate c2 x2)).2 * (x1 * x2)
      rw [happ.1, happ.2]
      change b * (p1.1 * p2.2 + p2.1 * p1.2) * (x1 * x2) = (p1.2 * p2.2) * (x1 * x2)
      have hL :
          b * (p1.1 * p2.2 + p2.1 * p1.2) * (x1 * x2) =
          b * ((p1.1 * x1) * x2 * p2.2 + (p2.1 * x2) * x1 * p1.2) := by
        rw [Nat.mul_assoc b, Nat.add_mul]
        congr 1
        have t1 : p1.1 * p2.2 * (x1 * x2) = p1.1 * x1 * x2 * p2.2 := by
          calc
            p1.1 * p2.2 * (x1 * x2) = p1.1 * (p2.2 * (x1 * x2)) := Nat.mul_assoc _ _ _
            _ = p1.1 * ((x1 * x2) * p2.2) := by rw [Nat.mul_comm p2.2 (x1 * x2)]
            _ = p1.1 * (x1 * x2) * p2.2 := (Nat.mul_assoc _ _ _).symm
            _ = p1.1 * x1 * x2 * p2.2 := by rw [← Nat.mul_assoc p1.1 x1 x2]
        have t2 : p2.1 * p1.2 * (x1 * x2) = p2.1 * x2 * x1 * p1.2 := by
          calc
            p2.1 * p1.2 * (x1 * x2) = p2.1 * (p1.2 * (x1 * x2)) := Nat.mul_assoc _ _ _
            _ = p2.1 * ((x2 * x1) * p1.2) := by rw [Nat.mul_comm p1.2 (x1 * x2), Nat.mul_comm x1 x2]
            _ = p2.1 * (x2 * x1) * p1.2 := (Nat.mul_assoc _ _ _).symm
            _ = p2.1 * x2 * x1 * p1.2 := by rw [← Nat.mul_assoc p2.1 x2 x1]
        rw [t1, t2]
      rw [hL]
      have hr1' : p1.1 * x1 = c1 * p1.2 := hr1
      have hr2' : p2.1 * x2 = c2 * p2.2 := hr2
      rw [hr1', hr2']
      have hR :
          b * (c1 * p1.2 * x2 * p2.2 + c2 * p2.2 * x1 * p1.2) =
          (b * (c1 * x2 + c2 * x1)) * (p1.2 * p2.2) := by
        have t1 : c1 * p1.2 * x2 * p2.2 = (c1 * x2) * (p1.2 * p2.2) := by
          rw [Nat.mul_assoc c1 p1.2 x2, Nat.mul_comm p1.2 x2, ← Nat.mul_assoc c1 x2 p1.2, Nat.mul_assoc]
        have t2 : c2 * p2.2 * x1 * p1.2 = (c2 * x1) * (p1.2 * p2.2) := by
          rw [Nat.mul_assoc c2 p2.2 x1, Nat.mul_comm p2.2 x1, ← Nat.mul_assoc c2 x1 p2.2,
              Nat.mul_assoc, Nat.mul_comm p2.2 p1.2]
        rw [t1, t2, ← Nat.add_mul, ← Nat.mul_assoc]
      rw [hR, heq, Nat.mul_comm]
    exact Nat.eq_of_mul_eq_mul_right hx12_pos hmul

/-! ## Section 2: Reusable Propagation Lemmas for Avoiding Colorings -/

private theorem bool_eq_false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b <;> simp_all

private theorem bool_eq_true_of_ne_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b <;> simp_all

private theorem blue_of_k_mul_red {k l N : Nat} {Δ : Nat → Bool}
    (hav : Avoiding k l N Δ) (hk : 1 ≤ k) {r : Nat}
    (hr1 : 1 ≤ r) (hkrN : k * r ≤ N) (hr : Δ r = true) :
    Δ (k * r) = false := by
  apply bool_eq_false_of_ne_true
  intro hkr
  apply hav.1
  refine ⟨List.replicate k r, k * r, List.length_replicate, ?_,
    Nat.le_trans hr1 (Nat.le_mul_of_pos_left r hk), hkrN, hkr, ?_⟩
  · intro x hx
    rw [List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩
    exact ⟨hr1, Nat.le_trans (Nat.le_mul_of_pos_left x hk) hkrN, hr⟩
  · exact sum_replicate k r

private theorem blue_of_shift_add {k l N : Nat} {Δ : Nat → Bool}
    (hav : Avoiding k l N Δ) (hk : 1 ≤ k) {r1 r2 : Nat}
    (hr1_1 : 1 ≤ r1) (hr1_N : r1 ≤ N) (hr1 : Δ r1 = true)
    (hr2_1 : 1 ≤ r2) (hsumN : (k - 1) * r1 + r2 ≤ N) (hr2 : Δ r2 = true) :
    Δ ((k - 1) * r1 + r2) = false := by
  apply bool_eq_false_of_ne_true
  intro hsum
  apply hav.1
  refine ⟨r2 :: List.replicate (k - 1) r1, (k - 1) * r1 + r2, ?_, ?_, ?_, hsumN, hsum, ?_⟩
  · simp; omega
  · intro x hx
    simp only [List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩
    · exact ⟨hr2_1, by omega, hr2⟩
    · exact ⟨hr1_1, hr1_N, hr1⟩
  · omega
  · rw [List.sum_cons, sum_replicate, Nat.add_comm]

private theorem blue_of_shift_sub {k l N : Nat} {Δ : Nat → Bool}
    (hav : Avoiding k l N Δ) (hk : 1 ≤ k) {r1 r2 x : Nat}
    (hr1_1 : 1 ≤ r1) (hr1_N : r1 ≤ N) (hr1 : Δ r1 = true)
    (hx_1 : 1 ≤ x) (hr2_N : r2 ≤ N) (hr2 : Δ r2 = true)
    (heq : (k - 1) * r1 + x = r2) :
    Δ x = false := by
  apply bool_eq_false_of_ne_true
  intro hx
  apply hav.1
  refine ⟨x :: List.replicate (k - 1) r1, r2, ?_, ?_, ?_, hr2_N, hr2, ?_⟩
  · simp; omega
  · intro z hz
    simp only [List.mem_cons, List.mem_replicate] at hz
    rcases hz with rfl | ⟨_, rfl⟩
    · exact ⟨hx_1, by omega, hx⟩
    · exact ⟨hr1_1, hr1_N, hr1⟩
  · omega
  · rw [List.sum_cons, sum_replicate, Nat.add_comm, heq]

private theorem red_of_blue_mul_l {k l N : Nat} {Δ : Nat → Bool}
    (hav : Avoiding k l N Δ) (hl : 1 ≤ l) {b : Nat}
    (hb1 : 1 ≤ b) (hblN : b * l ≤ N) (hb : Δ b = false) :
    Δ (b * l) = true := by
  apply bool_eq_true_of_ne_false
  intro hbl
  exact hav.2 (hasBlueU_oneTerm hl hb1 hblN hb hbl)

private theorem red_of_blue_div_l {k l N : Nat} {Δ : Nat → Bool}
    (hav : Avoiding k l N Δ) (hl : 1 ≤ l) {b : Nat}
    (hb1 : 1 ≤ b) (hblN : b * l ≤ N) (hbl : Δ (b * l) = false) :
    Δ b = true := by
  apply bool_eq_true_of_ne_false
  intro hb
  exact hav.2 (hasBlueU_oneTerm hl hb1 hblN hb hbl)

/-- Symmetric shift: if `b ∈ B`, `1 ≤ m < l`, `m % 2 = l % 2`, `b*(l+m) ≤ N`,
    then `b*(l-m)` and `b*(l+m)` cannot both be Blue. -/
private theorem symShift_not_both_blue {k l N : Nat} {Δ : Nat → Bool}
    (hav : Avoiding k l N Δ) {b m : Nat}
    (hb1 : 1 ≤ b) (hm1 : 1 ≤ m) (hml : m < l) (hpar : m % 2 = l % 2)
    (hhi : b * (l + m) ≤ N) (hb : Δ b = false)
    (hlo_c : Δ (b * (l - m)) = false) (hhi_c : Δ (b * (l + m)) = false) :
    False := by
  apply hav.2
  have h1 : (l - m) / 2 + (l + m) / 2 = l := by omega
  have h2 : 2 * ((l - m) / 2) = l - m := by omega
  have h3 : 2 * ((l + m) / 2) = l + m := by omega
  have hlo1 : 1 ≤ b * (l - m) := Nat.le_trans hb1 (Nat.le_mul_of_pos_right b (by omega))
  have hhi1 : 1 ≤ b * (l + m) := Nat.le_trans hb1 (Nat.le_mul_of_pos_right b (by omega))
  have hbN : b ≤ N := Nat.le_trans (Nat.le_mul_of_pos_right b (by omega)) hhi
  have hloN : b * (l - m) ≤ N := Nat.le_trans (Nat.mul_le_mul_left b (by omega)) hhi
  refine hasBlueU_twoTerm h1 hb1 hbN hb hlo1 hloN hlo_c hhi1 hhi hhi_c ?_
  let u := (l - m) / 2
  let v := (l + m) / 2
  have hu2 : 2 * u = l - m := h2
  have hv2 : 2 * v = l + m := h3
  have heq_uv : u * (l + m) + v * (l - m) = (l - m) * (l + m) := by
    rw [← hu2, ← hv2]
    have t1 : u * (2 * v) = 2 * (u * v) := by
      rw [← Nat.mul_assoc, Nat.mul_comm u 2, Nat.mul_assoc]
    have t2 : v * (2 * u) = 2 * (u * v) := by
      rw [← Nat.mul_assoc, Nat.mul_comm v 2, Nat.mul_assoc, Nat.mul_comm v u]
    have t3 : (2 * u) * (2 * v) = 4 * (u * v) := by
      rw [Nat.mul_assoc 2 u (2 * v), ← Nat.mul_assoc u 2 v, Nat.mul_comm u 2,
          Nat.mul_assoc 2 u v, ← Nat.mul_assoc 2 2 (u * v)]
    rw [t1, t2, t3]
    omega
  have heq_inner :
      u * (b * (l + m)) + v * (b * (l - m)) = b * ((l - m) * (l + m)) := by
    have ha : u * (b * (l + m)) = b * (u * (l + m)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm u b, Nat.mul_assoc]
    have hb' : v * (b * (l - m)) = b * (v * (l - m)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm v b, Nat.mul_assoc]
    rw [ha, hb', ← Nat.mul_add, heq_uv]
  change b * (u * (b * (l + m)) + v * (b * (l - m))) = b * (l - m) * (b * (l + m))
  rw [heq_inner]
  calc
    b * (b * ((l - m) * (l + m)))
        = b * ((b * (l - m)) * (l + m)) := by rw [← Nat.mul_assoc b (l - m) (l + m)]
    _   = (b * (b * (l - m))) * (l + m) := (Nat.mul_assoc _ _ _).symm
    _   = (b * (l - m) * b) * (l + m) := by rw [Nat.mul_comm b (b * (l - m))]
    _   = b * (l - m) * (b * (l + m)) := Nat.mul_assoc _ _ _

/-- Symmetric shift contradiction from a list of `k - 1` Red elements summing to `b * m`. -/
private theorem symShift_contra_list {k l N : Nat} {Δ : Nat → Bool}
    (hav : Avoiding k l N Δ) (hk : 2 ≤ k) {b m : Nat}
    (hb1 : 1 ≤ b) (hm1 : 1 ≤ m) (hml : m < l) (hpar : m % 2 = l % 2)
    (hhi : b * (l + m) ≤ N) (hb : Δ b = false)
    (xs : List Nat) (hxs_len : xs.length = k - 1)
    (hxs_red : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ N ∧ Δ x = true)
    (hxs_sum : xs.sum = b * m) :
    False := by
  have hblN : b * l ≤ N := Nat.le_trans (Nat.mul_le_mul_left b (by omega)) hhi
  have hbl_red : Δ (b * l) = true := red_of_blue_mul_l hav (by omega) hb1 hblN hb
  have hlo_blue : Δ (b * (l - m)) = false := by
    apply bool_eq_false_of_ne_true
    intro hlo_red
    apply hav.1
    refine ⟨b * (l - m) :: xs, b * l, ?_, ?_,
      Nat.le_trans hb1 (Nat.le_mul_of_pos_right b (by omega)), hblN, hbl_red, ?_⟩
    · simp [hxs_len]; omega
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨Nat.le_trans hb1 (Nat.le_mul_of_pos_right b (by omega)),
               Nat.le_trans (Nat.mul_le_mul_left b (by omega)) hhi, hlo_red⟩
      · exact hxs_red x hx
    · simp only [List.sum_cons, hxs_sum]
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hml)]
  have hhi_blue : Δ (b * (l + m)) = false := by
    apply bool_eq_false_of_ne_true
    intro hhi_red
    apply hav.1
    refine ⟨b * l :: xs, b * (l + m), ?_, ?_,
      Nat.le_trans hb1 (Nat.le_mul_of_pos_right b (by omega)), hhi, hhi_red, ?_⟩
    · simp [hxs_len]; omega
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨Nat.le_trans hb1 (Nat.le_mul_of_pos_right b (by omega)), hblN, hbl_red⟩
      · exact hxs_red x hx
    · simp only [List.sum_cons, hxs_sum]
      rw [← Nat.mul_add]
  exact symShift_not_both_blue hav hb1 hm1 hml hpar hhi hb hlo_blue hhi_blue

/-- Unified 2-term `U_l` identity: for `b = q * v` in Blue, `u ≥ 1`, `a ≥ 1`, `u * a < l`,
    `u*a / (q*v*(u+v)*a) + (l - u*a) / (q*(u+v)*(l - u*a)) = 1 / (q*v)`. -/
private theorem unified_not_both_blue {k l N : Nat} {Δ : Nat → Bool}
    (hav : Avoiding k l N Δ) {q v u a : Nat}
    (hq : 1 ≤ q) (hv : 1 ≤ v) (hu : 1 ≤ u) (ha : 1 ≤ a) (hua : u * a < l)
    (hxN : q * v * (u + v) * a ≤ N)
    (hyN : q * (u + v) * (l - u * a) ≤ N)
    (hb : Δ (q * v) = false)
    (hx : Δ (q * v * (u + v) * a) = false)
    (hy : Δ (q * (u + v) * (l - u * a)) = false) :
    False := by
  apply hav.2
  have hc : u * a + (l - u * a) = l := Nat.add_sub_of_le (Nat.le_of_lt hua)
  have hb1 : 1 ≤ q * v := Nat.mul_pos hq hv
  have hbN : q * v ≤ N := by
    have hle1 : q * v ≤ q * v * (u + v) := Nat.le_mul_of_pos_right _ (by omega)
    have hle2 : q * v * (u + v) ≤ q * v * (u + v) * a := Nat.le_mul_of_pos_right _ ha
    exact Nat.le_trans (Nat.le_trans hle1 hle2) hxN
  have hx1 : 1 ≤ q * v * (u + v) * a :=
    Nat.mul_pos (Nat.mul_pos hb1 (by omega)) ha
  have hy1 : 1 ≤ q * (u + v) * (l - u * a) :=
    Nat.mul_pos (Nat.mul_pos hq (by omega)) (by omega)
  refine hasBlueU_twoTerm hc hb1 hbN hb hx1 hxN hx hy1 hyN hy ?_
  let c2 := l - u * a
  let B := q * (u + v)
  have h1 : u * a * (B * c2) = u * (B * a * c2) := by
    rw [Nat.mul_assoc u a (B * c2)]
    congr 1
    rw [← Nat.mul_assoc a B c2, Nat.mul_comm a B]
  have h2 : c2 * (q * v * (u + v) * a) = v * (B * a * c2) := by
    have s1 : q * v * (u + v) * a = v * (B * a) := by
      change q * v * (u + v) * a = v * (q * (u + v) * a)
      rw [Nat.mul_comm q v, Nat.mul_assoc v q (u + v), Nat.mul_assoc v (q * (u + v)) a]
    rw [s1, Nat.mul_comm c2, Nat.mul_assoc v]
  change q * v * (u * a * (B * c2) + c2 * (q * v * (u + v) * a)) =
    q * v * (u + v) * a * (B * c2)
  rw [h1, h2, ← Nat.add_mul, ← Nat.mul_assoc (q * v) (u + v)]
  have s : B * a * c2 = a * (B * c2) := by
    rw [Nat.mul_comm B a, Nat.mul_assoc]
  rw [s, ← Nat.mul_assoc (q * v * (u + v)) a]

/-- `b = 2` doubling identity: for `l < x < 2 * l` and `2 * x ≤ N`,
    `(x - l) / x + (2 * l - x) / (2 * x) = 1 / 2`. -/
private theorem double_not_both_blue {k l N : Nat} {Δ : Nat → Bool}
    (hav : Avoiding k l N Δ) {x : Nat}
    (hlx : l < x) (hx2l : x < 2 * l) (h2xN : 2 * x ≤ N)
    (h2 : Δ 2 = false) (hx : Δ x = false) (h2x : Δ (2 * x) = false) :
    False := by
  apply hav.2
  have hc : (x - l) + (2 * l - x) = l := by omega
  have h2N : 2 ≤ N := by omega
  have hx1 : 1 ≤ x := by omega
  have hxN : x ≤ N := by omega
  have h2x1 : 1 ≤ 2 * x := by omega
  refine hasBlueU_twoTerm hc (by omega) h2N h2 hx1 hxN hx h2x1 h2xN h2x ?_
  have hsum : (x - l) * (2 * x) + (2 * l - x) * x = x * x := by
    have h1 : (x - l) * (2 * x) = (2 * (x - l)) * x := by
      rw [← Nat.mul_assoc, Nat.mul_comm (x - l) 2]
    rw [h1, ← Nat.add_mul]
    have h2' : 2 * (x - l) + (2 * l - x) = x := by omega
    rw [h2']
  rw [hsum, Nat.mul_comm x (2 * x), Nat.mul_assoc]

/-- Even-Straddle Lemma: when `1 ∈ R` and `2 ∈ B`, no `R_0 ∈ [2*l + k + 1, N - (k - 1)]`
    with `R_0 + (k - 1) < 4 * l` and `R_0 % 2 = (k - 1) % 2` can be Red. -/
private theorem evenStraddle_blue {k l N : Nat} {Δ : Nat → Bool}
    (hav : Avoiding k l N Δ) (hk : 2 ≤ k) (h1N : 1 ≤ N)
    (h1 : Δ 1 = true) (h2 : Δ 2 = false) {R0 : Nat}
    (hlo : 2 * l + k + 1 ≤ R0) (hhiN : R0 + (k - 1) ≤ N)
    (hhi4l : R0 + (k - 1) < 4 * l) (hpar : R0 % 2 = (k - 1) % 2) :
    Δ R0 = false := by
  apply bool_eq_false_of_ne_true
  intro hR0
  have hsub_blue : Δ (R0 - (k - 1)) = false :=
    blue_of_shift_sub hav (by omega) (by omega) h1N h1 (by omega) (by omega) hR0 (by omega)
  have hadd_blue : Δ (R0 + (k - 1)) = false := by
    have h := blue_of_shift_add hav (by omega) (by omega) h1N h1 (by omega) (by omega) hR0
    simpa [Nat.mul_one, Nat.add_comm] using h
  let x1 := (R0 - (k - 1)) / 2
  let x2 := (R0 + (k - 1)) / 2
  have hx1_eq : 2 * x1 = R0 - (k - 1) := by omega
  have hx2_eq : 2 * x2 = R0 + (k - 1) := by omega
  have hx1_red : Δ x1 = true := by
    apply bool_eq_true_of_ne_false
    intro hx1_b
    exact double_not_both_blue hav (by omega) (by omega) (by omega) h2 hx1_b (by rwa [hx1_eq])
  have hx2_red : Δ x2 = true := by
    apply bool_eq_true_of_ne_false
    intro hx2_b
    exact double_not_both_blue hav (by omega) (by omega) (by omega) h2 hx2_b (by rwa [hx2_eq])
  have hx2_blue : Δ x2 = false := by
    have h := blue_of_shift_add hav (by omega) (by omega) h1N h1 (by omega) (by omega) hx1_red
    have heq : (k - 1) * 1 + x1 = x2 := by omega
    rwa [heq] at h
  rw [hx2_red] at hx2_blue
  cases hx2_blue

/-- If `{1, ..., b - 1}` are all Red, then every `S ∈ [m, m * (b - 1)]` is the sum of
    `m` Red elements in `[1, b - 1]`. -/
private theorem exists_red_sum_interval {N b : Nat} {Δ : Nat → Bool}
    (hb : 2 ≤ b) (hbN : b - 1 ≤ N)
    (hall : ∀ x, 1 ≤ x → x < b → Δ x = true) :
    ∀ m S : Nat, m ≤ S → S ≤ m * (b - 1) →
      ∃ xs : List Nat, xs.length = m ∧
        (∀ x ∈ xs, 1 ≤ x ∧ x ≤ N ∧ Δ x = true) ∧ xs.sum = S := by
  intro m
  induction m with
  | zero =>
    intro S hlo hhi
    have hS : S = 0 := by omega
    subst hS
    exact ⟨[], rfl, by simp, rfl⟩
  | succ m ih =>
    intro S hlo hhi
    have hm_le_prod : m ≤ m * (b - 1) := Nat.le_mul_of_pos_right m (by omega)
    have hmul_succ : (m + 1) * (b - 1) = m * (b - 1) + (b - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    let x := if S ≤ m * (b - 1) + 1 then 1 else S - m * (b - 1)
    have hx_lo : 1 ≤ x := by dsimp [x]; split <;> omega
    have hx_lt : x < b := by dsimp [x]; split <;> omega
    have hrem_lo : m ≤ S - x := by dsimp [x]; split <;> omega
    have hrem_hi : S - x ≤ m * (b - 1) := by dsimp [x]; split <;> omega
    rcases ih (S - x) hrem_lo hrem_hi with ⟨xs, hlen, hred, hsum⟩
    refine ⟨x :: xs, by simp [hlen], ?_, ?_⟩
    · intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨hx_lo, by omega, hall x hx_lo hx_lt⟩
      · exact hred z hz
    · simp only [List.sum_cons, hsum]
      dsimp [x]; split <;> omega

/-! ## Section 3: Case 1 (`Δ(1) = Blue`) -/

private theorem case1_contra {k l : Nat} {Δ : Nat → Bool}
    (hk : 2 ≤ k) (hl : k ^ 3 + 12 * k ^ 2 + 10 ≤ l)
    (hav : Avoiding k l ((k + 1) * l) Δ) (h1 : Δ 1 = false) :
    False := by
  let N := (k + 1) * l
  have hk2_eq : k ^ 2 = k * k := by rw [Nat.pow_two]
  have hk3_eq : k ^ 3 = k * k * k := by rw [Nat.pow_succ, Nat.pow_two]
  have hk2_le : k * k ≤ l := by omega
  have hl_pos : 1 ≤ l := by omega
  have h1N : 1 ≤ N := by
    have : 1 * 1 ≤ (k + 1) * l := Nat.mul_le_mul (by omega) hl_pos
    exact this
  have hlN : l ≤ N := by
    have : 1 * l ≤ (k + 1) * l := Nat.mul_le_mul_right l (by omega)
    simpa [N] using this
  have hklN : k * l ≤ N := Nat.mul_le_mul_right l (by omega)
  have h2lN : 2 * l ≤ N := Nat.mul_le_mul_right l (by omega)
  have h3lN : 3 * l ≤ N := Nat.mul_le_mul_right l (by omega)
  have hl_red : Δ l = true := by
    simpa [Nat.one_mul] using red_of_blue_mul_l hav hl_pos (by omega) (by simpa using hlN) h1
  have hkl_blue : Δ (k * l) = false :=
    blue_of_k_mul_red hav (by omega) hl_pos hklN hl_red
  have hk_red : Δ k = true :=
    red_of_blue_div_l hav hl_pos (by omega) hklN hkl_blue
  have hkk_blue : Δ (k * k) = false :=
    blue_of_k_mul_red hav (by omega) (by omega) (Nat.le_trans hk2_le hlN) hk_red
  have hk_le_N : k ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_mul_self k) hk2_le) hlN

  -- Subcase 1A: l is even
  by_cases hl_even : l % 2 = 0
  · let m := (k - 1) * k
    have hm1 : 1 ≤ m := Nat.mul_pos (by omega) (by omega)
    have hml : m < l := by
      have : (k - 1) * k < k * k := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    have hm_even : m % 2 = 0 := by
      by_cases hke : k % 2 = 0
      · dsimp [m]; rw [Nat.mul_mod, hke]; simp
      · have hkm1 : (k - 1) % 2 = 0 := by omega
        dsimp [m]; rw [Nat.mul_mod, hkm1]; simp
    have hhi : 1 * (l + m) ≤ N := by omega
    refine symShift_contra_list hav hk (by omega) hm1 hml (by omega) hhi h1
      (List.replicate (k - 1) k) List.length_replicate ?_ ?_
    · intro x hx
      rw [List.mem_replicate] at hx
      rcases hx with ⟨_, rfl⟩
      exact ⟨by omega, hk_le_N, hk_red⟩
    · rw [sum_replicate]; simp [m]

  -- Subcase 1B & 1C: l is odd
  · have hl_odd : l % 2 = 1 := by omega
    have hforce_blue : ∀ r, 1 ≤ r → r + k * k ≤ l → ((k - 2) * k + r) % 2 = 1 → Δ r = false := by
      intro r hr1 hrhi hrpar
      apply bool_eq_false_of_ne_true
      intro hr_red
      let m := (k - 2) * k + r
      have hm1 : 1 ≤ m := by omega
      have hml : m < l := by
        have h1' : (k - 2) * k < k * k := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      have hhi : 1 * (l + m) ≤ N := by omega
      refine symShift_contra_list hav hk (by omega) hm1 hml (by omega) hhi h1
        (r :: List.replicate (k - 2) k) ?_ ?_ ?_
      · simp; omega
      · intro x hx
        simp only [List.mem_cons, List.mem_replicate] at hx
        rcases hx with rfl | ⟨_, rfl⟩
        · exact ⟨hr1, by omega, hr_red⟩
        · exact ⟨by omega, hk_le_N, hk_red⟩
      · rw [List.sum_cons, sum_replicate, Nat.add_comm]; simp [m]

    by_cases hk_odd : k % 2 = 1
    · -- Subcase 1B: l odd, k odd. Every even r ≤ l - k^2 is Blue.
      have heven_blue : ∀ r, 1 ≤ r → r + k * k ≤ l → r % 2 = 0 → Δ r = false := by
        intro r hr1 hrhi hreven
        apply hforce_blue r hr1 hrhi
        have hk2_odd : ((k - 2) * k) % 2 = 1 := by
          have : (k - 2) % 2 = 1 := by omega
          rw [Nat.mul_mod, this, hk_odd]
        omega
      have h2_blue : Δ 2 = false := heven_blue 2 (by omega) (by omega) (by omega)
      have h2l_red : Δ (2 * l) = true := red_of_blue_mul_l hav hl_pos (by omega) h2lN h2_blue
      let a := (k - 1) * k / 2
      have h2a_eq : 2 * a = (k - 1) * k := by
        have h1' : (k - 1) % 2 = 0 := by omega
        have h2' : ((k - 1) * k) % 2 = 0 := by rw [Nat.mul_mod, h1']; simp
        omega
      have ha1 : 1 ≤ a := by
        have : 1 * 2 ≤ (k - 1) * k := Nat.mul_le_mul (by omega) (by omega)
        omega
      have h2a_hi : 2 * a + k * k ≤ l := by
        have h1' : (k - 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
        omega
      have h2a_blue : Δ (2 * a) = false := heven_blue (2 * a) (by omega) h2a_hi (by omega)
      have h2la_red : Δ (2 * (l - a)) = true := by
        apply bool_eq_true_of_ne_false
        intro h2la_b
        exact unified_not_both_blue hav (q := 1) (v := 1) (u := 1) (a := a)
          (by omega) (by omega) (by omega) ha1 (by omega)
          (by omega) (by omega) (by simpa using h1)
          (by simpa [Nat.one_mul, Nat.mul_one] using h2a_blue)
          (by simpa [Nat.one_mul, Nat.mul_one] using h2la_b)
      have h2la_blue : Δ (2 * (l - a)) = false :=
        blue_of_shift_sub hav (by omega) (by omega) hk_le_N hk_red (by omega) h2lN h2l_red (by omega)
      rw [h2la_red] at h2la_blue
      cases h2la_blue

    · -- Subcase 1C: l odd, k even. Every odd r ≤ l - k^2 is Blue.
      have hk_even : k % 2 = 0 := by omega
      have hodd_blue : ∀ r, 1 ≤ r → r + k * k ≤ l → r % 2 = 1 → Δ r = false := by
        intro r hr1 hrhi hrodd
        apply hforce_blue r hr1 hrhi
        have hk2_even : ((k - 2) * k) % 2 = 0 := by
          rw [Nat.mul_mod, hk_even]; simp
        omega
      have h3_blue : Δ 3 = false := hodd_blue 3 (by omega) (by omega) (by omega)
      have h3l_red : Δ (3 * l) = true := red_of_blue_mul_l hav hl_pos (by omega) h3lN h3_blue
      have h3la_red : ∀ a, 1 ≤ a → a % 2 = 1 → 3 * a + k * k ≤ l → Δ (3 * (l - 2 * a)) = true := by
        intro a ha1 haodd hahi
        have h3a_blue : Δ (3 * a) = false := hodd_blue (3 * a) (by omega) hahi (by omega)
        apply bool_eq_true_of_ne_false
        intro h3la_b
        exact unified_not_both_blue hav (q := 1) (v := 1) (u := 2) (a := a)
          (by omega) (by omega) (by omega) ha1 (by omega)
          (by omega) (by omega) (by simpa using h1)
          (by simpa [Nat.one_mul, Nat.mul_one] using h3a_blue)
          (by simpa [Nat.one_mul, Nat.mul_one] using h3la_b)
      have hex_r0 : ∃ r0, 1 ≤ r0 ∧ r0 ≤ 2 * (k * k) ∧ Δ r0 = true ∧ ((k - 1) * r0) % 6 = 0 := by
        by_cases hk6 : ((k - 1) * k) % 6 = 0
        · refine ⟨k, by omega, ?_, hk_red, hk6⟩
          have : k ≤ k * k := Nat.le_mul_self k
          omega
        · have hk_mod6 : k % 6 = 2 := by
            have h024 : k % 6 = 0 ∨ k % 6 = 2 ∨ k % 6 = 4 := by omega
            rcases h024 with h0 | h2' | h4
            · exfalso; apply hk6; rw [Nat.mul_mod, h0]; simp
            · exact h2'
            · exfalso; apply hk6
              have hkm : (k - 1) % 6 = 3 := by omega
              rw [Nat.mul_mod, hkm, h4]
          have hkk_even : (k * k) % 2 = 0 := by rw [Nat.mul_mod, hk_even]
          have hm1_odd : (l - k * k) % 2 = 1 := by omega
          have hkk_pos : 1 ≤ k * k := Nat.mul_pos (by omega) (by omega)
          have h2lkk_red : Δ (2 * l - k * k) = true := by
            apply bool_eq_true_of_ne_false
            intro h2lkk_b
            exact symShift_not_both_blue hav (b := 1) (m := l - k * k)
              (by omega) (by omega) (by omega) (by omega) (by omega) h1
              (by simpa [Nat.one_mul, show l - (l - k * k) = k * k by omega] using hkk_blue)
              (by simpa [Nat.one_mul, show l + (l - k * k) = 2 * l - k * k by omega] using h2lkk_b)
          let r0 := 2 * (k * k) - k
          have hr0_ge : 1 ≤ r0 := by
            have : k ≤ k * k := Nat.le_mul_self k
            omega
          have hr0_le : r0 ≤ 2 * (k * k) := by omega
          have h2lr0_blue : Δ (2 * l - r0) = false :=
            blue_of_shift_sub hav (by omega) (by omega) hk_le_N hk_red (by omega) (by omega) h2lkk_red
              (by
                have h1' : (k - 1) * k + k = k * k := by
                  rw [← Nat.succ_mul]; congr 1; omega
                omega)
          have hr0_even : r0 % 2 = 0 := by omega
          have hr0_red : Δ r0 = true := by
            apply bool_eq_true_of_ne_false
            intro hr0_b
            exact symShift_not_both_blue hav (b := 1) (m := l - r0)
              (by omega) (by omega) (by omega) (by omega) (by omega) h1
              (by simpa [Nat.one_mul, show l - (l - r0) = r0 by omega] using hr0_b)
              (by simpa [Nat.one_mul, show l + (l - r0) = 2 * l - r0 by omega] using h2lr0_blue)
          have hr0_mod6 : r0 % 6 = 0 := by
            have hkk6 : (k * k) % 6 = 4 := by rw [Nat.mul_mod, hk_mod6]
            have h1' : k ≤ 2 * (k * k) := by
              have : k ≤ k * k := Nat.le_mul_self k
              omega
            omega
          have hS6 : ((k - 1) * r0) % 6 = 0 := by
            rw [Nat.mul_mod, hr0_mod6]; simp
          exact ⟨r0, hr0_ge, hr0_le, hr0_red, hS6⟩

      rcases hex_r0 with ⟨r0, hr0_1, hr0_hi, hr0_red, hS6⟩
      let S := (k - 1) * r0
      let q := S / 6
      have hS_eq : 6 * q = S := by omega
      have hS_pos : 1 ≤ S := Nat.mul_pos (by omega) hr0_1
      have hq_pos : 1 ≤ q := by omega
      have hS_bound : S ≤ 2 * k ^ 3 := by
        have h1' : (k - 1) * r0 ≤ k * (2 * (k * k)) := Nat.mul_le_mul (by omega) hr0_hi
        have h2' : k * (2 * (k * k)) = 2 * (k * k * k) := by
          rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc, Nat.mul_assoc]
        omega
      have hr0_N : r0 ≤ N := by omega
      by_cases hq_odd : q % 2 = 1
      · have h3q_hi : 3 * q + k * k ≤ l := by omega
        have hR : Δ (3 * (l - 2 * q)) = true := h3la_red q hq_pos hq_odd h3q_hi
        have hB : Δ (3 * (l - 2 * q)) = false :=
          blue_of_shift_sub hav (by omega) hr0_1 hr0_N hr0_red (by omega) h3lN h3l_red (by omega)
        rw [hR] at hB
        cases hB
      · let a := q + 1
        have ha_odd : a % 2 = 1 := by omega
        have h3a_hi : 3 * a + k * k ≤ l := by omega
        have hR1 : Δ (3 * (l - 2)) = true := by
          simpa using h3la_red 1 (by omega) (by omega) (by omega)
        have hR2 : Δ (3 * (l - 2 * a)) = true := h3la_red a (by omega) ha_odd h3a_hi
        have hB : Δ (3 * (l - 2 * a)) = false :=
          blue_of_shift_sub hav (by omega) hr0_1 hr0_N hr0_red (by omega) (by omega) hR1 (by omega)
        rw [hR2] at hB
        cases hB

/-! ## Section 4: Case 2 (`Δ(1) = Red`) -/

/-- Helper: Case 2 with `b = 2` (`1 ∈ R`, `2 ∈ B`). -/
private theorem case2_b2_contra {k l : Nat} {Δ : Nat → Bool}
    (hk : 2 ≤ k) (hl : k ^ 3 + 12 * k ^ 2 + 10 ≤ l)
    (hav : Avoiding k l ((k + 1) * l) Δ)
    (h1 : Δ 1 = true) (h2 : Δ 2 = false) :
    False := by
  let N := (k + 1) * l
  have hk2_eq : k ^ 2 = k * k := by rw [Nat.pow_two]
  have hk3_eq : k ^ 3 = k * k * k := by rw [Nat.pow_succ, Nat.pow_two]
  have hk2_le : 12 * (k * k) + 10 ≤ l := by omega
  have h1N : 1 ≤ N := by
    have : 1 * 1 ≤ (k + 1) * l := Nat.mul_le_mul (by omega) (by omega)
    exact this
  have h3lN : 3 * l ≤ N := Nat.mul_le_mul_right l (by omega)

  have hmod4_blue : ∀ r, 1 ≤ r → r + k ≤ l → (k - 2 + r) % 4 = (2 * l) % 4 → Δ r = false := by
    intro r hr1 hrhi hmod
    apply bool_eq_false_of_ne_true
    intro hr_red
    let m := (k - 2 + r) / 2
    have h2m : 2 * m = k - 2 + r := by omega
    have hm1 : 1 ≤ m := by omega
    have hml : m < l := by omega
    have hpar : m % 2 = l % 2 := by omega
    have hhi : 2 * (l + m) ≤ N := by omega
    refine symShift_contra_list hav hk (by omega) hm1 hml hpar hhi h2
      (r :: List.replicate (k - 2) 1) ?_ ?_ ?_
    · simp; omega
    · intro x hx
      simp only [List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩
      · exact ⟨hr1, by omega, hr_red⟩
      · exact ⟨by omega, h1N, h1⟩
    · rw [List.sum_cons, sum_replicate, Nat.mul_one, Nat.add_comm, h2m]

  have hu6_red : ∀ a, 1 ≤ a → 6 * a ≤ N → a < l → Δ (6 * a) = false → Δ (3 * (l - a)) = true := by
    intro a ha1 h6aN hal h6a_b
    apply bool_eq_true_of_ne_false
    intro h3la_b
    exact unified_not_both_blue hav (q := 1) (v := 2) (u := 1) (a := a)
      (by omega) (by omega) (by omega) ha1 (by omega)
      (by omega) (by omega) (by simpa using h2)
      (by simpa [Nat.one_mul] using h6a_b)
      (by simpa [Nat.one_mul] using h3la_b)

  have hu6_rev : ∀ a, 1 ≤ a → 6 * a ≤ N → a < l → Δ (3 * (l - a)) = false → Δ (6 * a) = true := by
    intro a ha1 h6aN hal h3la_b
    apply bool_eq_true_of_ne_false
    intro h6a_b
    exact unified_not_both_blue hav (q := 1) (v := 2) (u := 1) (a := a)
      (by omega) (by omega) (by omega) ha1 (by omega)
      (by omega) (by omega) (by simpa using h2)
      (by simpa [Nat.one_mul] using h6a_b)
      (by simpa [Nat.one_mul] using h3la_b)

  have hk_le_kk : k ≤ k * k := Nat.le_mul_self k
  have hk_lin : 12 * k + 10 ≤ l := by omega
  have hkk_lin : 12 * (k * k) + 10 ≤ l := by omega
  have h3l_le_N : 3 * l ≤ N := h3lN

  by_cases hk_even : k % 2 = 0
  · have hex_p0 : ∃ p0 : Nat, (p0 = 0 ∨ p0 = 1) ∧
        (∀ a, a % 2 = p0 → (k - 2 + 6 * a) % 4 = (2 * l) % 4) := by
      by_cases h0 : (k - 2) % 4 = (2 * l) % 4
      · exact ⟨0, Or.inl rfl, fun a ha => by omega⟩
      · exact ⟨1, Or.inr rfl, fun a ha => by omega⟩
    rcases hex_p0 with ⟨p0, hp0_01, hp0_mod⟩
    have h3la_of_p0 : ∀ a, 1 ≤ a → a % 2 = p0 → 6 * a + k ≤ l → Δ (3 * (l - a)) = true := by
      intro a ha1 hap0 hahi
      have h6a_b : Δ (6 * a) = false := hmod4_blue (6 * a) (by omega) hahi (hp0_mod a hap0)
      exact hu6_red a ha1 (by omega) (by omega) h6a_b

    by_cases hpar_lp0 : (l - p0) % 2 = 1
    · have hex_a : ∃ a, k ≤ a ∧ a ≤ k + 1 ∧ a % 2 = p0 := by
        rcases hp0_01 with rfl | rfl
        · exact ⟨k, by omega, by omega, by omega⟩
        · exact ⟨k + 1, by omega, by omega, by omega⟩
      rcases hex_a with ⟨a, ha_lo, ha_hi, ha_p0⟩
      have hR : Δ (3 * (l - a)) = true := h3la_of_p0 a (by omega) ha_p0 (by omega)
      have hB : Δ (3 * (l - a)) = false :=
        evenStraddle_blue hav hk h1N h1 h2 (by omega) (by omega) (by omega) (by omega)
      rw [hR] at hB
      cases hB
    · have hex_a0 : ∃ a0 a1, k ≤ a0 ∧ a0 ≤ k + 1 ∧ (l - a0) % 2 = 1 ∧
          1 ≤ a1 ∧ a1 ≤ 2 ∧ a1 % 2 = p0 := by
        rcases hp0_01 with rfl | rfl
        · exact ⟨k + 1, 2, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨k, 1, by omega, by omega, by omega, by omega, by omega, by omega⟩
      rcases hex_a0 with ⟨a0, a1, ha0_lo, ha0_hi, hla0_odd, ha1_lo, ha1_hi, ha1_p0⟩
      have h3la0_blue : Δ (3 * (l - a0)) = false :=
        evenStraddle_blue hav hk h1N h1 h2 (by omega) (by omega) (by omega) (by omega)
      have h6a0_red : Δ (6 * a0) = true := hu6_rev a0 (by omega) (by omega) (by omega) h3la0_blue
      let a2 := a1 + 2 * (k - 1) * a0
      have ha2_p0 : a2 % 2 = p0 := by
        dsimp [a2]
        rw [Nat.mul_assoc 2 (k - 1) a0]
        omega
      have hkm1_a0 : (k - 1) * a0 ≤ k * k := by
        have hsub : (k - 1) * (k + 1) ≤ k * k := by
          have hmul : (k - 1) * (k + 1) + 1 = k * k := by
            rw [Nat.mul_add, Nat.mul_one]
            have : (k - 1) * k + k = k * k := by rw [← Nat.succ_mul]; congr 1; omega
            omega
          omega
        exact Nat.le_trans (Nat.mul_le_mul_left (k - 1) ha0_hi) hsub
      have ha2_bound : 6 * a2 + k ≤ l := by
        have h2mul : 2 * (k - 1) * a0 = 2 * ((k - 1) * a0) := Nat.mul_assoc 2 (k - 1) a0
        have h12 : 6 * a2 ≤ 12 + 12 * (k * k) := by
          dsimp [a2]; omega
        have hk3_ge : 8 ≤ k * k * k := by
          have : 2 * 2 ≤ k * k := Nat.mul_le_mul hk hk
          have : 4 * 2 ≤ (k * k) * k := Nat.mul_le_mul this hk
          omega
        have hkk_ge4 : 4 ≤ k * k := Nat.mul_le_mul hk hk
        have hk_le_k3 : k + 12 ≤ k * k * k + 10 := by
          have : k ≤ k * k := hk_le_kk
          have h2k2 : 2 * (k * k) ≤ k * k * k := by
            rw [Nat.mul_comm (k * k) k]; exact Nat.mul_le_mul_right (k * k) hk
          omega
        omega
      have hR1 : Δ (3 * (l - a1)) = true := h3la_of_p0 a1 ha1_lo ha1_p0 (by omega)
      have hR2 : Δ (3 * (l - a2)) = true := h3la_of_p0 a2 (by dsimp [a2]; omega) ha2_p0 ha2_bound
      have hB2 : Δ (3 * (l - a2)) = false :=
        blue_of_shift_sub hav (by omega) (by omega) (by omega) h6a0_red (by dsimp [a2]; omega) (by omega) hR1
          (by
            have hmul : (k - 1) * (6 * a0) = 3 * (2 * (k - 1) * a0) := by
              have s1 : (k - 1) * (6 * a0) = 6 * ((k - 1) * a0) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (k - 1) 6, Nat.mul_assoc]
              have s2 : 3 * (2 * (k - 1) * a0) = 6 * ((k - 1) * a0) := by
                rw [Nat.mul_assoc 2 (k - 1) a0, ← Nat.mul_assoc 3 2]
              rw [s1, s2]
            dsimp [a2]
            omega)
      rw [hR2] at hB2
      cases hB2

  · have hk_odd : k % 2 = 1 := by omega
    have hk3 : 3 ≤ k := by omega
    have h4lN : 4 * l ≤ N := Nat.mul_le_mul_right l (by omega)
    by_cases hsym_hit : ((k - 1) / 2) % 2 = l % 2
    · let m := (k - 1) / 2
      have h2m : 2 * m = k - 1 := by omega
      refine symShift_contra_list hav hk (by omega) (by omega) (by omega) hsym_hit (by omega) h2
        (List.replicate (k - 1) 1) List.length_replicate ?_ ?_
      · intro x hx
        rw [List.mem_replicate] at hx
        rcases hx with ⟨_, rfl⟩
        exact ⟨by omega, h1N, h1⟩
      · rw [sum_replicate, Nat.mul_one, h2m]
    · by_cases hl_even : l % 2 = 0
      · have h3_blue : Δ 3 = false := hmod4_blue 3 (by omega) (by omega) (by omega)
        have h3l_red : Δ (3 * l) = true := red_of_blue_mul_l hav (by omega) (by omega) h3lN h3_blue
        have h3l_blue : Δ (3 * l) = false :=
          evenStraddle_blue hav hk h1N h1 h2 (by omega) (by omega) (by omega) (by omega)
        rw [h3l_red] at h3l_blue
        cases h3l_blue
      · have hl_odd : l % 2 = 1 := by omega
        have h3l1_blue : Δ (3 * (l - 1)) = false :=
          evenStraddle_blue hav hk h1N h1 h2 (by omega) (by omega) (by omega) (by omega)
        have h3lk_blue : Δ (3 * (l - k)) = false :=
          evenStraddle_blue hav hk h1N h1 h2 (by omega) (by omega) (by omega) (by omega)
        have h6_red : Δ 6 = true := by
          simpa using hu6_rev 1 (by omega) (by omega) (by omega) h3l1_blue
        have h6k_red : Δ (6 * k) = true :=
          hu6_rev k (by omega) (by omega) (by omega) h3lk_blue
        have h6k_blue : Δ (6 * k) = false := by
          have h := blue_of_k_mul_red hav (by omega) (by omega) (by omega) h6_red
          rwa [Nat.mul_comm k 6] at h
        rw [h6k_red] at h6k_blue
        cases h6k_blue

/-- Helper: Case 2 with `k = 3`, `b = 3` (`1, 2 ∈ R`, `3 ∈ B`). -/
private theorem case2_k3_b3_contra {l : Nat} {Δ : Nat → Bool}
    (hl : 3 ^ 3 + 12 * 3 ^ 2 + 10 ≤ l)
    (hav : Avoiding 3 l (4 * l) Δ)
    (h1 : Δ 1 = true) (h2 : Δ 2 = true) (h3 : Δ 3 = false) :
    False := by
  let N := 4 * l
  have h1N : 1 ≤ N := by omega
  have h2N : 2 ≤ N := by omega
  have h4_blue : Δ 4 = false := by
    have h := blue_of_shift_add hav (by omega) (by omega) h1N h1 (by omega) (by omega) h2
    simpa using h
  have h4l_red : Δ (4 * l) = true := red_of_blue_mul_l hav (by omega) (by omega) (by omega) h4_blue
  have hu12_rev : ∀ a, 1 ≤ a → 12 * a ≤ N → a < l → Δ (4 * (l - a)) = false → Δ (12 * a) = true := by
    intro a ha1 h12aN hal h4la_b
    apply bool_eq_true_of_ne_false
    intro h12a_b
    exact unified_not_both_blue hav (q := 1) (v := 3) (u := 1) (a := a)
      (by omega) (by omega) (by omega) ha1 (by omega)
      (by omega) (by omega) (by simpa using h3)
      (by simpa [Nat.one_mul] using h12a_b)
      (by simpa [Nat.one_mul] using h4la_b)
  have hu12_fwd : ∀ a, 1 ≤ a → 12 * a ≤ N → a < l → Δ (12 * a) = false → Δ (4 * (l - a)) = true := by
    intro a ha1 h12aN hal h12a_b
    apply bool_eq_true_of_ne_false
    intro h4la_b
    exact unified_not_both_blue hav (q := 1) (v := 3) (u := 1) (a := a)
      (by omega) (by omega) (by omega) ha1 (by omega)
      (by omega) (by omega) (by simpa using h3)
      (by simpa [Nat.one_mul] using h12a_b)
      (by simpa [Nat.one_mul] using h4la_b)
  have h4l1_b : Δ (4 * (l - 1)) = false :=
    blue_of_shift_sub hav (by omega) (by omega) h2N h2 (by omega) (by omega) h4l_red (by omega)
  have h12_r : Δ 12 = true := by simpa using hu12_rev 1 (by omega) (by omega) (by omega) h4l1_b
  have h36_b : Δ 36 = false := by
    simpa using blue_of_k_mul_red hav (by omega) (by omega) (by omega) h12_r
  have h4l3_r : Δ (4 * (l - 3)) = true := hu12_fwd 3 (by omega) (by omega) (by omega) h36_b
  have h4l2_b : Δ (4 * (l - 2)) = false := by
    have h := blue_of_shift_add hav (by omega) (by omega) h2N h2 (by omega) (by omega) h4l3_r
    have heq : 2 * 2 + 4 * (l - 3) = 4 * (l - 2) := by omega
    rwa [heq] at h
  have h24_r : Δ 24 = true := by simpa using hu12_rev 2 (by omega) (by omega) (by omega) h4l2_b
  have h4l4_b : Δ (4 * (l - 4)) = false :=
    blue_of_shift_sub hav (by omega) (by omega) h2N h2 (by omega) (by omega) h4l3_r (by omega)
  have h48_r : Δ 48 = true := by simpa using hu12_rev 4 (by omega) (by omega) (by omega) h4l4_b
  have h48_b : Δ 48 = false := by
    have h := blue_of_shift_add hav (by omega) (by omega) (by omega) h12_r (by omega) (by omega) h24_r
    simpa using h
  rw [h48_r] at h48_b
  cases h48_b

/-- Helper: Case 2 with `k = 5`, `b = 3` (`1, 2 ∈ R`, `3 ∈ B`). -/
private theorem case2_k5_b3_contra {l : Nat} {Δ : Nat → Bool}
    (hl : 5 ^ 3 + 12 * 5 ^ 2 + 10 ≤ l)
    (hav : Avoiding 5 l (6 * l) Δ)
    (h1 : Δ 1 = true) (h2 : Δ 2 = true) (h3 : Δ 3 = false) :
    False := by
  have h6_blue : Δ 6 = false := by
    have h := blue_of_shift_add hav (by omega) (by omega) (by omega) h1 (by omega) (by omega) h2
    simpa using h
  have h6l_red : Δ (6 * l) = true := red_of_blue_mul_l hav (by omega) (by omega) (by omega) h6_blue
  have h6l1_blue : Δ (6 * (l - 1)) = false := by
    apply bool_eq_false_of_ne_true
    intro h6l1_r
    apply hav.1
    refine ⟨[1, 1, 2, 2, 6 * (l - 1)], 6 * l, rfl, ?_, by omega, by omega, h6l_red, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by omega, by omega, h1⟩
      · exact ⟨by omega, by omega, h1⟩
      · exact ⟨by omega, by omega, h2⟩
      · exact ⟨by omega, by omega, h2⟩
      · exact ⟨by omega, by omega, h6l1_r⟩
    · simp; omega
  exact unified_not_both_blue hav (q := 3) (v := 1) (u := 1) (a := 1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by simpa using h3)
    (by simpa using h6_blue)
    (by simpa using h6l1_blue)

/-- Find the smallest Blue integer `b ∈ [2, k]` when `Δ 1 = true` and `Δ k = false`. -/
private theorem exists_min_blue {k : Nat} {Δ : Nat → Bool}
    (hk : 2 ≤ k) (h1 : Δ 1 = true) (hk_b : Δ k = false) :
    ∃ b, 2 ≤ b ∧ b ≤ k ∧ Δ b = false ∧ (∀ x, 1 ≤ x → x < b → Δ x = true) := by
  suffices h : ∀ n, (∃ x, 1 ≤ x ∧ x ≤ n ∧ Δ x = false) →
      ∃ b, 2 ≤ b ∧ b ≤ n ∧ Δ b = false ∧ (∀ x, 1 ≤ x → x < b → Δ x = true) by
    exact h k ⟨k, by omega, Nat.le_refl k, hk_b⟩
  intro n
  induction n with
  | zero =>
    rintro ⟨x, hx1, hx0, _⟩
    omega
  | succ m ih =>
    rintro ⟨x, hx1, hxm, hxb⟩
    by_cases hex : ∃ y, 1 ≤ y ∧ y ≤ m ∧ Δ y = false
    · rcases ih hex with ⟨b, hb2, hbm, hbb, hball⟩
      exact ⟨b, hb2, by omega, hbb, hball⟩
    · have hxm_eq : x = m + 1 :=
        Classical.byContradiction fun hne => hex ⟨x, hx1, by omega, hxb⟩
      subst hxm_eq
      have hm1 : 1 ≤ m := by
        cases m with
        | zero =>
          rw [h1] at hxb
          cases hxb
        | succ _ => omega
      refine ⟨m + 1, by omega, Nat.le_refl _, hxb, ?_⟩
      intro y hy1 hym
      apply bool_eq_true_of_ne_false
      intro hyb
      exact hex ⟨y, hy1, by omega, hyb⟩

private theorem case2_contra {k l : Nat} {Δ : Nat → Bool}
    (hk : 2 ≤ k) (hl : k ^ 3 + 12 * k ^ 2 + 10 ≤ l)
    (hav : Avoiding k l ((k + 1) * l) Δ) (h1 : Δ 1 = true) :
    False := by
  let N := (k + 1) * l
  have hk2_eq : k ^ 2 = k * k := by rw [Nat.pow_two]
  have hk3_eq : k ^ 3 = k * k * k := by rw [Nat.pow_succ, Nat.pow_two]
  have hk_le_l : k ≤ l := by
    have : k ≤ k * k := Nat.le_mul_self k
    omega
  have hkN : k ≤ N := by
    have : 1 * l ≤ (k + 1) * l := Nat.mul_le_mul_right l (by omega)
    omega
  have hk_blue : Δ k = false := by
    simpa [Nat.mul_one] using blue_of_k_mul_red hav (by omega) (by omega) (by simpa [Nat.mul_one] using hkN) h1
  rcases exists_min_blue hk h1 hk_blue with ⟨b, hb2, hbk, hb_blue, hall_red⟩

  by_cases hb_eq2 : b = 2
  · subst hb_eq2
    exact case2_b2_contra hk hl hav h1 hb_blue

  have hb3 : 3 ≤ b := by omega
  have hsym_of_m : ∀ m, 1 ≤ m → m % 2 = l % 2 → k - 1 ≤ b * m → b * m ≤ (k - 1) * (b - 1) → False := by
    intro m hm1 hpar hlo hhi
    have hm_lt_k : m < k := by
      have : b * m < b * k := by
        have h1' : (k - 1) * (b - 1) < b * k := by
          have : (k - 1) * (b - 1) ≤ (k - 1) * b := Nat.mul_le_mul_left (k - 1) (by omega)
          have : (k - 1) * b + b = k * b := by rw [← Nat.succ_mul]; congr 1; omega
          rw [Nat.mul_comm b k]
          omega
        omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hml : m < l := by omega
    have hbm_le_l : b * m ≤ l := by
      have : b * m ≤ k * k := Nat.mul_le_mul hbk (by omega)
      omega
    have hblm_N : b * (l + m) ≤ N := by
      rw [Nat.mul_add]
      have hbl : b * l ≤ k * l := Nat.mul_le_mul_right l hbk
      have hkl : k * l + l = (k + 1) * l := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hbN : b - 1 ≤ N := by omega
    rcases exists_red_sum_interval hb2 hbN hall_red (k - 1) (b * m) hlo hhi with
      ⟨xs, hlen, hred, hsum⟩
    exact symShift_contra_list hav hk (by omega) hm1 hml hpar hblm_N hb_blue xs hlen hred hsum

  let m1 := (k - 1 + b - 1) / b
  have hm1_ge1 : 1 ≤ m1 := by
    dsimp [m1]
    exact Nat.div_pos (by omega) (by omega)
  have hbm1_lo : k - 1 ≤ b * m1 := by
    dsimp [m1]
    have hmod := Nat.div_add_mod (k - 1 + b - 1) b
    have hlt := Nat.mod_lt (k - 1 + b - 1) (show 0 < b by omega)
    omega
  by_cases hfit : b * (m1 + 1) ≤ (k - 1) * (b - 1)
  · by_cases hm1_par : m1 % 2 = l % 2
    · exact hsym_of_m m1 hm1_ge1 hm1_par hbm1_lo (by
        have : b * m1 ≤ b * (m1 + 1) := Nat.mul_le_mul_left b (by omega)
        omega)
    · exact hsym_of_m (m1 + 1) (by omega) (by omega) (by
        have : b * m1 ≤ b * (m1 + 1) := Nat.mul_le_mul_left b (by omega)
        omega) hfit
  · have hbm1_hi : b * m1 ≤ k + b - 2 := by
      dsimp [m1]
      have hmod := Nat.div_add_mod (k - 1 + b - 1) b
      omega
    have hineq : (k - 1) * (b - 1) < k + 2 * b - 2 := by
      have : b * (m1 + 1) = b * m1 + b := by rw [Nat.mul_add, Nat.mul_one]
      omega
    have hsmall : (b = 3 ∧ k ≤ 6) ∨ (b = 4 ∧ k = 4) := by
      by_cases hb4 : b = 4
      · right
        refine ⟨hb4, ?_⟩
        subst hb4
        omega
      · by_cases hb3' : b = 3
        · left
          refine ⟨hb3', ?_⟩
          subst hb3'
          omega
        · have hb5 : 5 ≤ b := by omega
          have h1' : 4 * (k - 1) ≤ (b - 1) * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
          have h2' : (b - 1) * (k - 1) = (k - 1) * (b - 1) := Nat.mul_comm _ _
          have h3' : 4 * (b - 1) ≤ (k - 1) * (b - 1) := Nat.mul_le_mul_right (b - 1) (by omega)
          omega
    rcases hsmall with ⟨rfl, hk6⟩ | ⟨rfl, rfl⟩
    · have h2_red : Δ 2 = true := hall_red 2 (by omega) (by omega)
      have hk_cases : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · exact case2_k3_b3_contra hl hav h1 h2_red hb_blue
      · by_cases hl_even : l % 2 = 0
        · exact hsym_of_m 2 (by omega) (by omega) (by omega) (by omega)
        · exact hsym_of_m 1 (by omega) (by omega) (by omega) (by omega)
      · exact case2_k5_b3_contra hl hav h1 h2_red hb_blue
      · by_cases hl_even : l % 2 = 0
        · exact hsym_of_m 2 (by omega) (by omega) (by omega) (by omega)
        · exact hsym_of_m 3 (by omega) (by omega) (by omega) (by omega)
    · by_cases hl_even : l % 2 = 0
      · exact hsym_of_m 2 (by omega) (by omega) (by omega) (by omega)
      · exact hsym_of_m 1 (by omega) (by omega) (by omega) (by omega)

/-! ## Section 5: Main Theorem (Open Problem 5.1 of arXiv:2612.02949v1) -/

/-- **Main Theorem (Resolution of Open Problem 5.1 of Gaiser and Zavhorodko, arXiv:2612.02949v1).**
    For every integer `k ≥ 2` and every integer `l ≥ k^3 + 12 * k^2 + 10`, every 2-coloring
    `Δ : [1, (k + 1) * l] → {Red, Blue}` contains either a monochromatic Red solution to
    `L_k : x_1 + ... + x_k = x_{k+1}` or a monochromatic Blue solution to
    `U_l : 1/x_1 + ... + 1/x_l = 1/x_{l+1}`.
    Hence `f(L_k, U_l) ≤ (k + 1) * l` for all `k ≥ 2` and all `l ≥ k^3 + 12 * k^2 + 10`. -/
theorem open_problem_5_1 (k l : Nat) (hk : 2 ≤ k) (hl : k ^ 3 + 12 * k ^ 2 + 10 ≤ l)
    (Δ : Nat → Bool) :
    HasRedL k ((k + 1) * l) Δ ∨ HasBlueU l ((k + 1) * l) Δ := by
  by_cases hred : HasRedL k ((k + 1) * l) Δ
  · exact Or.inl hred
  · by_cases hblue : HasBlueU l ((k + 1) * l) Δ
    · exact Or.inr hblue
    · exfalso
      have hav : Avoiding k l ((k + 1) * l) Δ := ⟨hred, hblue⟩
      cases h1 : Δ 1
      · exact case1_contra hk hl hav h1
      · exact case2_contra hk hl hav h1

#print axioms open_problem_5_1

end OffDiagonalRadoUnitFractions
