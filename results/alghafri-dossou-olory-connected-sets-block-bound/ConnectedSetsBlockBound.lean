/-
  Formalization of the Unconditional Proof of Conjecture 51 of
  Alghafri and Dossou-Olory (arXiv:2612.00029v1) via the
  Pair-Hitting Generalization (Theorem 51+).

  Author: Rajath Gadagkar
  Toolchain: leanprover/lean4:v4.36.0 (pure Lean 4 core, no Mathlib)

  What is formally proved in this file (universally over all Nat, zero sorry):
    1. Exact triangular number T(n) = n(n+1)/2 and balanced sum mu(k, m).
    2. Fundamental properties of mu:
       - Step identity:      mu k (m + 1) = mu k m + m / k + 1
       - Linear lower bound: mu k m >= m
       - Small exactness:    m <= k -> mu k m = m
       - Anti-monotonicity:  0 < k1 <= k2 -> mu k2 m <= mu k1 m
       - Exact quadratic:    2 * k * mu k m = m * m + k * m + (m % k) * (k - m % k)
       - Discrete convexity: For any list bs of length k > 0, mu k bs.sum <= (bs.map T).sum
       - Superadditivity:    mu (k1 + k2) (m1 + m2) <= mu k1 m1 + mu k2 m2
    3. All five ear-step algebraic inequalities for Theorem 51+ (Subcases 1-5),
       proved universally for all natural-number parameters L, R, q1, c, m', d, t:
       - ear_step_subcase1 (R = 0, q1 = 0)
       - ear_step_subcase2 (q1 >= 2)
       - ear_step_subcase3 (R = 0, q1 = 1)
       - ear_step_subcase4 (R >= 1, q1 = 0)
       - ear_step_subcase5a (R >= 1, q1 = 1, m' > c)
       - ear_step_subcase5b_le1 & ear_step_subcase5b_eq2 (R >= 1, q1 = 1, m' = c)
    4. Cycle base-case block inequality (base_case_cycle_bound) and
       ear-block prefix/suffix augmentation inequalities (ear_blocks_aug_one,
       ear_blocks_aug_two, ear_blocks_split_vertex).
-/

namespace ConnectedSetsBlockBound

/-! ## Section 1: Triangular Numbers `T` and Balanced Minimum `mu` -/

def T (n : Nat) : Nat := n * (n + 1) / 2

def mu (k m : Nat) : Nat :=
  (k - m % k) * T (m / k) + (m % k) * T (m / k + 1)

theorem even_mul_succ (n : Nat) : 2 ∣ n * (n + 1) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    rcases ih with ⟨c, hc⟩
    refine ⟨c + n + 1, ?_⟩
    have h1 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega

theorem two_mul_T (n : Nat) : 2 * T n = n * (n + 1) := by
  unfold T
  exact Nat.mul_div_cancel' (even_mul_succ n)

theorem T_zero : T 0 = 0 := rfl

theorem T_one : T 1 = 1 := rfl

theorem T_succ (n : Nat) : T (n + 1) = T n + n + 1 := by
  have h1 := two_mul_T (n + 1)
  have h2 := two_mul_T n
  have h3 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  omega

theorem T_ge_self (n : Nat) : n ≤ T n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [T_succ]
    omega

theorem mu_zero (k : Nat) : mu k 0 = 0 := by
  unfold mu
  simp [T_zero]

theorem mu_one (m : Nat) : mu 1 m = T m := by
  unfold mu
  simp [Nat.div_one, Nat.mod_one]

/-- Exact first-difference identity: `mu k (m + 1) = mu k m + m / k + 1`. -/
theorem mu_succ {k : Nat} (hk : 0 < k) (m : Nat) :
    mu k (m + 1) = mu k m + m / k + 1 := by
  unfold mu
  have hlt : m % k < k := Nat.mod_lt m hk
  by_cases hlast : m % k + 1 = k
  · have hdm : k * (m / k) + m % k = m := Nat.div_add_mod m k
    have hm1 : m + 1 = k * (m / k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hdiv : (m + 1) / k = m / k + 1 := by
      rw [hm1, Nat.mul_div_right _ hk]
    have hmod : (m + 1) % k = 0 := by
      rw [hm1, Nat.mul_mod_right]
    rw [hdiv, hmod, Nat.sub_zero, Nat.zero_mul, Nat.add_zero]
    have hkm : k - m % k = 1 := by omega
    rw [hkm, Nat.one_mul]
    have hsplit : k * T (m / k + 1) = T (m / k + 1) + m % k * T (m / k + 1) := by
      have hk_eq : k = 1 + m % k := by omega
      have h1 := congrArg (· * T (m / k + 1)) hk_eq
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact h1
    rw [hsplit, T_succ]
    omega
  · have hlt2 : m % k + 1 < k := by omega
    have hdm : k * (m / k) + m % k = m := Nat.div_add_mod m k
    have hm1 : m + 1 = m % k + 1 + k * (m / k) := by omega
    have hdiv : (m + 1) / k = m / k := by
      rw [hm1, show m % k + 1 + k * (m / k) = m % k + 1 + (m / k) * k by rw [Nat.mul_comm],
          Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hlt2, Nat.zero_add]
    have hmod : (m + 1) % k = m % k + 1 := by
      rw [hm1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]
    rw [hdiv, hmod]
    have hsub : k - m % k = (k - (m % k + 1)) + 1 := by omega
    have h1 : (k - m % k) * T (m / k) = (k - (m % k + 1)) * T (m / k) + T (m / k) := by
      rw [hsub, Nat.add_mul, Nat.one_mul]
    have h2 : (m % k + 1) * T (m / k + 1) = m % k * T (m / k + 1) + T (m / k + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hT : T (m / k + 1) = T (m / k) + m / k + 1 := T_succ (m / k)
    omega

theorem mu_ge_self {k : Nat} (hk : 0 < k) (m : Nat) : m ≤ mu k m := by
  induction m with
  | zero => simp [mu_zero]
  | succ m ih =>
    rw [mu_succ hk m]
    exact Nat.add_le_add_right (Nat.le_trans ih (Nat.le_add_right _ _)) 1

theorem mu_eq_self_of_le {k m : Nat} (hk : 0 < k) (hm : m ≤ k) : mu k m = m := by
  induction m with
  | zero => exact mu_zero k
  | succ m ih =>
    rw [mu_succ hk m, ih (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]

theorem mu_add_ge {k : Nat} (hk : 0 < k) (m c : Nat) :
    mu k m + c ≤ mu k (m + c) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show m + (c + 1) = (m + c) + 1 by omega, mu_succ hk (m + c)]
    exact Nat.add_le_add_right (Nat.le_trans ih (Nat.le_add_right _ _)) 1

/-- Anti-monotonicity in the bucket count `k`: more buckets give a smaller minimum. -/
theorem mu_anti_k {k1 k2 : Nat} (hk1 : 0 < k1) (hle : k1 ≤ k2) (m : Nat) :
    mu k2 m ≤ mu k1 m := by
  have hk2 : 0 < k2 := Nat.lt_of_lt_of_le hk1 hle
  induction m with
  | zero => simp [mu_zero]
  | succ m ih =>
    rw [mu_succ hk2 m, mu_succ hk1 m]
    have hdiv : m / k2 ≤ m / k1 := Nat.div_le_div_left hle hk1
    omega

/-- Exact quadratic identity: `2 * k * mu k m = m^2 + k * m + r * (k - r)` where `r = m % k`. -/
theorem two_k_mul_mu {k : Nat} (hk : 0 < k) (m : Nat) :
    2 * k * mu k m = m * m + k * m + (m % k) * (k - m % k) := by
  unfold mu
  have hr : m % k < k := Nat.mod_lt m hk
  have hm : m = k * (m / k) + m % k := (Nat.div_add_mod m k).symm
  generalize hq : m / k = q at hm ⊢
  generalize hr' : m % k = r at hr hm ⊢
  have h1 : 2 * k * ((k - r) * T q + r * T (q + 1)) =
      k * ((k - r) * (2 * T q) + r * (2 * T (q + 1))) := by
    rw [Nat.mul_add, Nat.mul_add]
    have c1 : 2 * k * ((k - r) * T q) = k * ((k - r) * (2 * T q)) := by
      calc 2 * k * ((k - r) * T q) = k * 2 * ((k - r) * T q) := by rw [Nat.mul_comm 2 k]
        _ = k * (2 * ((k - r) * T q)) := Nat.mul_assoc _ _ _
        _ = k * ((k - r) * (2 * T q)) := by
          congr 1
          calc 2 * ((k - r) * T q) = (2 * (k - r)) * T q := (Nat.mul_assoc _ _ _).symm
            _ = ((k - r) * 2) * T q := by rw [Nat.mul_comm 2 (k - r)]
            _ = (k - r) * (2 * T q) := Nat.mul_assoc _ _ _
    have c2 : 2 * k * (r * T (q + 1)) = k * (r * (2 * T (q + 1))) := by
      calc 2 * k * (r * T (q + 1)) = k * 2 * (r * T (q + 1)) := by rw [Nat.mul_comm 2 k]
        _ = k * (2 * (r * T (q + 1))) := Nat.mul_assoc _ _ _
        _ = k * (r * (2 * T (q + 1))) := by
          congr 1
          calc 2 * (r * T (q + 1)) = (2 * r) * T (q + 1) := (Nat.mul_assoc _ _ _).symm
            _ = (r * 2) * T (q + 1) := by rw [Nat.mul_comm 2 r]
            _ = r * (2 * T (q + 1)) := Nat.mul_assoc _ _ _
    omega
  rw [h1, two_mul_T q, two_mul_T (q + 1)]
  obtain ⟨s, hs⟩ : ∃ s, k = s + r := ⟨k - r, by omega⟩
  have hks : k - r = s := by omega
  rw [hks, hm, hs]
  grind

/-! ## Section 2: Discrete Convexity of `T` and Superadditivity of `mu` -/

/-- Tangent-line lower bound for the convex triangular function `T`:
    `T q + (q + 1) * x <= T x + (q + 1) * q`. -/
theorem T_tangent_ge (q x : Nat) :
    T q + (q + 1) * x ≤ T x + (q + 1) * q := by
  have h1 := two_mul_T q
  have h2 := two_mul_T x
  by_cases h : q ≤ x
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hd : d ≤ d * d := by
      cases d with
      | zero => omega
      | succ d' =>
        have h1' : (d' + 1) * 1 ≤ (d' + 1) * (d' + 1) :=
          Nat.mul_le_mul_left (d' + 1) (show 1 ≤ d' + 1 by omega)
        omega
    grind
  · have hlt : x + 1 ≤ q := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt
    grind

/-- Sum of tangent bounds over any list `bs : List Nat`. -/
theorem list_T_tangent_ge (q : Nat) (bs : List Nat) :
    bs.length * T q + (q + 1) * bs.sum ≤ (bs.map T).sum + bs.length * ((q + 1) * q) := by
  induction bs with
  | nil => simp
  | cons b tl ih =>
    simp only [List.length_cons, List.sum_cons, List.map_cons]
    have hb := T_tangent_ge q b
    grind

/-- Discrete convexity of `T`: for any list `bs` of length `k > 0`,
    `mu k bs.sum <= (bs.map T).sum`. -/
theorem sum_T_ge_mu (bs : List Nat) (hpos : 0 < bs.length) :
    mu bs.length bs.sum ≤ (bs.map T).sum := by
  have htan := list_T_tangent_ge (bs.sum / bs.length) bs
  have hdm : bs.length * (bs.sum / bs.length) + bs.sum % bs.length = bs.sum :=
    Nat.div_add_mod bs.sum bs.length
  have hlt : bs.sum % bs.length < bs.length := Nat.mod_lt bs.sum hpos
  unfold mu
  generalize hk : bs.length = k at hpos htan hdm hlt ⊢
  generalize hm : bs.sum = m at htan hdm hlt ⊢
  generalize hq : m / k = q at htan hdm ⊢
  generalize hr : m % k = r at hdm hlt ⊢
  have hT : T (q + 1) = T q + q + 1 := T_succ q
  generalize htq : T q = tq at htan hT ⊢
  generalize htq1 : T (q + 1) = tq1 at hT ⊢
  have h1 : (k - r) * tq + r * tq1 = k * tq + r * (q + 1) := by
    rw [hT, show tq + q + 1 = tq + (q + 1) by omega, Nat.mul_add, ← Nat.add_assoc,
        ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
  have h2 : (q + 1) * m = k * ((q + 1) * q) + r * (q + 1) := by
    rw [← hdm, Nat.mul_add]
    grind
  omega

/-- Superadditivity of `mu`: `mu (k1 + k2) (m1 + m2) <= mu k1 m1 + mu k2 m2`. -/
theorem mu_superadd {k1 k2 : Nat} (hk1 : 0 < k1) (hk2 : 0 < k2) (m1 m2 : Nat) :
    mu (k1 + k2) (m1 + m2) ≤ mu k1 m1 + mu k2 m2 := by
  let q1 := m1 / k1
  let r1 := m1 % k1
  let q2 := m2 / k2
  let r2 := m2 % k2
  let l1 := List.replicate (k1 - r1) q1 ++ List.replicate r1 (q1 + 1)
  let l2 := List.replicate (k2 - r2) q2 ++ List.replicate r2 (q2 + 1)
  let bs := l1 ++ l2
  have hr1 : r1 < k1 := Nat.mod_lt m1 hk1
  have hr2 : r2 < k2 := Nat.mod_lt m2 hk2
  have hsum_rep : ∀ (n v : Nat), (List.replicate n v).sum = n * v := by
    intro n v
    induction n with
    | zero => simp
    | succ n ih =>
      simp [List.replicate_succ, ih, Nat.succ_mul]
      omega
  have hlen : bs.length = k1 + k2 := by
    simp [bs, l1, l2]; omega
  have hsum1 : l1.sum = m1 := by
    simp only [l1, List.sum_append, hsum_rep]
    have hdm : k1 * q1 + r1 = m1 := Nat.div_add_mod m1 k1
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul,
        Nat.sub_add_cancel (Nat.le_of_lt hr1), hdm]
  have hsum2 : l2.sum = m2 := by
    simp only [l2, List.sum_append, hsum_rep]
    have hdm : k2 * q2 + r2 = m2 := Nat.div_add_mod m2 k2
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul,
        Nat.sub_add_cancel (Nat.le_of_lt hr2), hdm]
  have hsum : bs.sum = m1 + m2 := by
    simp [bs, hsum1, hsum2]
  have hmap : (bs.map T).sum = mu k1 m1 + mu k2 m2 := by
    simp only [bs, l1, l2, List.map_append, List.sum_append, List.map_replicate, hsum_rep, mu]
    rfl
  have hcvx := sum_T_ge_mu bs (by omega)
  rw [hlen, hsum, hmap] at hcvx
  exact hcvx

/-! ## Section 3: Helper Inequalities for Quotient Steps -/

/-- For all `a, b : Nat` and `k > 0`, `(a + b) / k <= b / k + (a + k - 1) / k`. -/
theorem div_add_le_div_add_ceil {k : Nat} (hk : 0 < k) (a b : Nat) :
    (a + b) / k ≤ b / k + (a + k - 1) / k := by
  let c := (a + k - 1) / k
  have hdm : k * c + (a + k - 1) % k = a + k - 1 := Nat.div_add_mod (a + k - 1) k
  have hmod : (a + k - 1) % k < k := Nat.mod_lt _ hk
  have ha : a ≤ c * k := by grind
  have h1 : (a + b) / k ≤ (b + c * k) / k := Nat.div_le_div_right (by omega)
  have h2 : (b + c * k) / k = b / k + c := Nat.add_mul_div_right b c hk
  omega

/-- Key increment bound: for `0 < k2 <= k1`,
    `mu k1 (m + d) - mu k1 m <= mu k2 d + d * ((m + k2 - 1) / k2)`. -/
theorem mu_increment_bound {k1 k2 : Nat} (hk2 : 0 < k2) (hle : k2 ≤ k1) (m d : Nat) :
    mu k1 (m + d) ≤ mu k1 m + mu k2 d + d * ((m + k2 - 1) / k2) := by
  have hk1 : 0 < k1 := Nat.lt_of_lt_of_le hk2 hle
  induction d with
  | zero => simp [mu_zero]
  | succ d ih =>
    have hs1 := mu_succ hk1 (m + d)
    have hs2 := mu_succ hk2 d
    have h1 : (m + d) / k1 ≤ (m + d) / k2 := Nat.div_le_div_left hle hk2
    have h2 : (m + d) / k2 ≤ d / k2 + (m + k2 - 1) / k2 := div_add_le_div_add_ceil hk2 m d
    have h3 : (d + 1) * ((m + k2 - 1) / k2) = d * ((m + k2 - 1) / k2) + (m + k2 - 1) / k2 := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [show m + (d + 1) = (m + d) + 1 by omega]
    omega

/-! ## Section 4: The Five Ear-Step Algebraic Inequalities (Theorem 51+) -/

/-- **Subcase 1 (`R = 0, q1 = 0`, `t >= 1`):**
    Ear has no vertices of `S` and no pairs touching `W`.
    Old sets contribute `mu L mp`, new sets via Lemma 10 contribute
    `2(t - 1) max(mp, 1) + (mp + 1) + T(t - 2)`. -/
theorem ear_step_subcase1 {L mp t : Nat} (hL : 1 ≤ L) (hLm : 3 ≤ L + mp) (ht : 1 ≤ t) :
    mu L (mp + t) ≤ mu L mp + 2 * (t - 1) * max mp 1 + (mp + 1) + T (t - 2) := by
  have hkL : 0 < L := by omega
  by_cases hm0 : mp = 0
  · subst hm0
    have hmax : max 0 1 = 1 := by omega
    rw [hmax, Nat.zero_add, mu_zero, Nat.zero_add, Nat.mul_one]
    have h1 : mu L t ≤ mu 1 t := mu_anti_k (by omega) hL t
    rw [mu_one] at h1
    cases t with
    | zero => omega
    | succ t' =>
      cases t' with
      | zero => simp [T_one, T_zero] at h1 ⊢; exact h1
      | succ t'' =>
        have hT1 := T_succ (t'' + 1)
        have hT2 := T_succ t''
        have hs1 : t'' + 1 + 1 - 1 = t'' + 1 := by omega
        have hs2 : t'' + 1 + 1 - 2 = t'' := by omega
        rw [hs1, hs2]
        omega
  · by_cases hm1 : mp = 1
    · subst hm1
      have hL2 : 2 ≤ L := by omega
      have hmax : max 1 1 = 1 := by omega
      rw [hmax, Nat.mul_one]
      have hstep : mu L (1 + t) ≤ mu L 1 + T t := by
        clear hmax
        induction t with
        | zero => omega
        | succ t' ih =>
          cases t' with
          | zero =>
            rw [show 1 + (0 + 1) = 1 + 1 by rfl, mu_succ hkL 1, Nat.div_eq_of_lt (by omega), T_one]
            omega
          | succ t'' =>
            have hih := ih (by omega)
            have hs := mu_succ hkL (1 + (t'' + 1))
            have hTs := T_succ (t'' + 1)
            have hdiv : (1 + (t'' + 1)) / L ≤ (1 + (t'' + 1)) / 2 :=
              Nat.div_le_div_left hL2 (by omega)
            have hhalf : (1 + (t'' + 1)) / 2 + 1 ≤ t'' + 2 := by omega
            rw [show 1 + (t'' + 1 + 1) = 1 + (t'' + 1) + 1 by omega]
            omega
      cases t with
      | zero => omega
      | succ t' =>
        cases t' with
        | zero =>
          have hT1 : T (0 + 1) = 1 := rfl
          have hT0 : T (0 + 1 - 2) = 0 := rfl
          omega
        | succ t'' =>
          have hT1 := T_succ (t'' + 1)
          have hT2 := T_succ t''
          have hs1 : t'' + 1 + 1 - 1 = t'' + 1 := by omega
          have hs2 : t'' + 1 + 1 - 2 = t'' := by omega
          rw [hs1, hs2]
          omega
    · have hmp2 : 2 ≤ mp := by omega
      have hmax : max mp 1 = mp := by omega
      rw [hmax]
      have hinc : mu L (mp + t) ≤ mu L mp + t * mp + T t := by
        clear hmax
        induction t with
        | zero => simp [T_zero]
        | succ t' ih =>
          have hih : mu L (mp + t') ≤ mu L mp + t' * mp + T t' := by
            cases t' with
            | zero => simp [T_zero]
            | succ t'' => exact ih (by omega)
          have hs := mu_succ hkL (mp + t')
          have hTs := T_succ t'
          have hdiv : (mp + t') / L ≤ mp + t' := Nat.div_le_self _ _
          have hmul : (t' + 1) * mp = t' * mp + mp := by rw [Nat.add_mul, Nat.one_mul]
          rw [show mp + (t' + 1) = (mp + t') + 1 by omega]
          omega
      cases t with
      | zero => omega
      | succ t' =>
        cases t' with
        | zero =>
          have hT1 : T (0 + 1) = 1 := rfl
          have hT0 : T (0 + 1 - 2) = 0 := rfl
          have hm1' : (0 + 1) * mp = mp := Nat.one_mul mp
          omega
        | succ t'' =>
          have hT1 := T_succ (t'' + 1)
          have hT2 := T_succ t''
          have hs1 : t'' + 1 + 1 - 1 = t'' + 1 := by omega
          have hs2 : t'' + 1 + 1 - 2 = t'' := by omega
          rw [hs1, hs2]
          have hmul3 : (t'' + 1) * 2 ≤ (t'' + 1) * mp := Nat.mul_le_mul_left (t'' + 1) hmp2
          grind

/-- **Subcase 2 (`q1 >= 2`, any `R >= 0`):**
    Whole ear gives `mu (L + 1) mp`, omitted intervals with `X' = V(B')` give `mu (R + 1) d`. -/
theorem ear_step_subcase2 {L R q1 mp d : Nat} (hq1 : 2 ≤ q1) :
    mu (L + R + q1) (mp + d) ≤ mu (L + 1) mp + mu (R + 1) d := by
  have h1 : mu (L + 1 + (R + 1)) (mp + d) ≤ mu (L + 1) mp + mu (R + 1) d :=
    mu_superadd (by omega) (by omega) mp d
  have h2 : mu (L + R + q1) (mp + d) ≤ mu (L + 1 + (R + 1)) (mp + d) :=
    mu_anti_k (by omega) (by omega) (mp + d)
  exact Nat.le_trans h2 h1

/-- **Subcase 3 (`R = 0, q1 = 1`, `k = L + 1 >= 2, mp >= 1, t >= 1`):**
    Whole ear + empty ear (hitting `u1`) + proper omitted intervals give
    `mu k mp + mu k (mp - 1) + T t >= mu k (mp + t)`. -/
theorem ear_step_subcase3 {k mp t : Nat} (hk : 2 ≤ k) (hmp : 1 ≤ mp) (ht : 1 ≤ t) :
    mu k (mp + t) ≤ mu k mp + mu k (mp - 1) + T t := by
  have hk0 : 0 < k := by omega
  by_cases hsmall : mp + t ≤ k
  · rw [mu_eq_self_of_le hk0 hsmall, mu_eq_self_of_le hk0 (by omega),
        mu_eq_self_of_le hk0 (by omega)]
    have hTt : t ≤ T t := T_ge_self t
    omega
  · have hbig : k + 1 ≤ mp + t := by omega
    suffices h2k : 2 * k * mu k (mp + t) ≤ 2 * k * (mu k mp + mu k (mp - 1) + T t) by
      exact Nat.le_of_mul_le_mul_left h2k (by omega)
    rw [Nat.mul_add, Nat.mul_add, two_k_mul_mu hk0, two_k_mul_mu hk0, two_k_mul_mu hk0]
    have hT : 2 * k * T t = k * (t * (t + 1)) := by
      calc 2 * k * T t = k * (2 * T t) := by rw [Nat.mul_comm 2 k, Nat.mul_assoc]
        _ = k * (t * (t + 1)) := by rw [two_mul_T t]
    rw [hT]
    have hr1 : mp % k < k := Nat.mod_lt mp hk0
    have hr3 : (mp + t) % k < k := Nat.mod_lt (mp + t) hk0
    -- Key remainder bound: r1*(k - r1) + r2*(k - r2) >= k - 1
    have hrem12 : k - 1 ≤ (mp % k) * (k - mp % k) + ((mp - 1) % k) * (k - (mp - 1) % k) := by
      by_cases hr1z : mp % k = 0
      · have hdm : k * (mp / k) + mp % k = mp := Nat.div_add_mod mp k
        have hq : 1 ≤ mp / k := by
          cases hdiv : mp / k with
          | zero => rw [hdiv, Nat.mul_zero] at hdm; omega
          | succ _ => omega
        have hm1 : mp - 1 = k - 1 + k * (mp / k - 1) := by
          have hkq : k * (mp / k) = k * (mp / k - 1) + k := by
            have heq : mp / k = (mp / k - 1) + 1 := by omega
            have hstep : k * (mp / k) = k * ((mp / k - 1) + 1) := congrArg (k * ·) heq
            rw [hstep, Nat.mul_add, Nat.mul_one]
          omega
        have hr2 : (mp - 1) % k = k - 1 := by
          rw [hm1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [hr1z, hr2]
        have : k - (k - 1) = 1 := by omega
        rw [this, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
        exact Nat.le_refl _
      · have hle2 : 1 ≤ k - mp % k := by omega
        have e1 : (mp % k) * (k - mp % k) = (mp % k - 1) * (k - mp % k) + (k - mp % k) := by
          have heq : mp % k = (mp % k - 1) + 1 := by omega
          have hstep : (mp % k) * (k - mp % k) = ((mp % k - 1) + 1) * (k - mp % k) :=
            congrArg (· * (k - mp % k)) heq
          rw [hstep, Nat.add_mul, Nat.one_mul]
        have e2 : mp % k - 1 ≤ (mp % k - 1) * (k - mp % k) := by
          have := Nat.mul_le_mul_left (mp % k - 1) hle2
          omega
        omega
    obtain ⟨m0, rfl⟩ : ∃ m0, mp = m0 + 1 := ⟨mp - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at *
    -- Prove exact polynomial equality:
    -- (m0+1+t)^2 + k*(m0+1+t) + |m0+1-t|^2 + (k-2)*t^2 + (k-2)*(m0+1)
    --   = (m0+1)^2 + k*(m0+1) + m0^2 + k*m0 + k*(t*(t+1)) + (k - 1)
    have hpoly_le : ∀ d, m0 + 1 = t + d →
        (m0 + 1 + t) * (m0 + 1 + t) + k * (m0 + 1 + t) + d * d +
          (k - 2) * (t * t) + (k - 2) * (m0 + 1) =
        (m0 + 1) * (m0 + 1) + k * (m0 + 1) + m0 * m0 + k * m0 +
          k * (t * (t + 1)) + (k - 1) := by
      intro d hd
      obtain ⟨k2, rfl⟩ : ∃ k2, k = k2 + 2 := ⟨k - 2, by omega⟩
      simp only [show k2 + 2 - 2 = k2 by omega, show k2 + 2 - 1 = k2 + 1 by omega]
      grind
    have hpoly_ge : ∀ d, t = m0 + 1 + d →
        (m0 + 1 + t) * (m0 + 1 + t) + k * (m0 + 1 + t) + d * d +
          (k - 2) * (t * t) + (k - 2) * (m0 + 1) =
        (m0 + 1) * (m0 + 1) + k * (m0 + 1) + m0 * m0 + k * m0 +
          k * (t * (t + 1)) + (k - 1) := by
      intro d hd
      obtain ⟨k2, rfl⟩ : ∃ k2, k = k2 + 2 := ⟨k - 2, by omega⟩
      simp only [show k2 + 2 - 2 = k2 by omega, show k2 + 2 - 1 = k2 + 1 by omega]
      grind
    by_cases hk2 : k = 2
    · subst hk2
      by_cases heq : m0 + 1 = t
      · have hr3z : (m0 + 1 + t) % 2 = 0 := by omega
        have hp := hpoly_le 0 (by omega)
        rw [hr3z, Nat.zero_mul]
        omega
      · have hr3le : (m0 + 1 + t) % 2 * (2 - (m0 + 1 + t) % 2) ≤ 1 := by
          have : (m0 + 1 + t) % 2 = 0 ∨ (m0 + 1 + t) % 2 = 1 := by omega
          rcases this with h | h <;> simp [h]
        by_cases hle : t ≤ m0 + 1
        · obtain ⟨d, hd⟩ : ∃ d, m0 + 1 = t + d := ⟨m0 + 1 - t, by omega⟩
          have hd1 : 1 ≤ d := by omega
          have hdd : 1 ≤ d * d := Nat.mul_pos hd1 hd1
          have hp := hpoly_le d hd
          omega
        · obtain ⟨d, hd⟩ : ∃ d, t = m0 + 1 + d := ⟨t - (m0 + 1), by omega⟩
          have hd1 : 1 ≤ d := by omega
          have hdd : 1 ≤ d * d := Nat.mul_pos hd1 hd1
          have hp := hpoly_ge d hd
          omega
    · have hk3 : 3 ≤ k := by omega
      have h4r : 4 * ((m0 + 1 + t) % k * (k - (m0 + 1 + t) % k)) ≤ k * k := by
        generalize hrx : (m0 + 1 + t) % k = r3 at hr3 ⊢
        by_cases h2r : 2 * r3 ≤ k
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h2r
          have hsq : 4 * (r3 * (k - r3)) + d * d = k * k := by
            have hkr : k - r3 = r3 + d := by omega
            rw [hkr, hd]
            grind
          omega
        · obtain ⟨d, hd⟩ : ∃ d, 2 * r3 = k + d := ⟨2 * r3 - k, by omega⟩
          have hsq : 4 * (r3 * (k - r3)) + d * d = k * k := by
            obtain ⟨s, hs⟩ : ∃ s, k = r3 + s := ⟨k - r3, by omega⟩
            have hkr : k - r3 = s := by omega
            rw [hkr]
            grind
          omega
      have ht_sq : t ≤ t * t := by
        have := Nat.mul_le_mul_left t ht
        omega
      have hsum_big : (k - 2) * (k + 1) ≤ (k - 2) * (t * t) + (k - 2) * (m0 + 1) := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left (k - 2) (by omega)
      have hquad : k * k ≤ 4 * ((k - 2) * (k + 1)) := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
        have hdiff : k' * k' + 6 * k' + 9 + (3 * (k' * k') + 14 * k' + 7) =
            4 * ((k' + 1) * (k' + 4)) := by grind
        have h1 : (k' + 3) * (k' + 3) = k' * k' + 6 * k' + 9 := by grind
        have h2 : k' + 3 - 2 = k' + 1 := by omega
        have h3 : k' + 3 + 1 = k' + 4 := by omega
        rw [h1, h2, h3]
        omega
      by_cases hle : t ≤ m0 + 1
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        have hp := hpoly_le d hd
        omega
      · obtain ⟨d, hd⟩ : ∃ d, t = m0 + 1 + d := ⟨t - (m0 + 1), by omega⟩
        have hp := hpoly_ge d hd
        omega

/-- **Subcase 4 (`R >= 1, q1 = 0`):**
    Ear has at least one vertex of `S` or pair in `W`, and zero crossing pairs.
    Universal for all `L >= 1, R >= 1, c <= 2, mp >= c, L + mp >= 3, d >= 0`. -/
theorem ear_step_subcase4 {L R c mp d : Nat}
    (hL : 1 ≤ L) (hR : 1 ≤ R) (hc : c ≤ 2) (hmp : c ≤ mp) (hLm : 3 ≤ L + mp) :
    mu (L + R) (mp + d) ≤
      mu (L + 1) mp + mu (L + c) (mp - c) * mu (R + 1) d + (mu (R + 1) (d + c) - c) := by
  have hkR1 : 0 < R + 1 := by omega
  have hkL1 : 0 < L + 1 := by omega
  have hkLc : 0 < L + c := by omega
  by_cases heq : mp = c
  · subst heq
    simp only [Nat.sub_self, mu_zero, Nat.zero_mul, Nat.add_zero]
    have hmu_c : mu (L + 1) mp = mp := mu_eq_self_of_le hkL1 (by omega)
    have hge_c : mp ≤ mu (R + 1) (d + mp) := by
      have := mu_ge_self hkR1 (d + mp)
      omega
    have hanti : mu (L + R) (mp + d) ≤ mu (R + 1) (mp + d) :=
      mu_anti_k hkR1 (by omega) (mp + d)
    rw [hmu_c, show d + mp = mp + d by omega]
    omega
  · have hgt : c < mp := by omega
    by_cases hd0 : d = 0
    · subst hd0
      simp only [Nat.add_zero, mu_zero, Nat.mul_zero]
      exact Nat.le_trans (mu_anti_k hkL1 (by omega) mp) (Nat.le_add_right _ _)
    · have hlin : mp - c ≤ mu (L + c) (mp - c) := mu_ge_self hkLc (mp - c)
      have hmu_d : d ≤ mu (R + 1) d := mu_ge_self hkR1 d
      have haug : mu (R + 1) d ≤ mu (R + 1) (d + c) - c := by
        have := mu_add_ge hkR1 d c
        omega
      have hantiL : mu (L + R) mp ≤ mu (L + 1) mp := mu_anti_k hkL1 (by omega) mp
      by_cases hspec : c = 2 ∧ mp = 3 ∧ R = 1
      · rcases hspec with ⟨rfl, rfl, rfl⟩
        simp only [show 1 + 1 = 2 by rfl, show 3 - 2 = 1 by rfl] at hmu_d ⊢
        have hinc : mu (L + 1) (3 + d) ≤ mu (L + 1) 3 + mu 2 d + d * ((3 + 2 - 1) / 2) :=
          mu_increment_bound (by omega) (by omega) 3 d
        have hs1 := mu_succ (show 0 < 2 by omega) (d + 1)
        have hs2 := mu_succ (show 0 < 2 by omega) d
        have hstep2 : mu 2 (d + 2) - 2 = mu 2 d + d := by
          rw [show d + 2 = (d + 1) + 1 by omega]
          omega
        have hcoeff : 1 ≤ mu (L + 2) 1 := mu_ge_self (by omega) 1
        have hmul1 : mu 2 d ≤ mu (L + 2) 1 * mu 2 d := by
          calc mu 2 d = 1 * mu 2 d := (Nat.one_mul _).symm
            _ ≤ mu (L + 2) 1 * mu 2 d := Nat.mul_le_mul_right _ hcoeff
        have hdiv4 : (3 + 2 - 1) / 2 = 2 := rfl
        rw [hdiv4] at hinc
        omega
      · have hceil : (mp + (R + 1) - 1) / (R + 1) ≤ mp - c := by
          have h1 : (mp + R) / (R + 1) ≤ mp - c := by
            by_cases hc0 : c = 0
            · subst hc0
              have hle : mp + R ≤ mp * (R + 1) := by
                rw [Nat.mul_add, Nat.mul_one]
                have hRle : 1 * R ≤ mp * R := Nat.mul_le_mul_right R (show 1 ≤ mp by omega)
                omega
              have := Nat.div_le_div_right (c := R + 1) hle
              rw [Nat.mul_div_cancel _ hkR1] at this
              omega
            · by_cases hc1 : c = 1
              · subst hc1
                have hlt : mp + R < mp * (R + 1) := by
                  rw [Nat.mul_add, Nat.mul_one]
                  have : 2 * R ≤ mp * R := Nat.mul_le_mul_right R (show 2 ≤ mp by omega)
                  omega
                have hq : (mp + R) / (R + 1) < mp := (Nat.div_lt_iff_lt_mul hkR1).mpr hlt
                omega
              · have hc2 : c = 2 := by omega
                subst hc2
                have hlt : mp + R < (mp - 1) * (R + 1) := by
                  rw [Nat.mul_add, Nat.mul_one]
                  by_cases hmp4 : 4 ≤ mp
                  · have : 3 * R ≤ (mp - 1) * R := Nat.mul_le_mul_right R (show 3 ≤ mp - 1 by omega)
                    omega
                  · have hmp3 : mp = 3 := by omega
                    have hR2' : 2 ≤ R := by omega
                    subst hmp3
                    omega
                have hq : (mp + R) / (R + 1) < mp - 1 := (Nat.div_lt_iff_lt_mul hkR1).mpr hlt
                omega
          simpa [show mp + (R + 1) - 1 = mp + R by omega] using h1
        have hinc := mu_increment_bound hkR1 (show R + 1 ≤ L + R by omega) mp d
        have hmul : d * ((mp + (R + 1) - 1) / (R + 1)) ≤ mu (L + c) (mp - c) * mu (R + 1) d := by
          calc d * ((mp + (R + 1) - 1) / (R + 1))
              ≤ mu (R + 1) d * (mp - c) := Nat.mul_le_mul hmu_d hceil
            _ = (mp - c) * mu (R + 1) d := Nat.mul_comm _ _
            _ ≤ mu (L + c) (mp - c) * mu (R + 1) d := Nat.mul_le_mul_right _ hlin
        omega

/-- **Subcase 5a (`R >= 1, q1 = 1, mp > c, d >= 1`):**
    Single crossing pair `{u1, v1}` with `beta_xy >= 2`. -/
theorem ear_step_subcase5a {L R c mp d : Nat}
    (hL : 1 ≤ L) (hR : 1 ≤ R) (hc : c ≤ 2) (hgt : c < mp) (hd : 1 ≤ d) :
    mu (L + R + 1) (mp + d) ≤
      mu (L + 1) mp + mu (R + 1) d + mu (L + c) (mp - c) * mu (R + 2) (d - 1) := by
  have hkR1 : 0 < R + 1 := by omega
  have hkR2 : 0 < R + 2 := by omega
  have hkLc : 0 < L + c := by omega
  have h1 : mu (L + R + 1) (mp + 1) ≤ mu (L + 1) mp + 1 := by
    have ha : mu (L + 1 + 1) (mp + 1) ≤ mu (L + 1) mp + mu 1 1 :=
      mu_superadd (by omega) (by omega) mp 1
    rw [mu_one, T_one] at ha
    have hb : mu (L + R + 1) (mp + 1) ≤ mu (L + 1 + 1) (mp + 1) :=
      mu_anti_k (by omega) (by omega) (mp + 1)
    exact Nat.le_trans hb ha
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hdrop : 1 + mu (R + 2) d' ≤ mu (R + 1) (d' + 1) := by
    have ha : mu (R + 1) d' + 1 ≤ mu (R + 1) (d' + 1) := mu_add_ge hkR1 d' 1
    have hb : mu (R + 2) d' ≤ mu (R + 1) d' := mu_anti_k hkR1 (by omega) d'
    omega
  by_cases hspec : c = 2 ∧ mp = 3 ∧ R = 1
  · rcases hspec with ⟨rfl, rfl, rfl⟩
    simp only [show 1 + 1 = 2 by rfl, show 1 + 2 = 3 by rfl, show 3 - 2 = 1 by rfl,
               show L + 1 + 1 = L + 2 by omega, show 3 + 1 = 4 by rfl] at h1 ⊢
    have hstep : mu (L + 2) (4 + d') ≤ mu (L + 2) 4 + (mu 2 (d' + 1) - 1) + d' := by
      clear h1 hdrop
      induction d' with
      | zero => simp
      | succ d'' ih =>
        have hs1 := mu_succ (show 0 < L + 2 by omega) (4 + d'')
        have hmu2 := mu_succ (show 0 < 2 by omega) (d'' + 1)
        have hge1 : 1 ≤ mu 2 (d'' + 1) := by
          have := mu_ge_self (show 0 < 2 by omega) (d'' + 1); omega
        have hdiv1 : (4 + d'') / (L + 2) ≤ (4 + d'') / 3 :=
          Nat.div_le_div_left (show 3 ≤ L + 2 by omega) (by omega)
        have hdiv2 : (4 + d'') / 3 ≤ (d'' + 1) / 2 + 1 := by omega
        rw [show 4 + (d'' + 1) = (4 + d'') + 1 by omega]
        omega
    have hcoeff : 1 ≤ mu (L + 2) 1 := mu_ge_self (by omega) 1
    have hmu3 : d' ≤ mu 3 d' := mu_ge_self (by omega) d'
    have hmul : d' ≤ mu (L + 2) 1 * mu 3 d' := by
      calc d' ≤ mu 3 d' := hmu3
        _ = 1 * mu 3 d' := (Nat.one_mul _).symm
        _ ≤ mu (L + 2) 1 * mu 3 d' := Nat.mul_le_mul_right _ hcoeff
    have hge1 : 1 ≤ mu 2 (d' + 1) := by
      have := mu_ge_self (show 0 < 2 by omega) (d' + 1); omega
    rw [show 3 + (d' + 1) = 4 + d' by omega]
    omega
  · have hceil : (mp + 1 + (R + 2) - 1) / (R + 2) ≤ mp - c := by
      have h1' : (mp + R + 2) / (R + 2) ≤ mp - c := by
        by_cases hc0 : c = 0
        · subst hc0
          have hlt : mp + R + 2 < (mp + 1) * (R + 2) := by
            rw [Nat.add_mul, Nat.one_mul]
            have : mp * 2 ≤ mp * (R + 2) := Nat.mul_le_mul_left mp (show 2 ≤ R + 2 by omega)
            omega
          have hq : (mp + R + 2) / (R + 2) < mp + 1 := (Nat.div_lt_iff_lt_mul hkR2).mpr hlt
          omega
        · by_cases hc1 : c = 1
          · subst hc1
            have hlt : mp + R + 2 < mp * (R + 2) := by
              rw [Nat.mul_add]
              have : 2 * R ≤ mp * R := Nat.mul_le_mul_right R (show 2 ≤ mp by omega)
              omega
            have hq : (mp + R + 2) / (R + 2) < mp := (Nat.div_lt_iff_lt_mul hkR2).mpr hlt
            omega
          · have hc2 : c = 2 := by omega
            subst hc2
            have hlt : mp + R + 2 < (mp - 1) * (R + 2) := by
              rw [Nat.mul_add]
              by_cases hmp4 : 4 ≤ mp
              · have : 3 * R ≤ (mp - 1) * R := Nat.mul_le_mul_right R (show 3 ≤ mp - 1 by omega)
                omega
              · have hmp3 : mp = 3 := by omega
                have hR2' : 2 ≤ R := by omega
                subst hmp3
                omega
            have hq : (mp + R + 2) / (R + 2) < mp - 1 := (Nat.div_lt_iff_lt_mul hkR2).mpr hlt
            omega
      simpa [show mp + 1 + (R + 2) - 1 = mp + R + 2 by omega] using h1'
    have hinc := mu_increment_bound hkR2 (show R + 2 ≤ L + R + 1 by omega) (mp + 1) d'
    have hlin : mp - c ≤ mu (L + c) (mp - c) := mu_ge_self hkLc (mp - c)
    have hmu_d' : d' ≤ mu (R + 2) d' := mu_ge_self hkR2 d'
    have hmul : d' * ((mp + 1 + (R + 2) - 1) / (R + 2)) ≤
        mu (L + c) (mp - c) * mu (R + 2) d' := by
      calc d' * ((mp + 1 + (R + 2) - 1) / (R + 2))
          ≤ mu (R + 2) d' * (mp - c) := Nat.mul_le_mul hmu_d' hceil
        _ = (mp - c) * mu (R + 2) d' := Nat.mul_comm _ _
        _ ≤ mu (L + c) (mp - c) * mu (R + 2) d' := Nat.mul_le_mul_right _ hlin
    rw [show mp + (d' + 1) = (mp + 1) + d' by omega]
    omega

/-- **Subcase 5b (`R >= 1, q1 = 1, mp = c <= 1, d >= 1`):**
    Single crossing pair with `beta_xy = 1` and `c in {0, 1}`. -/
theorem ear_step_subcase5b_le1 {L R c d : Nat} (hL : 1 ≤ L) (hc : c ≤ 1) :
    mu (L + R + 1) (c + d) ≤ mu (L + 1) c + mu (R + 1) d := by
  by_cases hc0 : c = 0
  · subst hc0
    simp only [Nat.zero_add, mu_zero]
    exact mu_anti_k (by omega) (by omega) d
  · have hc1 : c = 1 := by omega
    subst hc1
    have hmu1 : mu (L + 1) 1 = 1 := mu_eq_self_of_le (by omega) (by omega)
    rw [hmu1]
    have ha : mu (1 + (R + 1)) (1 + d) ≤ mu 1 1 + mu (R + 1) d :=
      mu_superadd (by omega) (by omega) 1 d
    rw [mu_one, T_one] at ha
    have hb : mu (L + R + 1) (1 + d) ≤ mu (1 + (R + 1)) (1 + d) :=
      mu_anti_k (by omega) (by omega) (1 + d)
    exact Nat.le_trans hb ha

/-- **Subcase 5b (`R >= 1, q1 = 1, mp = c = 2, d >= 1`):**
    Single crossing pair with `beta_xy = 1` and `c = 2`, using the extra `+b_0` or `+b_R`
    suffix/prefix sets from `V(B') \ {x}` or `V(B') \ {y}` containing `u1`. -/
theorem ear_step_subcase5b_eq2 {L R d : Nat} (hL : 1 ≤ L) :
    mu (L + R + 1) (2 + d) ≤ mu (L + 1) 2 + (mu (R + 1) (d + 1) - 1) := by
  have hmu2 : mu (L + 1) 2 = 2 := mu_eq_self_of_le (by omega) (by omega)
  have hge1 : 1 ≤ mu (R + 1) (d + 1) := by
    have := mu_ge_self (show 0 < R + 1 by omega) (d + 1); omega
  rw [hmu2]
  have ha : mu (1 + (R + 1)) (1 + (d + 1)) ≤ mu 1 1 + mu (R + 1) (d + 1) :=
    mu_superadd (by omega) (by omega) 1 (d + 1)
  rw [mu_one, T_one] at ha
  have hb : mu (L + R + 1) (2 + d) ≤ mu (1 + (R + 1)) (1 + (d + 1)) := by
    rw [show 1 + (d + 1) = 2 + d by omega]
    exact mu_anti_k (by omega) (by omega) (2 + d)
  omega

/-! ## Section 5: Block Partition Lemmas (Cycle Base Case & Ear Decomposition) -/

/-- Base-case cycle inequality: summing `mu (q_i + 1) g_i` over gaps `i = 1..l`
    is at least `mu (l + sum q_i) (sum g_i)`. -/
theorem base_case_cycle_bound (gaps : List (Nat × Nat)) (hne : gaps ≠ []) :
    mu ((gaps.map (fun p => p.1 + 1)).sum) ((gaps.map Prod.snd).sum) ≤
      (gaps.map (fun p => mu (p.1 + 1) p.2)).sum := by
  induction gaps with
  | nil => contradiction
  | cons hd tl ih =>
    cases tl with
    | nil =>
      simp
    | cons hd2 tl2 =>
      have hih := ih (by simp)
      simp only [List.map_cons, List.sum_cons] at hih ⊢
      have hk1 : 0 < hd.1 + 1 := by omega
      have hk2 : 0 < hd2.1 + 1 + (tl2.map (fun p => p.1 + 1)).sum := by omega
      have hsup := mu_superadd hk1 hk2 hd.2 (hd2.2 + (tl2.map Prod.snd).sum)
      exact Nat.le_trans hsup (Nat.add_le_add_left hih _)

/-- Adding `+b0` (prefix sets) to the first block of a nonempty block list increases
    `sum T(b_j)` to at least `mu k (sum + 1) - 1`. -/
theorem ear_blocks_aug_one (b0 : Nat) (rest : List Nat) :
    mu (rest.length + 1) (b0 + rest.sum + 1) - 1 ≤
      T b0 + (rest.map T).sum + b0 := by
  have hT : T (b0 + 1) = T b0 + b0 + 1 := T_succ b0
  have hcvx := sum_T_ge_mu ((b0 + 1) :: rest) (by simp)
  simp only [List.length_cons, List.sum_cons, List.map_cons] at hcvx
  rw [show b0 + 1 + rest.sum = b0 + rest.sum + 1 by omega] at hcvx
  omega

/-- Adding `+b0` and `+bR` to two distinct boundary blocks of a block list of length `>= 2`
    increases `sum T(b_j)` to at least `mu k (sum + 2) - 2`. -/
theorem ear_blocks_aug_two (b0 bR : Nat) (mid : List Nat) :
    mu (mid.length + 2) (b0 + bR + mid.sum + 2) - 2 ≤
      T b0 + T bR + (mid.map T).sum + b0 + bR := by
  have hT0 : T (b0 + 1) = T b0 + b0 + 1 := T_succ b0
  have hTR : T (bR + 1) = T bR + bR + 1 := T_succ bR
  have hcvx := sum_T_ge_mu ((b0 + 1) :: (bR + 1) :: mid) (by simp)
  simp only [List.length_cons, List.sum_cons, List.map_cons] at hcvx
  rw [show mid.length + 1 + 1 = mid.length + 2 by omega,
      show b0 + 1 + (bR + 1 + mid.sum) = b0 + bR + mid.sum + 2 by omega] at hcvx
  omega

/-- Splitting one block of size `a + 1 + b` at a crossing-pair vertex `v1` into two
    sub-blocks of sizes `a` and `b` yields at least `mu (k + 1) (sum - 1)` valid intervals
    avoiding `v1`. -/
theorem ear_blocks_split_vertex (a b : Nat) (others : List Nat) :
    mu (others.length + 2) (a + b + others.sum) ≤
      T a + T b + (others.map T).sum := by
  have hcvx := sum_T_ge_mu (a :: b :: others) (by simp)
  simp only [List.length_cons, List.sum_cons, List.map_cons] at hcvx
  rw [show others.length + 1 + 1 = others.length + 2 by omega,
      show a + (b + others.sum) = a + b + others.sum by omega] at hcvx
  omega

end ConnectedSetsBlockBound

#print axioms ConnectedSetsBlockBound.sum_T_ge_mu
#print axioms ConnectedSetsBlockBound.mu_superadd
#print axioms ConnectedSetsBlockBound.ear_step_subcase1
#print axioms ConnectedSetsBlockBound.ear_step_subcase2
#print axioms ConnectedSetsBlockBound.ear_step_subcase3
#print axioms ConnectedSetsBlockBound.ear_step_subcase4
#print axioms ConnectedSetsBlockBound.ear_step_subcase5a
#print axioms ConnectedSetsBlockBound.ear_step_subcase5b_le1
#print axioms ConnectedSetsBlockBound.ear_step_subcase5b_eq2
#print axioms ConnectedSetsBlockBound.base_case_cycle_bound
#print axioms ConnectedSetsBlockBound.ear_blocks_aug_one
#print axioms ConnectedSetsBlockBound.ear_blocks_aug_two
#print axioms ConnectedSetsBlockBound.ear_blocks_split_vertex
