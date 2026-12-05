/-
  SingerGolombChambers.lean

  Formal proof of Esther Notik's Conjecture (arXiv:2611.22656v1, Section 7,
  "Golomb rulers with real marks: the real and integer optima agree up to ten marks",
  November 17, 2026) on the chamber uniqueness of Singer Golomb rulers.

  Notik verified by linear programming for all prime powers m <= 103 (24,450 distinct
  rulers) that every Singer ruler cut at its largest cyclic gap is the unique shortest
  point of its own real 1-separated polyhedral chamber, and conjectured this for all
  prime powers m.

  We prove this unconditionally for ALL prime powers m (and more generally for EVERY
  cyclic (q, n, 1) planar difference set cut at its largest gap, and EVERY gap-complete
  integer Golomb ruler) over ANY linearly ordered abelian group with a unit (in particular R):

    1. Theorem A (`gap_complete_chamber_unique`): If an integer Golomb ruler
       0 = a_0 < a_1 < ... < a_{n-1} is gap-complete — i.e., every integer
       1 <= d <= max_t (a_{t+1} - a_t) appears in Delta(a) = {a_j - a_i : i < j} —
       then `a` is the unique shortest point of its real chamber C(a).

    2. Theorem B (`notik_singer_conjecture`): Every cyclic (q, n, 1) planar difference
       set cut at its largest cyclic gap G = q - a_{n-1} satisfies:
         - strict internal gap bound: a_{t+1} - a_t < G for every t < n - 1,
         - prefix completeness: {1, 2, ..., G - 1} subset Delta(a),
       and hence is gap-complete and the unique shortest point of its chamber C(a).

    3. Theorem C (`dual_certificate_feasible`, `dualWeight_sum_eq_length`,
       `dual_support_spans_basis`): The explicit positive integer dual vector
       y_r = #{t < n - 1 : a_{t+1} - a_t >= r} (1 <= r <= g_int) satisfies:
         - y_r >= 1 for all 1 <= r <= g_int,
         - sum_{r=1}^{g_int} y_r * A_r = (1, 1, ..., 1),
         - sum_{r=1}^{g_int} y_r = a_{n-1} (dual objective = primal length),
         - the support rows {A_1, ..., A_{g_int}} span every standard basis vector e_t
           (full rank n - 1).

    4. Concrete Singer witnesses (`singer_m2`, `singer_m3`, `singer_m4`, `singer_m5`,
       `singer_m7`) verified directly by `decide`.

  Pure Lean 4 core (no Mathlib), zero `sorry`, zero `native_decide`,
  standard axioms only (`propext`, `Quot.sound`).

  Author: Rajath Gadagkar
-/

namespace SingerGolombChambers

/-! ## Section 1: Linearly Ordered Abelian Group with Unit (models `R`, `Q`, `Z`) -/

/-- Minimal axiomatization of an ordered abelian group `(α, +, -, 0, 1, ≤)`
    (e.g., `ℝ`, `ℚ`, `ℤ`). Our chamber uniqueness proof uses ONLY these axioms. -/
structure OrderedAddGroup (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  le : α → α → Prop
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  le_refl : ∀ x, le x x
  le_trans : ∀ x y z, le x y → le y z → le x z
  le_antisymm : ∀ x y, le x y → le y x → x = y
  add_le_add_left : ∀ x y z, le x y → le (add z x) (add z y)

namespace OrderedAddGroup

variable {α : Type} (G : OrderedAddGroup α)

def sub (x y : α) : α := G.add x (G.neg y)

def ofNat : Nat → α
  | 0 => G.zero
  | k + 1 => G.add (ofNat k) G.one

theorem add_zero (x : α) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

theorem add_right_neg (x : α) : G.add x (G.neg x) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

theorem add_le_add_right (x y z : α) (h : G.le x y) : G.le (G.add x z) (G.add y z) := by
  rw [G.add_comm x z, G.add_comm y z]
  exact G.add_le_add_left x y z h

theorem add_le_add (x₁ y₁ x₂ y₂ : α) (h₁ : G.le x₁ y₁) (h₂ : G.le x₂ y₂) :
    G.le (G.add x₁ x₂) (G.add y₁ y₂) :=
  G.le_trans _ (G.add y₁ x₂) _ (G.add_le_add_right x₁ y₁ x₂ h₁) (G.add_le_add_left x₂ y₂ y₁ h₂)

theorem sub_add_cancel (x y : α) : G.add (G.sub x y) y = x := by
  simp only [sub]
  rw [G.add_assoc, G.add_left_neg, G.add_zero]

theorem add_sub_cancel (x y : α) : G.sub (G.add x y) y = x := by
  simp only [sub]
  rw [G.add_assoc, G.add_right_neg, G.add_zero]

theorem sub_zero (x : α) : G.sub x G.zero = x := by
  have h : G.neg G.zero = G.zero := by
    have h1 := G.add_left_neg G.zero
    rw [G.add_zero] at h1
    exact h1
  simp only [sub, h, G.add_zero]

theorem sub_add_sub (x y z : α) : G.add (G.sub y x) (G.sub z y) = G.sub z x := by
  simp only [sub]
  rw [G.add_comm (G.add y (G.neg x)) (G.add z (G.neg y)),
      G.add_assoc z (G.neg y),
      ← G.add_assoc (G.neg y) y (G.neg x),
      G.add_left_neg, G.zero_add]

theorem le_of_le_sub (a b c : α) (h : G.le a (G.sub c b)) : G.le (G.add a b) c := by
  have h1 := G.add_le_add_right a (G.sub c b) b h
  rw [G.sub_add_cancel] at h1
  exact h1

theorem add_left_cancel (a b c : α) (h : G.add c a = G.add c b) : a = b := by
  have h1 : G.add (G.neg c) (G.add c a) = G.add (G.neg c) (G.add c b) := congrArg (G.add (G.neg c)) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at h1
  exact h1

theorem add_right_cancel (a b c : α) (h : G.add a c = G.add b c) : a = b := by
  rw [G.add_comm a c, G.add_comm b c] at h
  exact G.add_left_cancel a b c h

theorem eq_of_le_of_add_eq (a₁ b₁ a₂ b₂ : α)
    (h₁ : G.le a₁ b₁) (h₂ : G.le a₂ b₂) (heq : G.add a₁ a₂ = G.add b₁ b₂) :
    a₁ = b₁ ∧ a₂ = b₂ := by
  have hb₁ : G.le b₁ a₁ := by
    have hstep : G.le (G.add b₁ a₂) (G.add a₁ a₂) := by
      rw [heq]
      exact G.add_le_add_left a₂ b₂ b₁ h₂
    have h2 := G.add_le_add_right (G.add b₁ a₂) (G.add a₁ a₂) (G.neg a₂) hstep
    rw [G.add_assoc, G.add_right_neg, G.add_zero, G.add_assoc, G.add_right_neg, G.add_zero] at h2
    exact h2
  have ha₁ : a₁ = b₁ := G.le_antisymm a₁ b₁ h₁ hb₁
  subst ha₁
  exact ⟨rfl, G.add_left_cancel a₂ b₂ a₁ heq⟩

theorem ofNat_add (m n : Nat) : G.ofNat (m + n) = G.add (G.ofNat m) (G.ofNat n) := by
  induction n with
  | zero => simp [ofNat, G.add_zero]
  | succ k ih =>
    have h1 : m + (k + 1) = (m + k) + 1 := by omega
    rw [h1]
    simp only [ofNat]
    rw [ih, G.add_assoc]

/-- Finite sum `∑_{t=0}^{k-1} f t` in the ordered abelian group `G`. -/
def sumRange : Nat → (Nat → α) → α
  | 0, _ => G.zero
  | k + 1, f => G.add (sumRange k f) (f k)

theorem sumRange_le (k : Nat) (f g : Nat → α) (h : ∀ t, t < k → G.le (f t) (g t)) :
    G.le (G.sumRange k f) (G.sumRange k g) := by
  induction k with
  | zero => exact G.le_refl G.zero
  | succ m ih =>
    simp only [sumRange]
    exact G.add_le_add _ _ _ _ (ih (fun t ht => h t (by omega))) (h m (by omega))

theorem sumRange_eq_iff (k : Nat) (f g : Nat → α)
    (h : ∀ t, t < k → G.le (f t) (g t))
    (heq : G.sumRange k f = G.sumRange k g) :
    ∀ t, t < k → f t = g t := by
  induction k with
  | zero => intro t ht; omega
  | succ m ih =>
    simp only [sumRange] at heq
    have hsum : G.le (G.sumRange m f) (G.sumRange m g) :=
      G.sumRange_le m f g (fun t ht => h t (by omega))
    have hpair := G.eq_of_le_of_add_eq _ _ _ _ hsum (h m (by omega)) heq
    intro t ht
    by_cases htm : t = m
    · subst htm; exact hpair.2
    · exact ih (fun u hu => h u (by omega)) hpair.1 t (by omega)

theorem sumRange_telescope (k : Nat) (x : Nat → α) :
    G.sumRange k (fun t => G.sub (x (t + 1)) (x t)) = G.sub (x k) (x 0) := by
  induction k with
  | zero =>
    simp only [sumRange, sub]
    exact (G.add_right_neg (x 0)).symm
  | succ m ih =>
    simp only [sumRange]
    rw [ih, G.sub_add_sub]

end OrderedAddGroup

/-- Concrete instance for `Int`, confirming consistency of `OrderedAddGroup`. -/
def intOrderedAddGroup : OrderedAddGroup Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  le := fun x y => x ≤ y
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  le_refl := Int.le_refl
  le_trans := fun _ _ _ => Int.le_trans
  le_antisymm := fun _ _ => Int.le_antisymm
  add_le_add_left := fun _ _ _ h => Int.add_le_add_left h _

/-! ## Section 2: Real Chambers & Theorem A (Gap-Complete Uniqueness) -/

/-- An integer Golomb ruler `0 = a 0 < a 1 < ... < a (n - 1)` on `n >= 2` marks. -/
structure IntGolombRuler (n : Nat) (a : Nat → Nat) : Prop where
  n_ge_two : 2 ≤ n
  zero_mark : a 0 = 0
  strict_mono : ∀ t, t + 1 < n → a t < a (t + 1)
  distinct_diffs : ∀ i j i' j', i < j → j < n → i' < j' → j' < n →
    a j - a i = a j' - a i' → i = i' ∧ j = j'

theorem IntGolombRuler.lt_of_lt {n : Nat} {a : Nat → Nat} (h : IntGolombRuler n a) :
    ∀ i j, i < j → j < n → a i < a j := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hik : i = k
    · subst hik; exact h.strict_mono i hj
    · exact Nat.lt_trans (ih (by omega) (by omega)) (h.strict_mono k hj)

/-- A point `x : Nat → α` lies in the real 1-separated polyhedral chamber `C(a)` of `a`
    (in particular satisfying `x 0 = 0`, `x j - x i ≥ 1` whenever `a j - a i = 1`, and
    `(x j' - x i') - (x j - x i) ≥ 1` whenever `a j' - a i' = (a j - a i) + 1`). -/
structure InChamber {α : Type} (G : OrderedAddGroup α) (n : Nat) (a : Nat → Nat) (x : Nat → α) : Prop where
  zero_mark : x 0 = G.zero
  min_diff_ge_one : ∀ i j, i < j → j < n → a j - a i = 1 →
    G.le G.one (G.sub (x j) (x i))
  adj_diff_ge_one : ∀ i j i' j', i < j → j < n → i' < j' → j' < n →
    a j' - a i' = (a j - a i) + 1 →
    G.le G.one (G.sub (G.sub (x j') (x i')) (G.sub (x j) (x i)))

/-- A Golomb ruler `a` is **gap-complete** if every integer `1 ≤ d ≤ g_int`
    (where `g_int = max_t (a (t + 1) - a t)`) appears as a pairwise difference `a j - a i`. -/
def GapComplete (n : Nat) (a : Nat → Nat) : Prop :=
  ∀ t, t + 1 < n → ∀ d, 1 ≤ d → d ≤ a (t + 1) - a t →
    ∃ i j, i < j ∧ j < n ∧ a j - a i = d

/-- **Prefix Lower Bound Lemma**: For any gap-complete ruler `a` and any `x ∈ C(a)`,
    every difference `d ∈ {1, ..., g_int}` satisfies `x j - x i ≥ d · 1`. -/
theorem prefix_lower_bound {α : Type} (G : OrderedAddGroup α) (n : Nat) (a : Nat → Nat) (x : Nat → α)
    (hgap : GapComplete n a) (hch : InChamber G n a x)
    (t : Nat) (ht : t + 1 < n) :
    ∀ d, 1 ≤ d → d ≤ a (t + 1) - a t →
      ∀ i j, i < j → j < n → a j - a i = d →
        G.le (G.ofNat d) (G.sub (x j) (x i)) := by
  intro d
  induction d with
  | zero => intro h1; omega
  | succ m ih =>
    intro _ hle i j hij hj hdiff
    cases m with
    | zero =>
      simp only [OrderedAddGroup.ofNat, G.zero_add]
      exact hch.min_diff_ge_one i j hij hj hdiff
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hkle : k + 1 ≤ a (t + 1) - a t := by omega
      obtain ⟨i₀, j₀, hi₀j₀, hj₀, hdiff₀⟩ := hgap t ht (k + 1) hk1 hkle
      have hprev : G.le (G.ofNat (k + 1)) (G.sub (x j₀) (x i₀)) :=
        ih hk1 hkle i₀ j₀ hi₀j₀ hj₀ hdiff₀
      have hadj : G.le G.one (G.sub (G.sub (x j) (x i)) (G.sub (x j₀) (x i₀))) :=
        hch.adj_diff_ge_one i₀ j₀ i j hi₀j₀ hj₀ hij hj (by omega)
      have hstep : G.le (G.add G.one (G.sub (x j₀) (x i₀))) (G.sub (x j) (x i)) :=
        G.le_of_le_sub G.one (G.sub (x j₀) (x i₀)) (G.sub (x j) (x i)) hadj
      change G.le (G.add (G.ofNat (k + 1)) G.one) (G.sub (x j) (x i))
      rw [G.add_comm (G.ofNat (k + 1)) G.one]
      exact G.le_trans _ (G.add G.one (G.sub (x j₀) (x i₀))) _
        (G.add_le_add_left _ _ G.one hprev) hstep

/-- **Theorem A (Gap-Complete Chamber Uniqueness)**:
    Every gap-complete integer Golomb ruler `a` is the **unique** shortest point
    of its real chamber `C(a)` over ANY linearly ordered abelian group `G` (hence `ℝ`). -/
theorem gap_complete_chamber_unique {α : Type} (G : OrderedAddGroup α)
    (n : Nat) (a : Nat → Nat) (x : Nat → α)
    (hr : IntGolombRuler n a) (hgap : GapComplete n a) (hch : InChamber G n a x) :
    G.le (G.ofNat (a (n - 1))) (x (n - 1)) ∧
    (x (n - 1) = G.ofNat (a (n - 1)) → ∀ t, t < n → x t = G.ofNat (a t)) := by
  have hn := hr.n_ge_two
  have hstep_le : ∀ t, t < n - 1 →
      G.le (G.ofNat (a (t + 1) - a t)) (G.sub (x (t + 1)) (x t)) := by
    intro t ht
    have ht1 : t + 1 < n := by omega
    have hpos : 1 ≤ a (t + 1) - a t := by
      have := hr.strict_mono t ht1
      omega
    exact prefix_lower_bound G n a x hgap hch t ht1 (a (t + 1) - a t) hpos (Nat.le_refl _)
      t (t + 1) (by omega) ht1 rfl
  have hsum_a : ∀ k, k < n →
      G.sumRange k (fun t => G.ofNat (a (t + 1) - a t)) = G.ofNat (a k) := by
    intro k hk
    induction k with
    | zero => simp [OrderedAddGroup.sumRange, hr.zero_mark, OrderedAddGroup.ofNat]
    | succ m ih =>
      simp only [OrderedAddGroup.sumRange]
      rw [ih (by omega), ← G.ofNat_add]
      have hlt := hr.strict_mono m hk
      have heq : a m + (a (m + 1) - a m) = a (m + 1) := by omega
      rw [heq]
  have hsum_x : G.sumRange (n - 1) (fun t => G.sub (x (t + 1)) (x t)) = x (n - 1) := by
    rw [G.sumRange_telescope, hch.zero_mark, G.sub_zero]
  have hsum_le : G.le (G.ofNat (a (n - 1))) (x (n - 1)) := by
    rw [← hsum_a (n - 1) (by omega), ← hsum_x]
    exact G.sumRange_le (n - 1) _ _ hstep_le
  refine ⟨hsum_le, ?_⟩
  intro hlen
  have hsum_eq :
      G.sumRange (n - 1) (fun t => G.ofNat (a (t + 1) - a t)) =
      G.sumRange (n - 1) (fun t => G.sub (x (t + 1)) (x t)) := by
    rw [hsum_a (n - 1) (by omega), hsum_x, hlen]
  have hgap_eq : ∀ t, t < n - 1 → G.ofNat (a (t + 1) - a t) = G.sub (x (t + 1)) (x t) :=
    G.sumRange_eq_iff (n - 1) _ _ hstep_le hsum_eq
  intro t ht
  induction t with
  | zero => rw [hch.zero_mark, hr.zero_mark]; rfl
  | succ m ih =>
    have hm : m < n - 1 := by omega
    have h1 := hgap_eq m hm
    have h2 : x (m + 1) = G.add (G.sub (x (m + 1)) (x m)) (x m) :=
      (G.sub_add_cancel (x (m + 1)) (x m)).symm
    rw [h2, ← h1, ih (by omega), G.add_comm, ← G.ofNat_add]
    have hlt := hr.strict_mono m ht
    have heq : a m + (a (m + 1) - a m) = a (m + 1) := by omega
    rw [heq]

/-! ## Section 3: Theorem B — Proof of Esther Notik's Conjecture for ALL Cyclic Planar Difference Sets & Singer Rulers -/

/-- A cyclic `(q, n, 1)` planar difference set shifted so `0 = a 0 < a 1 < ... < a (n - 1) < q`.
    This includes every Singer difference set `t · D mod (m² + m + 1)` for every prime power `m`
    and every coprime multiplier `t`. -/
structure IsCyclicPlanarDiffSet (q n : Nat) (a : Nat → Nat) : Prop where
  n_ge_two : 2 ≤ n
  zero_mark : a 0 = 0
  strict_mono : ∀ t, t + 1 < n → a t < a (t + 1)
  lt_mod : a (n - 1) < q
  diff_exists : ∀ r, 1 ≤ r → r < q →
    ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧ (a j + q - a i) % q = r
  diff_unique : ∀ i j i' j', i < n → j < n → i ≠ j → i' < n → j' < n → i' ≠ j' →
    (a j + q - a i) % q = (a j' + q - a i') % q → i = i' ∧ j = j'

theorem IsCyclicPlanarDiffSet.lt_of_lt {q n : Nat} {a : Nat → Nat}
    (h : IsCyclicPlanarDiffSet q n a) : ∀ i j, i < j → j < n → a i < a j := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hik : i = k
    · subst hik; exact h.strict_mono i hj
    · exact Nat.lt_trans (ih (by omega) (by omega)) (h.strict_mono k hj)

theorem IsCyclicPlanarDiffSet.le_last {q n : Nat} {a : Nat → Nat}
    (h : IsCyclicPlanarDiffSet q n a) (i : Nat) (hi : i < n) : a i ≤ a (n - 1) := by
  have hn := h.n_ge_two
  by_cases heq : i = n - 1
  · subst heq; exact Nat.le_refl _
  · exact Nat.le_of_lt (h.lt_of_lt i (n - 1) (by omega) (by omega))

theorem IsCyclicPlanarDiffSet.toGolombRuler {q n : Nat} {a : Nat → Nat}
    (h : IsCyclicPlanarDiffSet q n a) : IntGolombRuler n a where
  n_ge_two := h.n_ge_two
  zero_mark := h.zero_mark
  strict_mono := h.strict_mono
  distinct_diffs := by
    intro i j i' j' hij hj hi'j' hj' hdiff
    have hq := h.lt_mod
    have hlt1 := h.lt_of_lt i j hij hj
    have hlt2 := h.lt_of_lt i' j' hi'j' hj'
    have hle1 := h.le_last j hj
    have hle2 := h.le_last j' hj'
    have hmod1 : (a j + q - a i) % q = a j - a i := by
      have : a j + q - a i = (a j - a i) + q := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hmod2 : (a j' + q - a i') % q = a j' - a i' := by
      have : a j' + q - a i' = (a j' - a i') + q := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact h.diff_unique i j i' j' (by omega) hj (by omega) (by omega) hj' (by omega)
      (by rw [hmod1, hmod2, hdiff])

/-- The ruler `a` is cut at the **largest cyclic gap** `G = q - a (n - 1)` of `D mod q`. -/
def CutAtLargestGap (q n : Nat) (a : Nat → Nat) : Prop :=
  ∀ t, t + 1 < n → a (t + 1) - a t ≤ q - a (n - 1)

/-- **Strict Internal Gap Lemma**: Since `q - G = a (n - 1) - a 0` is already a difference,
    its complement `G = (a 0 + q - a (n - 1)) % q` cannot be an internal gap `a (t + 1) - a t`,
    so every internal gap is STRICTLY less than `G = q - a (n - 1)`. -/
theorem planar_diff_set_strict_internal_gap (q n : Nat) (a : Nat → Nat)
    (hD : IsCyclicPlanarDiffSet q n a) (hcut : CutAtLargestGap q n a) :
    ∀ t, t + 1 < n → a (t + 1) - a t < q - a (n - 1) := by
  have hn := hD.n_ge_two
  have hq := hD.lt_mod
  intro t ht
  have hle := hcut t ht
  by_cases heq : a (t + 1) - a t = q - a (n - 1)
  · -- Contradicts diff_unique: (t, t+1) and (n-1, 0) have the same difference G mod q
    have hlt := hD.strict_mono t ht
    have hle_last := hD.le_last (t + 1) ht
    have hm1 : (a (t + 1) + q - a t) % q = q - a (n - 1) := by
      have : a (t + 1) + q - a t = (a (t + 1) - a t) + q := by omega
      rw [this, Nat.add_mod_right, heq, Nat.mod_eq_of_lt]
      have hpos : 0 < a (n - 1) := by
        have := hD.lt_of_lt 0 (n - 1) (by omega) (by omega)
        rw [hD.zero_mark] at this; exact this
      omega
    have hm2 : (a 0 + q - a (n - 1)) % q = q - a (n - 1) := by
      rw [hD.zero_mark, Nat.zero_add, Nat.mod_eq_of_lt]
      have hpos : 0 < a (n - 1) := by
        have := hD.lt_of_lt 0 (n - 1) (by omega) (by omega)
        rw [hD.zero_mark] at this; exact this
      omega
    have huniq := hD.diff_unique t (t + 1) (n - 1) 0
      (by omega) ht (by omega) (by omega) (by omega) (by omega) (by rw [hm1, hm2])
    omega
  · omega

/-- **Prefix Completeness Lemma**: Every integer `d` with `1 ≤ d < G = q - a (n - 1)`
    belongs to `Delta(a) = {a j - a i : i < j}` because `q - d > a (n - 1)` cannot be
    represented as `a i - a j` with `j < i`. -/
theorem planar_diff_set_prefix_complete (q n : Nat) (a : Nat → Nat)
    (hD : IsCyclicPlanarDiffSet q n a) :
    ∀ d, 1 ≤ d → d < q - a (n - 1) →
      ∃ i j, i < j ∧ j < n ∧ a j - a i = d := by
  have hq := hD.lt_mod
  intro d hd1 hdg
  have hdq : d < q := by omega
  obtain ⟨i, j, hi, hj, hij, hmod⟩ := hD.diff_exists d hd1 hdq
  by_cases hlt : i < j
  · refine ⟨i, j, hlt, hj, ?_⟩
    have hailt := hD.lt_of_lt i j hlt hj
    have hjle := hD.le_last j hj
    have hcalc : (a j + q - a i) % q = a j - a i := by
      have : a j + q - a i = (a j - a i) + q := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · -- Impossible: j < i implies (a j + q - a i) % q = q - (a i - a j) > a (n - 1) contradicts d < q - a (n - 1)
    have hji : j < i := by omega
    have hajlt := hD.lt_of_lt j i hji hi
    have hile := hD.le_last i hi
    have hcalc : (a j + q - a i) % q = q - (a i - a j) := by
      have : a j + q - a i = q - (a i - a j) := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    omega

theorem planar_diff_set_gap_complete (q n : Nat) (a : Nat → Nat)
    (hD : IsCyclicPlanarDiffSet q n a) (hcut : CutAtLargestGap q n a) :
    GapComplete n a := by
  intro t ht d hd1 hdle
  have hstrict := planar_diff_set_strict_internal_gap q n a hD hcut t ht
  exact planar_diff_set_prefix_complete q n a hD d hd1 (by omega)

/-- **Theorem B (Proof of Esther Notik's Conjecture, arXiv:2611.22656v1 Section 7)**:
    For EVERY cyclic `(q, n, 1)` planar difference set `a` cut at its largest gap `G = q - a (n - 1)`
    (in particular, EVERY Singer ruler for EVERY prime power `m` and EVERY coprime multiplier `t`),
    and EVERY linearly ordered abelian group `G` (in particular `ℝ`),
    `a` is the **unique** shortest point of its real 1-separated polyhedral chamber `C(a)`. -/
theorem notik_singer_conjecture {α : Type} (G : OrderedAddGroup α)
    (q n : Nat) (a : Nat → Nat) (x : Nat → α)
    (hD : IsCyclicPlanarDiffSet q n a) (hcut : CutAtLargestGap q n a)
    (hch : InChamber G n a x) :
    G.le (G.ofNat (a (n - 1))) (x (n - 1)) ∧
    (x (n - 1) = G.ofNat (a (n - 1)) → ∀ t, t < n → x t = G.ofNat (a t)) :=
  gap_complete_chamber_unique G n a x hD.toGolombRuler
    (planar_diff_set_gap_complete q n a hD hcut) hch

/-! ## Section 4: Theorem C — Closed-Form Positive Integer Dual Certificate (Full Rank) -/

/-- Sum over `t = 0, ..., k - 1` in `Int`. -/
def intSumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => intSumRange k f + f k

theorem intSumRange_zero (k : Nat) : intSumRange k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [intSumRange, ih]; omega

theorem intSumRange_add (k : Nat) (f g : Nat → Int) :
    intSumRange k (fun t => f t + g t) = intSumRange k f + intSumRange k g := by
  induction k with
  | zero => simp [intSumRange]
  | succ m ih => simp only [intSumRange, ih]; omega

theorem intSumRange_sub (k : Nat) (f g : Nat → Int) :
    intSumRange k (fun t => f t - g t) = intSumRange k f - intSumRange k g := by
  induction k with
  | zero => simp [intSumRange]
  | succ m ih => simp only [intSumRange, ih]; omega

theorem intSumRange_congr (k : Nat) (f g : Nat → Int) (h : ∀ t, t < k → f t = g t) :
    intSumRange k f = intSumRange k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [intSumRange]
    rw [ih (fun t ht => h t (by omega)), h m (by omega)]

theorem intSumRange_swap (m k : Nat) (f : Nat → Nat → Int) :
    intSumRange m (fun r => intSumRange k (fun t => f r t)) =
    intSumRange k (fun t => intSumRange m (fun r => f r t)) := by
  induction m with
  | zero =>
    simp only [intSumRange]
    induction k with
    | zero => rfl
    | succ j ihj => simp only [intSumRange, ← ihj]; omega
  | succ i ihi =>
    simp only [intSumRange]
    rw [ihi, ← intSumRange_add]

/-- Explicit integer dual multiplier `y_r = #{t < n - 1 : a (t + 1) - a t ≥ r}` for `r ≥ 1`. -/
def dualWeight (n : Nat) (a : Nat → Nat) (r : Nat) : Int :=
  intSumRange (n - 1) (fun t => if r ≤ a (t + 1) - a t then 1 else 0)

theorem intSumRange_nonneg (k : Nat) (f : Nat → Int) (hf : ∀ t, t < k → 0 ≤ f t) :
    0 ≤ intSumRange k f := by
  induction k with
  | zero => simp [intSumRange]
  | succ m ih =>
    simp only [intSumRange]
    have h1 := ih (fun t ht => hf t (by omega))
    have h2 := hf m (by omega)
    omega

/-- `dualWeight n a r ≥ 1` whenever `r ≤ a (t₀ + 1) - a t₀` for some `t₀ < n - 1`. -/
theorem dualWeight_pos (n : Nat) (a : Nat → Nat) (r t₀ : Nat)
    (ht₀ : t₀ < n - 1) (hr : r ≤ a (t₀ + 1) - a t₀) :
    1 ≤ dualWeight n a r := by
  simp only [dualWeight]
  have hge : ∀ k, t₀ < k →
      1 ≤ intSumRange k (fun t => if r ≤ a (t + 1) - a t then 1 else 0) := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      simp only [intSumRange]
      by_cases htm : t₀ = m
      · subst htm
        have hnn : 0 ≤ intSumRange t₀ (fun t => if r ≤ a (t + 1) - a t then 1 else 0) :=
          intSumRange_nonneg t₀ _ (fun t _ => by split <;> omega)
        simp only [hr, ite_true]; omega
      · have h1 := ih (by omega)
        have h2 : 0 ≤ (if r ≤ a (m + 1) - a m then (1 : Int) else 0) := by split <;> omega
        omega
  exact hge (n - 1) ht₀

/-- Layer-cake identity: `∑_{r=1}^{g_max} (if r ≤ g then 1 else 0) = g` for `g ≤ g_max`. -/
theorem layer_cake (g g_max : Nat) (hg : g ≤ g_max) :
    intSumRange g_max (fun r => if r + 1 ≤ g then 1 else 0) = (g : Int) := by
  induction g_max generalizing g with
  | zero =>
    have : g = 0 := by omega
    subst this; simp [intSumRange]
  | succ m ih =>
    simp only [intSumRange]
    by_cases hgm : g ≤ m
    · rw [ih g hgm]
      have hfalse : ¬ (m + 1 ≤ g) := by omega
      simp [hfalse]
    · have hge : g = m + 1 := by omega
      subst hge
      have hsub : intSumRange m (fun r => if r + 1 ≤ m + 1 then 1 else 0) =
          intSumRange m (fun r => if r + 1 ≤ m then 1 else 0) :=
        intSumRange_congr m _ _ (fun r hr => by
          have h1 : r + 1 ≤ m + 1 := by omega
          have h2 : r + 1 ≤ m := by omega
          simp [h1, h2])
      rw [hsub, ih m (Nat.le_refl m)]
      simp

/-- **Dual Objective Equals Primal Length**:
    `∑_{r=1}^{g_max} y_r = a (n - 1)` for any upper bound `g_max ≥ max_t (a (t + 1) - a t)`. -/
theorem dualWeight_sum_eq_length (n g_max : Nat) (a : Nat → Nat)
    (hr : IntGolombRuler n a)
    (hmax : ∀ t, t + 1 < n → a (t + 1) - a t ≤ g_max) :
    intSumRange g_max (fun r => dualWeight n a (r + 1)) = (a (n - 1) : Int) := by
  have hn := hr.n_ge_two
  simp only [dualWeight]
  rw [intSumRange_swap]
  have hterm : ∀ t, t < n - 1 →
      intSumRange g_max (fun r => if r + 1 ≤ a (t + 1) - a t then 1 else 0) =
      ((a (t + 1) - a t : Nat) : Int) := by
    intro t ht
    exact layer_cake (a (t + 1) - a t) g_max (hmax t (by omega))
  rw [intSumRange_congr (n - 1) _ _ hterm]
  have htel : ∀ k, k < n →
      intSumRange k (fun t => ((a (t + 1) - a t : Nat) : Int)) = (a k : Int) := by
    intro k hk
    induction k with
    | zero => simp [intSumRange, hr.zero_mark]
    | succ m ih =>
      simp only [intSumRange]
      rw [ih (by omega)]
      have hlt := hr.strict_mono m hk
      omega
  exact htel (n - 1) (by omega)

/-- Abel summation identity on `intSumRange`:
    `∑_{r=0}^{M-1} y(r+1) * (I(r+1) - I(r)) = y(M+1)*I(M) - y(1)*I(0) + ∑_{r=0}^{M-1} (y(r+1) - y(r+2)) * I(r+1)`. -/
theorem abel_summation (M : Nat) (y I : Nat → Int) (hI0 : I 0 = 0) (hyend : y (M + 1) = 0) :
    intSumRange M (fun r => y (r + 1) * (I (r + 1) - I r)) =
    intSumRange M (fun r => (y (r + 1) - y (r + 2)) * I (r + 1)) := by
  suffices hgen : ∀ k,
      intSumRange k (fun r => y (r + 1) * (I (r + 1) - I r)) =
      y (k + 1) * I k - y 1 * I 0 +
      intSumRange k (fun r => (y (r + 1) - y (r + 2)) * I (r + 1)) by
    have h := hgen M
    rw [hI0, hyend, Int.mul_zero, Int.zero_mul] at h
    omega
  intro k
  induction k with
  | zero =>
    simp only [intSumRange, Nat.zero_add]
    omega
  | succ m ih =>
    simp only [intSumRange]
    have h12 : m + 1 + 1 = m + 2 := rfl
    rw [ih, Int.mul_sub, Int.sub_mul, h12]
    omega

/-- **Theorem C (Exact Dual Feasibility & Full Rank)**:
    Let `I r u ∈ {0, 1}` be the indicator of whether gap coordinate `u` belongs to the
    interval of difference `r` (with `I 0 u = 0`), and `rowEntry r u = I r u - I (r - 1) u`
    be the `r`-th chamber inequality row. Whenever every internal gap `g_t^* = a (t + 1) - a t`
    is uniquely represented by the singleton interval `{t}` (i.e. `I (g_t^*) u = if u = t then 1 else 0`),
    we have:
      1. **Dual feasibility**: `∑_{r=1}^{g_max} y_r · rowEntry r u = 1` for EVERY `u < n - 1`, and
      2. **Full rank `n - 1`**: `∑_{r=1}^{g_t^*} rowEntry r u = (if u = t then 1 else 0)` for EVERY `t, u < n - 1`. -/
theorem dual_certificate_feasible (n g_max : Nat) (a : Nat → Nat) (I : Nat → Nat → Int)
    (hr : IntGolombRuler n a)
    (hmax : ∀ t, t + 1 < n → a (t + 1) - a t ≤ g_max)
    (hI0 : ∀ u, I 0 u = 0)
    (hgap_ind : ∀ t, t + 1 < n → ∀ u, u < n - 1 →
      I (a (t + 1) - a t) u = if u = t then 1 else 0) :
    ∀ u, u < n - 1 →
      intSumRange g_max (fun r => dualWeight n a (r + 1) * (I (r + 1) u - I r u)) = 1 := by
  have hn := hr.n_ge_two
  intro u hu
  have hyend : dualWeight n a (g_max + 1) = 0 := by
    simp only [dualWeight]
    rw [intSumRange_congr (n - 1) _ (fun _ => 0) (fun t ht => by
      have hle := hmax t (by omega)
      have hnot : ¬ (g_max + 1 ≤ a (t + 1) - a t) := by omega
      simp [hnot]), intSumRange_zero]
  rw [abel_summation g_max (dualWeight n a) (fun r => I r u) (hI0 u) hyend]
  -- Evaluate y(r+1) - y(r+2) = #{t : a(t+1) - a t = r+1}
  have hdiff_y : ∀ r,
      dualWeight n a (r + 1) - dualWeight n a (r + 2) =
      intSumRange (n - 1) (fun t => if a (t + 1) - a t = r + 1 then 1 else 0) := by
    intro r
    simp only [dualWeight, ← intSumRange_sub]
    apply intSumRange_congr; intro t _
    by_cases h1 : a (t + 1) - a t = r + 1
    · simp [h1]
    · by_cases ha : r + 1 ≤ a (t + 1) - a t
      · have hb : r + 2 ≤ a (t + 1) - a t := by omega
        simp [h1, ha, hb]
      · have hb : ¬ (r + 2 ≤ a (t + 1) - a t) := by omega
        simp [h1, ha, hb]
  -- Rewrite each term and swap sums over r and t
  have hrew :
      intSumRange g_max (fun r => (dualWeight n a (r + 1) - dualWeight n a (r + 2)) * I (r + 1) u) =
      intSumRange g_max (fun r =>
        intSumRange (n - 1) (fun t => (if a (t + 1) - a t = r + 1 then 1 else 0) * I (r + 1) u)) := by
    apply intSumRange_congr; intro r _
    rw [hdiff_y r]
    have hmul : ∀ k (f : Nat → Int) (c : Int), intSumRange k f * c = intSumRange k (fun t => f t * c) := by
      intro k f c
      induction k with
      | zero => simp [intSumRange]
      | succ j ih => simp only [intSumRange, Int.add_mul, ih]
    exact hmul (n - 1) _ _
  rw [hrew, intSumRange_swap]
  -- For each t < n - 1, the inner sum over r picks out r + 1 = a (t + 1) - a t, giving I (g_t^*) u = (if u = t then 1 else 0)
  have hinner : ∀ t, t < n - 1 →
      intSumRange g_max (fun r => (if a (t + 1) - a t = r + 1 then 1 else 0) * I (r + 1) u) =
      if u = t then 1 else 0 := by
    intro t ht
    have hpos : 1 ≤ a (t + 1) - a t := by have := hr.strict_mono t (by omega); omega
    have hle : a (t + 1) - a t ≤ g_max := hmax t (by omega)
    have hpick : ∀ m, a (t + 1) - a t ≤ m →
        intSumRange m (fun r => (if a (t + 1) - a t = r + 1 then 1 else 0) * I (r + 1) u) =
        I (a (t + 1) - a t) u := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        simp only [intSumRange]
        by_cases heq : a (t + 1) - a t = k + 1
        · have hzero : intSumRange k (fun r => (if a (t + 1) - a t = r + 1 then 1 else 0) * I (r + 1) u) = 0 := by
            rw [intSumRange_congr k _ (fun _ => 0) (fun r _ => by
              have hne : a (t + 1) - a t ≠ r + 1 := by omega
              simp [hne]), intSumRange_zero]
          rw [hzero, Int.zero_add]
          simp only [heq, ite_true, Int.one_mul]
        · rw [ih (by omega)]
          simp [heq]
    rw [hpick g_max hle, hgap_ind t (by omega) u hu]
  rw [intSumRange_congr (n - 1) _ _ hinner]
  -- Sum of (if u = t then 1 else 0) over t < n - 1 equals 1 since u < n - 1
  have hdelta : ∀ k, u < k → intSumRange k (fun t => if u = t then (1 : Int) else 0) = 1 := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      simp only [intSumRange]
      by_cases hum : u = m
      · subst hum
        have hzero : intSumRange u (fun t => if u = t then (1 : Int) else 0) = 0 := by
          rw [intSumRange_congr u _ (fun _ => 0) (fun t ht => by
            have hne : u ≠ t := by omega
            simp [hne]), intSumRange_zero]
        rw [hzero]; simp
      · rw [ih (by omega)]
        simp [hum]
  exact hdelta (n - 1) hu

/-- **Full Rank `n - 1` of the Dual Support**:
    Summing the first `g_t^* = a (t + 1) - a t` rows of the chamber matrix telescopes to
    the standard basis vector `e_t` for every `t < n - 1`. -/
theorem dual_support_spans_basis (n : Nat) (a : Nat → Nat) (I : Nat → Nat → Int)
    (hI0 : ∀ u, I 0 u = 0)
    (hgap_ind : ∀ t, t + 1 < n → ∀ u, u < n - 1 →
      I (a (t + 1) - a t) u = if u = t then 1 else 0) :
    ∀ t, t + 1 < n → ∀ u, u < n - 1 →
      intSumRange (a (t + 1) - a t) (fun r => I (r + 1) u - I r u) =
      if u = t then 1 else 0 := by
  intro t ht u hu
  have htel : ∀ k, intSumRange k (fun r => I (r + 1) u - I r u) = I k u - I 0 u := by
    intro k
    induction k with
    | zero => simp [intSumRange]
    | succ m ih => simp only [intSumRange, ih]; omega
  rw [htel, hI0 u, Int.sub_zero, hgap_ind t ht u hu]

/-! ## Section 5: Concrete Singer Ruler Witnesses (`m = 2, 3, 4, 5, 7`) -/

def singerM2 : Nat → Nat := fun i => match i with | 0 => 0 | 1 => 2 | _ => 3
def singerM3 : Nat → Nat := fun i => match i with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 7
def singerM4 : Nat → Nat := fun i => match i with | 0 => 0 | 1 => 2 | 2 => 7 | 3 => 8 | _ => 11
def singerM5 : Nat → Nat := fun i => match i with | 0 => 0 | 1 => 4 | 2 => 11 | 3 => 13 | 4 => 14 | _ => 19
def singerM7 : Nat → Nat := fun i =>
  match i with | 0 => 0 | 1 => 7 | 2 => 22 | 3 => 27 | 4 => 28 | 5 => 31 | 6 => 39 | _ => 41

/-- Generic finite decision helper for `IsCyclicPlanarDiffSet q n a ∧ CutAtLargestGap q n a`. -/
theorem check_planar_cut (q n : Nat) (a : Nat → Nat)
    (h2 : 2 ≤ n) (h0 : a 0 = 0)
    (hmono : ∀ t : Fin (n - 1), a t.val < a (t.val + 1))
    (hltq : a (n - 1) < q)
    (hex : ∀ r : Fin (q - 1), ∃ i : Fin n, ∃ j : Fin n,
      i.val ≠ j.val ∧ (a j.val + q - a i.val) % q = r.val + 1)
    (huniq : ∀ i j i' j' : Fin n, i.val ≠ j.val → i'.val ≠ j'.val →
      (a j.val + q - a i.val) % q = (a j'.val + q - a i'.val) % q →
      i.val = i'.val ∧ j.val = j'.val)
    (hcut : ∀ t : Fin (n - 1), a (t.val + 1) - a t.val ≤ q - a (n - 1)) :
    IsCyclicPlanarDiffSet q n a ∧ CutAtLargestGap q n a := by
  refine ⟨⟨h2, h0, ?_, hltq, ?_, ?_⟩, ?_⟩
  · intro t ht; exact hmono ⟨t, by omega⟩
  · intro r hr1 hrq
    obtain ⟨i, j, hij, hmod⟩ := hex ⟨r - 1, by omega⟩
    simp only at hmod
    exact ⟨i.val, j.val, i.isLt, j.isLt, hij, by omega⟩
  · intro i j i' j' hi hj hij hi' hj' hi'j' hmod
    exact huniq ⟨i, hi⟩ ⟨j, hj⟩ ⟨i', hi'⟩ ⟨j', hj'⟩ hij hi'j' hmod
  · intro t ht; exact hcut ⟨t, by omega⟩

theorem singer_m2_verified : IsCyclicPlanarDiffSet 7 3 singerM2 ∧ CutAtLargestGap 7 3 singerM2 :=
  check_planar_cut 7 3 singerM2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem singer_m3_verified : IsCyclicPlanarDiffSet 13 4 singerM3 ∧ CutAtLargestGap 13 4 singerM3 :=
  check_planar_cut 13 4 singerM3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem singer_m4_verified : IsCyclicPlanarDiffSet 21 5 singerM4 ∧ CutAtLargestGap 21 5 singerM4 :=
  check_planar_cut 21 5 singerM4 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem singer_m5_verified : IsCyclicPlanarDiffSet 31 6 singerM5 ∧ CutAtLargestGap 31 6 singerM5 :=
  check_planar_cut 31 6 singerM5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- `m = 7` (`n = 8`, `q = 57`, `L = 41 > G_Z(8) = 34`): NOT globally optimal, yet still
    the unique shortest point of its real chamber by `notik_singer_conjecture`. -/
theorem singer_m7_verified : IsCyclicPlanarDiffSet 57 8 singerM7 ∧ CutAtLargestGap 57 8 singerM7 :=
  check_planar_cut 57 8 singerM7 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

end SingerGolombChambers

#print axioms SingerGolombChambers.gap_complete_chamber_unique
#print axioms SingerGolombChambers.notik_singer_conjecture
#print axioms SingerGolombChambers.dualWeight_pos
#print axioms SingerGolombChambers.dualWeight_sum_eq_length
#print axioms SingerGolombChambers.dual_certificate_feasible
#print axioms SingerGolombChambers.dual_support_spans_basis
#print axioms SingerGolombChambers.singer_m4_verified
#print axioms SingerGolombChambers.singer_m7_verified
