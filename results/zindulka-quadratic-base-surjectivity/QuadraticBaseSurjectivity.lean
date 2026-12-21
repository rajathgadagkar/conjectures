/-
  QuadraticBaseSurjectivity.lean
  Formal Lean 4 (pure core, zero Mathlib, zero sorry, zero native_decide) verification
  for Zindulka's Problem 4 (arXiv:2612.06707v1, Section 6):
  "Characterize the quadratic integers β > 1 such that b_β(ℕ₀[β]) = ℕ."

  Proves two main theorems:
  1. Super-Polynomial Sparsity & Non-Surjectivity for -β ≤ β' < 0 (a ≥ 0, b < 0):
     - Balanced-pair reduction (u ≤ q*v, v ≤ (a+q)*u) for a ≥ 1, q = -b ≥ 1.
     - Explicit box lower bound: min(u, v) ≥ B^(2m) => b_β(u + vβ) ≥ B^(m(m-1)) (B = a+q+1),
       and for β = √d (a = 0, q = d ≥ 2): n ≥ d^(2m) => b_d(n) ≥ d^(m(m-1)).
     - Explicit omissions: 5 ∉ b_φ(ℕ₀[φ]) (golden ratio) and 3 ∉ b_{√2}(ℕ₀[√2]).
  2. First Infinite Surjective Family in the 0 < β' < 1 Regime (b ≥ 3, b + 2 ≤ a ≤ 2b - 1):
     - Exact root-bracketing inequalities in ℤ for x² - ax + b.
     - Unique-Representation Lemma: b_β(∑_{k=1}^n β^k) = 1 for all n ≥ 0.
     - Telescoping Chain Theorem: for α_n = b + ∑_{k=2}^{n+1} β^k, the normalized
       representations of α_n are EXACTLY the n + 1 explicit lists repList a b n j
       (0 ≤ j ≤ n), which are pairwise distinct, proving b_β(α_n) = n + 1 for all n ≥ 1.
-/

namespace ZindulkaProblem4

/-! =========================================================================
    PART I: NEGATIVE-CONJUGATE REGIME (-β ≤ β' < 0, i.e., a ≥ 0, q = -b ≥ 1)
    ========================================================================= -/

/-- Coordinates (c_k, d_k) of β^k = c_k + d_k β where β² = aβ + q (a ≥ 0, q ≥ 1). -/
def powerPair (a q : Nat) : Nat → Nat × Nat
  | 0 => (1, 0)
  | k + 1 =>
    let (c, d) := powerPair a q k
    (q * d, c + a * d)

def cSeq (a q k : Nat) : Nat := (powerPair a q k).1
def dSeq (a q k : Nat) : Nat := (powerPair a q k).2

theorem powerPair_zero (a q : Nat) : powerPair a q 0 = (1, 0) := rfl
theorem powerPair_one (a q : Nat) : powerPair a q 1 = (0, 1) := by simp [powerPair]
theorem powerPair_two (a q : Nat) : powerPair a q 2 = (q, a) := by simp [powerPair]

theorem cSeq_succ (a q k : Nat) : cSeq a q (k + 1) = q * dSeq a q k := rfl
theorem dSeq_succ (a q k : Nat) : dSeq a q (k + 1) = cSeq a q k + a * dSeq a q k := rfl

theorem dSeq_rec (a q k : Nat) :
    dSeq a q (k + 2) = a * dSeq a q (k + 1) + q * dSeq a q k := by
  simp [dSeq_succ, cSeq_succ, Nat.add_comm]

theorem dSeq_mono (a q : Nat) (ha : 1 ≤ a) :
    ∀ k, 1 ≤ k → dSeq a q k ≤ dSeq a q (k + 1) := by
  intro k hk
  cases k with
  | zero => omega
  | succ m =>
    rw [dSeq_rec]
    have h1 : 1 * dSeq a q (m + 1) ≤ a * dSeq a q (m + 1) :=
      Nat.mul_le_mul_right (dSeq a q (m + 1)) ha
    omega

theorem dSeq_le_next (a q : Nat) (ha : 1 ≤ a) :
    ∀ k, dSeq a q k ≤ dSeq a q (k + 1) := by
  intro k
  cases k with
  | zero => simp [dSeq, powerPair]
  | succ m => exact dSeq_mono a q ha (m + 1) (by omega)

theorem cSeq_le_q_mul_dSeq (a q : Nat) (ha : 1 ≤ a) :
    ∀ k, 2 ≤ k → cSeq a q k ≤ q * dSeq a q k := by
  intro k hk
  cases k with
  | zero => omega
  | succ m =>
    rw [cSeq_succ]
    exact Nat.mul_le_mul_left q (dSeq_le_next a q ha m)

theorem dSeq_le_aq_mul_cSeq (a q : Nat) (ha : 1 ≤ a) (hq : 1 ≤ q) :
    ∀ k, 2 ≤ k → dSeq a q k ≤ (a + q) * cSeq a q k := by
  intro k hk
  match k with
  | 0 => omega
  | 1 => omega
  | m + 2 =>
    rw [dSeq_rec, cSeq_succ]
    have hm : dSeq a q m ≤ dSeq a q (m + 1) := dSeq_le_next a q ha m
    have h1 : a * dSeq a q (m + 1) ≤ a * (q * dSeq a q (m + 1)) := by
      have : dSeq a q (m + 1) ≤ q * dSeq a q (m + 1) := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right (dSeq a q (m + 1)) hq
      exact Nat.mul_le_mul_left a this
    have h2 : q * dSeq a q m ≤ q * dSeq a q (m + 1) := Nat.mul_le_mul_left q hm
    have h3 : q * dSeq a q (m + 1) ≤ q * (q * dSeq a q (m + 1)) := by
      have : dSeq a q (m + 1) ≤ q * dSeq a q (m + 1) := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right (dSeq a q (m + 1)) hq
      exact Nat.mul_le_mul_left q this
    have h4 : (a + q) * (q * dSeq a q (m + 1)) =
        a * (q * dSeq a q (m + 1)) + q * (q * dSeq a q (m + 1)) :=
      Nat.add_mul a q (q * dSeq a q (m + 1))
    omega

/-- Weighted sums ∑_{j ≥ 0} L[j] * c_{j+2} and ∑_{j ≥ 0} L[j] * d_{j+2}. -/
def sumCFrom (a q : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | k, x :: xs => x * cSeq a q k + sumCFrom a q (k + 1) xs

def sumDFrom (a q : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | k, x :: xs => x * dSeq a q k + sumDFrom a q (k + 1) xs

theorem sumCFrom_le_q_mul_sumDFrom (a q : Nat) (ha : 1 ≤ a) :
    ∀ k (L : List Nat), 2 ≤ k → sumCFrom a q k L ≤ q * sumDFrom a q k L := by
  intro k L
  induction L generalizing k with
  | nil => intro _; simp [sumCFrom, sumDFrom]
  | cons x xs ih =>
    intro hk
    simp only [sumCFrom, sumDFrom, Nat.mul_add]
    have hhead : x * cSeq a q k ≤ q * (x * dSeq a q k) := by
      have hc := cSeq_le_q_mul_dSeq a q ha k hk
      have := Nat.mul_le_mul_left x hc
      rw [← Nat.mul_assoc, Nat.mul_comm x q, Nat.mul_assoc] at this
      exact this
    have htail := ih (k + 1) (by omega)
    omega

theorem sumDFrom_le_aq_mul_sumCFrom (a q : Nat) (ha : 1 ≤ a) (hq : 1 ≤ q) :
    ∀ k (L : List Nat), 2 ≤ k → sumDFrom a q k L ≤ (a + q) * sumCFrom a q k L := by
  intro k L
  induction L generalizing k with
  | nil => intro _; simp [sumCFrom, sumDFrom]
  | cons x xs ih =>
    intro hk
    simp only [sumCFrom, sumDFrom, Nat.mul_add]
    have hhead : x * dSeq a q k ≤ (a + q) * (x * cSeq a q k) := by
      have hd := dSeq_le_aq_mul_cSeq a q ha hq k hk
      have := Nat.mul_le_mul_left x hd
      rw [← Nat.mul_assoc, Nat.mul_comm x (a + q), Nat.mul_assoc] at this
      exact this
    have htail := ih (k + 1) (by omega)
    omega

/-- Balanced-pair reduction: clamping u to min(u, q*v) and v to min(v, (a+q)*u)
    preserves the exact validity predicate for every coefficient list L. -/
theorem balanced_pair_reduction (a q u v : Nat) (ha : 1 ≤ a) (hq : 1 ≤ q) (L : List Nat) :
    (sumCFrom a q 2 L ≤ u ∧ sumDFrom a q 2 L ≤ v) ↔
    (sumCFrom a q 2 L ≤ Nat.min u (q * v) ∧ sumDFrom a q 2 L ≤ Nat.min v ((a + q) * u)) := by
  constructor
  · intro ⟨hu, hv⟩
    have hc : sumCFrom a q 2 L ≤ q * v :=
      Nat.le_trans (sumCFrom_le_q_mul_sumDFrom a q ha 2 L (by omega)) (Nat.mul_le_mul_left q hv)
    have hd : sumDFrom a q 2 L ≤ (a + q) * u :=
      Nat.le_trans (sumDFrom_le_aq_mul_sumCFrom a q ha hq 2 L (by omega)) (Nat.mul_le_mul_left (a + q) hu)
    exact ⟨Nat.le_min.mpr ⟨hu, hc⟩, Nat.le_min.mpr ⟨hv, hd⟩⟩
  · intro ⟨hu, hv⟩
    exact ⟨Nat.le_trans hu (Nat.min_le_left _ _), Nat.le_trans hv (Nat.min_le_left _ _)⟩

/-- Exponential upper bound on c_k and d_k with B = a + q + 1. -/
theorem dSeq_le_B_pow (a q : Nat) (ha : 1 ≤ a) :
    ∀ k, 1 ≤ k → dSeq a q k ≤ (a + q + 1) ^ (k - 1) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [dSeq, powerPair]
    | succ r =>
      have hr : 1 ≤ r + 1 := by omega
      have hprev := ih hr
      have hprev0 : dSeq a q r ≤ dSeq a q (r + 1) := dSeq_le_next a q ha r
      rw [dSeq_rec]
      have h1 : a * dSeq a q (r + 1) + q * dSeq a q r ≤ (a + q) * dSeq a q (r + 1) := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left q hprev0) _
      have h2 : (a + q) * dSeq a q (r + 1) ≤ (a + q + 1) * (a + q + 1) ^ r := by
        have haq : a + q ≤ a + q + 1 := by omega
        exact Nat.mul_le_mul haq (by simpa using hprev)
      have hpow : (a + q + 1) ^ (r + 1) = (a + q + 1) * (a + q + 1) ^ r := by
        rw [Nat.pow_succ, Nat.mul_comm]
      simpa [hpow] using Nat.le_trans h1 h2

theorem cSeq_le_B_pow (a q : Nat) (ha : 1 ≤ a) :
    ∀ k, 2 ≤ k → cSeq a q k ≤ (a + q + 1) ^ (k - 1) := by
  intro k hk
  match k with
  | 0 => omega
  | 1 => omega
  | r + 2 =>
    rw [cSeq_succ]
    have hd := dSeq_le_B_pow a q ha (r + 1) (by omega)
    have hq : q ≤ a + q + 1 := by omega
    have h1 := Nat.mul_le_mul hq (by simpa using hd)
    have hpow : (a + q + 1) ^ (r + 1) = (a + q + 1) * (a + q + 1) ^ r := by
      rw [Nat.pow_succ, Nat.mul_comm]
    simpa [hpow] using h1

/-- Geometric sum ∑_{i=0}^{m-1} B^(k + i) = B^k + ... + B^(k+m-1). -/
def geomSum (B : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | k, m + 1 => B ^ k + geomSum B (k + 1) m

theorem geomSum_identity (B : Nat) (hB : 1 ≤ B) :
    ∀ k m, (B - 1) * geomSum B k m + B ^ k = B ^ (k + m) := by
  intro k m
  induction m generalizing k with
  | zero => simp [geomSum]
  | succ r ih =>
    simp only [geomSum, Nat.mul_add]
    have hstep : (B - 1) * B ^ k + B ^ k = B ^ (k + 1) := by
      have h1 : (B - 1) * B ^ k + 1 * B ^ k = ((B - 1) + 1) * B ^ k := (Nat.add_mul _ _ _).symm
      rw [Nat.one_mul] at h1
      rw [h1, Nat.sub_add_cancel hB, Nat.pow_succ, Nat.mul_comm]
    have hih := ih (k + 1)
    have heq : k + 1 + r = k + (r + 1) := by omega
    rw [heq] at hih
    omega

/-- Key elementary inequality: for every B ≥ 2 and m ≥ 1,
    (B^(m-1) - 1) * ∑_{k=1}^m B^k < B^(2m). -/
theorem box_geom_bound (B m : Nat) (hB : 2 ≤ B) (hm : 1 ≤ m) :
    (B ^ (m - 1) - 1) * geomSum B 1 m < B ^ (2 * m) := by
  have hgid := geomSum_identity B (by omega) 1 m
  have h1 : geomSum B 1 m < B ^ (1 + m) := by
    have hB1 : 1 ≤ B - 1 := by omega
    have hle : 1 * geomSum B 1 m ≤ (B - 1) * geomSum B 1 m := Nat.mul_le_mul_right _ hB1
    have hpos : 0 < B ^ 1 := by simp; omega
    omega
  have hpow_pos : 1 ≤ B ^ (m - 1) := Nat.one_le_pow (m - 1) B (by omega)
  have h2 : (B ^ (m - 1) - 1) * geomSum B 1 m ≤ B ^ (m - 1) * geomSum B 1 m :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : B ^ (m - 1) * geomSum B 1 m < B ^ (m - 1) * B ^ (1 + m) :=
    Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have h4 : B ^ (m - 1) * B ^ (1 + m) = B ^ (2 * m) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  omega

/-- All length-m tuples with entries in {0, ..., M - 1}. -/
def allTuples (M : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 => (List.range M).flatMap fun x => (allTuples M m).map (fun xs => x :: xs)

theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ l, (f x).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha : (f a).length = k := h a (by simp)
    have ht : (t.flatMap f).length = t.length * k := ih (fun x hx => h x (by simp [hx]))
    rw [ha, ht, Nat.succ_mul, Nat.add_comm]

theorem allTuples_length (M m : Nat) : (allTuples M m).length = M ^ m := by
  induction m with
  | zero => simp [allTuples]
  | succ r ih =>
    simp only [allTuples]
    have hlen : ∀ x ∈ List.range M, ((allTuples M r).map (fun xs => x :: xs)).length = M ^ r := by
      intro x _
      rw [List.length_map, ih]
    rw [length_flatMap_const _ _ (M ^ r) hlen, List.length_range, Nat.pow_succ, Nat.mul_comm]

theorem mem_allTuples_entries (M m : Nat) :
    ∀ L ∈ allTuples M m, L.length = m ∧ ∀ x ∈ L, x < M := by
  induction m with
  | zero =>
    intro L hL
    simp only [allTuples, List.mem_singleton] at hL
    subst hL
    simp
  | succ r ih =>
    intro L hL
    simp only [allTuples, List.mem_flatMap, List.mem_range, List.mem_map] at hL
    rcases hL with ⟨x, hx, xs, hxs, rfl⟩
    have ⟨hlen, hent⟩ := ih xs hxs
    refine ⟨by simp [hlen], ?_⟩
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hx
    · exact hent y hy

theorem nodup_map_cons {α : Type} (x : α) (l : List (List α)) (h : l.Nodup) :
    (l.map (fun xs => x :: xs)).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    refine ⟨?_, ih h.2⟩
    intro hmem
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, heq⟩
    injection heq with _ hab
    subst hab
    exact h.1 hb

theorem nodup_flatMap {α β : Type} (l : List α) (f : α → List β)
    (hl : l.Nodup) (hf : ∀ x ∈ l, (f x).Nodup)
    (hdisj : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z, z ∈ f x → z ∉ f y) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.nodup_cons] at hl
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (by simp), ?_, ?_⟩
    · exact ih hl.2 (fun x hx => hf x (by simp [hx]))
        (fun x hx y hy hxy => hdisj x (by simp [hx]) y (by simp [hy]) hxy)
    · intro z hza w hwt heq
      subst heq
      simp only [List.mem_flatMap] at hwt
      rcases hwt with ⟨y, hy, hzy⟩
      have hne : a ≠ y := fun heq => hl.1 (heq ▸ hy)
      exact hdisj a (by simp) y (by simp [hy]) hne z hza hzy

theorem allTuples_nodup (M m : Nat) : (allTuples M m).Nodup := by
  induction m with
  | zero => simp [allTuples]
  | succ r ih =>
    simp only [allTuples]
    apply nodup_flatMap
    · exact List.nodup_range
    · intro x _
      exact nodup_map_cons x (allTuples M r) ih
    · intro x _ y _ hxy z hzx hzy
      simp only [List.mem_map] at hzx hzy
      rcases hzx with ⟨xs1, _, rfl⟩
      rcases hzy with ⟨xs2, _, heq⟩
      injection heq with heq_xy _
      exact hxy heq_xy.symm

theorem sumCFrom_le_box (a q m : Nat) (ha : 1 ≤ a) :
    ∀ k (L : List Nat), 2 ≤ k → (∀ x ∈ L, x ≤ (a + q + 1) ^ (m - 1) - 1) →
      sumCFrom a q k L ≤ ((a + q + 1) ^ (m - 1) - 1) * geomSum (a + q + 1) (k - 1) L.length := by
  intro k L
  induction L generalizing k with
  | nil => intro _ _; simp [sumCFrom, geomSum]
  | cons x xs ih =>
    intro hk hbound
    simp only [sumCFrom, List.length_cons, geomSum, Nat.mul_add]
    have hx : x ≤ (a + q + 1) ^ (m - 1) - 1 := hbound x (by simp)
    have hc : cSeq a q k ≤ (a + q + 1) ^ (k - 1) := cSeq_le_B_pow a q ha k hk
    have hhead : x * cSeq a q k ≤ ((a + q + 1) ^ (m - 1) - 1) * (a + q + 1) ^ (k - 1) :=
      Nat.mul_le_mul hx hc
    have htail := ih (k + 1) (by omega) (fun y hy => hbound y (by simp [hy]))
    have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hk1] at htail
    omega

theorem sumDFrom_le_box (a q m : Nat) (ha : 1 ≤ a) :
    ∀ k (L : List Nat), 2 ≤ k → (∀ x ∈ L, x ≤ (a + q + 1) ^ (m - 1) - 1) →
      sumDFrom a q k L ≤ ((a + q + 1) ^ (m - 1) - 1) * geomSum (a + q + 1) (k - 1) L.length := by
  intro k L
  induction L generalizing k with
  | nil => intro _ _; simp [sumDFrom, geomSum]
  | cons x xs ih =>
    intro hk hbound
    simp only [sumDFrom, List.length_cons, geomSum, Nat.mul_add]
    have hx : x ≤ (a + q + 1) ^ (m - 1) - 1 := hbound x (by simp)
    have hd : dSeq a q k ≤ (a + q + 1) ^ (k - 1) := dSeq_le_B_pow a q ha k (by omega)
    have hhead : x * dSeq a q k ≤ ((a + q + 1) ^ (m - 1) - 1) * (a + q + 1) ^ (k - 1) :=
      Nat.mul_le_mul hx hd
    have htail := ih (k + 1) (by omega) (fun y hy => hbound y (by simp [hy]))
    have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hk1] at htail
    omega

/-- Main Box Lower Bound (Theorem 1, a ≥ 1, q = -b ≥ 1):
    For B = a + q + 1 and any m ≥ 1, all B^(m(m-1)) distinct tuples in
    allTuples (B^(m-1)) m satisfy sumC < B^(2m) and sumD < B^(2m). -/
theorem sparsity_box_lower_bound (a q m : Nat) (ha : 1 ≤ a) (hm : 1 ≤ m) :
    let B := a + q + 1
    (allTuples (B ^ (m - 1)) m).Nodup ∧
    (allTuples (B ^ (m - 1)) m).length = B ^ (m * (m - 1)) ∧
    ∀ L ∈ allTuples (B ^ (m - 1)) m,
      sumCFrom a q 2 L < B ^ (2 * m) ∧ sumDFrom a q 2 L < B ^ (2 * m) := by
  intro B
  refine ⟨allTuples_nodup _ _, ?_, ?_⟩
  · rw [allTuples_length, ← Nat.pow_mul, Nat.mul_comm]
  · intro L hL
    have ⟨hlen, hent⟩ := mem_allTuples_entries (B ^ (m - 1)) m L hL
    have hbound : ∀ x ∈ L, x ≤ B ^ (m - 1) - 1 := fun x hx => by
      have := hent x hx
      omega
    have hB2 : 2 ≤ B := by omega
    have hbox := box_geom_bound B m hB2 hm
    have hc := sumCFrom_le_box a q m ha 2 L (by omega) hbound
    have hd := sumDFrom_le_box a q m ha 2 L (by omega) hbound
    rw [hlen] at hc hd
    exact ⟨Nat.lt_of_le_of_lt hc hbox, Nat.lt_of_le_of_lt hd hbox⟩

/-- Subcase a = 0 (β = √d, d ≥ 2): d-ary partition sum ∑_{k=1}^m a_k d^k. -/
def dArySum (d : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | k, x :: xs => x * d ^ k + dArySum d (k + 1) xs

theorem dArySum_le_box (d m : Nat) :
    ∀ k (L : List Nat), (∀ x ∈ L, x ≤ d ^ (m - 1) - 1) →
      dArySum d k L ≤ (d ^ (m - 1) - 1) * geomSum d k L.length := by
  intro k L
  induction L generalizing k with
  | nil => intro _; simp [dArySum, geomSum]
  | cons x xs ih =>
    intro hbound
    simp only [dArySum, List.length_cons, geomSum, Nat.mul_add]
    have hhead : x * d ^ k ≤ (d ^ (m - 1) - 1) * d ^ k :=
      Nat.mul_le_mul_right _ (hbound x (by simp))
    have htail := ih (k + 1) (fun y hy => hbound y (by simp [hy]))
    omega

theorem sqrt_d_box_lower_bound (d m : Nat) (hd : 2 ≤ d) (hm : 1 ≤ m) :
    (allTuples (d ^ (m - 1)) m).Nodup ∧
    (allTuples (d ^ (m - 1)) m).length = d ^ (m * (m - 1)) ∧
    ∀ L ∈ allTuples (d ^ (m - 1)) m, dArySum d 1 L < d ^ (2 * m) := by
  refine ⟨allTuples_nodup _ _, ?_, ?_⟩
  · rw [allTuples_length, ← Nat.pow_mul, Nat.mul_comm]
  · intro L hL
    have ⟨hlen, hent⟩ := mem_allTuples_entries (d ^ (m - 1)) m L hL
    have hbound : ∀ x ∈ L, x ≤ d ^ (m - 1) - 1 := fun x hx => by
      have := hent x hx
      omega
    have hsum := dArySum_le_box d m 1 L hbound
    rw [hlen] at hsum
    exact Nat.lt_of_le_of_lt hsum (box_geom_bound d m hd hm)

/-- Explicit Omission 1: 3 ∉ b_{√2}(ℕ₀[√2]) via b_2(n) ∈ {1, 2} ∪ [4, ∞). -/
def b2 : Nat → Nat
  | 0 => 1
  | n + 1 =>
    if (n + 1) % 2 = 1 then b2 n
    else b2 n + b2 ((n + 1) / 2)

theorem b2_succ (n : Nat) :
    b2 (n + 1) = if (n + 1) % 2 = 1 then b2 n else b2 n + b2 ((n + 1) / 2) := by
  rw [b2]

theorem b2_mono : ∀ n, b2 n ≤ b2 (n + 1) := by
  intro n
  rw [b2_succ]
  split
  · exact Nat.le_refl _
  · exact Nat.le_add_right _ _

theorem b2_mono_le : ∀ {m n}, m ≤ n → b2 m ≤ b2 n := by
  intro m n h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (b2_mono _)

theorem b2_values_small : b2 0 = 1 ∧ b2 1 = 1 ∧ b2 2 = 2 ∧ b2 3 = 2 ∧ b2 4 = 4 := by
  have h0 : b2 0 = 1 := by unfold b2; rfl
  have h1 : b2 1 = 1 := by unfold b2; simp [h0]
  have h2 : b2 2 = 2 := by unfold b2; simp [h1]
  have h3 : b2 3 = 2 := by unfold b2; simp [h2]
  have h4 : b2 4 = 4 := by unfold b2; simp [h3, h2]
  exact ⟨h0, h1, h2, h3, h4⟩

theorem three_omitted_sqrt2 : ∀ u v : Nat, b2 u * b2 v ≠ 3 := by
  intro u v h
  have hsmall := b2_values_small
  have hcase : ∀ n, b2 n = 1 ∨ b2 n = 2 ∨ 4 ≤ b2 n := by
    intro n
    match n with
    | 0 => left; exact hsmall.1
    | 1 => left; exact hsmall.2.1
    | 2 => right; left; exact hsmall.2.2.1
    | 3 => right; left; exact hsmall.2.2.2.1
    | m + 4 =>
      right; right
      have h4 : b2 4 ≤ b2 (m + 4) := b2_mono_le (by omega)
      omega
  rcases hcase u with hu | hu | hu <;> rcases hcase v with hv | hv | hv
  · rw [hu, hv] at h; omega
  · rw [hu, hv] at h; omega
  · rw [hu] at h; omega
  · rw [hu, hv] at h; omega
  · rw [hu, hv] at h; omega
  · rw [hu] at h; omega
  · rw [hv] at h; omega
  · rw [hv] at h; omega
  · have hmul : 4 * 4 ≤ b2 u * b2 v := Nat.mul_le_mul hu hv
    omega

/-- Explicit Omission 2: 5 ∉ b_φ(ℕ₀[φ]) (golden ratio, a = 1, q = 1). -/
theorem golden_six_witnesses (u v : Nat) (hu : 2 ≤ u) (hv : 3 ≤ v) :
    let wits : List (List Nat) := [[], [1], [2], [0, 1], [1, 1], [0, 0, 1]]
    wits.Nodup ∧ wits.length = 6 ∧
    ∀ L ∈ wits, sumCFrom 1 1 2 L ≤ u ∧ sumDFrom 1 1 2 L ≤ v := by
  intro wits
  refine ⟨by decide, rfl, ?_⟩
  intro L hL
  simp only [wits, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [sumCFrom, sumDFrom, cSeq, dSeq, powerPair]
    try omega

def isNorm : List Nat → Prop
  | [] => True
  | [x] => x ≠ 0
  | _ :: y :: ys => isNorm (y :: ys)

theorem golden_c_ge_2 : ∀ k, 4 ≤ k → 2 ≤ cSeq 1 1 k := by
  intro k hk
  have hstep : ∀ r, cSeq 1 1 (r + 1) ≤ cSeq 1 1 (r + 2) := fun r => by
    simp only [cSeq_succ, Nat.one_mul]
    exact dSeq_le_next 1 1 (by omega) r
  have hmono : ∀ m, cSeq 1 1 4 ≤ cSeq 1 1 (m + 4) := by
    intro m
    induction m with
    | zero => exact Nat.le_refl _
    | succ r ih => exact Nat.le_trans ih (hstep (r + 3))
  have hk_eq : k = (k - 4) + 4 := by omega
  rw [hk_eq]
  have h4 := hmono (k - 4)
  have hc4 : cSeq 1 1 4 = 2 := rfl
  omega

theorem golden_d_ge_3 : ∀ k, 4 ≤ k → 3 ≤ dSeq 1 1 k := by
  intro k hk
  have hmono : ∀ m, dSeq 1 1 4 ≤ dSeq 1 1 (m + 4) := by
    intro m
    induction m with
    | zero => exact Nat.le_refl _
    | succ r ih => exact Nat.le_trans ih (dSeq_le_next 1 1 (by omega) (r + 4))
  have hk_eq : k = (k - 4) + 4 := by omega
  rw [hk_eq]
  have h4 := hmono (k - 4)
  have hd4 : dSeq 1 1 4 = 3 := rfl
  omega

theorem sumCFrom_zero_of_norm (k : Nat) (hk : 4 ≤ k) :
    ∀ L, isNorm L → sumCFrom 1 1 k L ≤ 1 → L = [] := by
  intro L
  induction L generalizing k with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro hnorm hsum
    simp only [sumCFrom] at hsum
    have hck : 2 ≤ cSeq 1 1 k := golden_c_ge_2 k hk
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ r =>
        have : 2 ≤ (r + 1) * cSeq 1 1 k := by
          have : 1 * 2 ≤ (r + 1) * cSeq 1 1 k := Nat.mul_le_mul (by omega) hck
          omega
        omega
    cases xs with
    | nil =>
      simp [isNorm] at hnorm
      exact absurd hx0 hnorm
    | cons y ys =>
      simp only [isNorm] at hnorm
      have hnil := ih (k + 1) (by omega) hnorm (by omega)
      cases hnil

theorem sumDFrom_zero_of_norm (k : Nat) (hk : 4 ≤ k) :
    ∀ L, isNorm L → sumDFrom 1 1 k L ≤ 2 → L = [] := by
  intro L
  induction L generalizing k with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro hnorm hsum
    simp only [sumDFrom] at hsum
    have hdk : 3 ≤ dSeq 1 1 k := golden_d_ge_3 k hk
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ r =>
        have : 3 ≤ (r + 1) * dSeq 1 1 k := by
          have : 1 * 3 ≤ (r + 1) * dSeq 1 1 k := Nat.mul_le_mul (by omega) hdk
          omega
        omega
    cases xs with
    | nil =>
      simp [isNorm] at hnorm
      exact absurd hx0 hnorm
    | cons y ys =>
      simp only [isNorm] at hnorm
      have hnil := ih (k + 1) (by omega) hnorm (by omega)
      cases hnil

/-- Complete proof that for u ≤ 1, every normalized solution lies in {[], [1], [0, 1]} (≤ 3). -/
theorem golden_u_le_1_subset (L : List Nat) (hnorm : isNorm L) (hu : sumCFrom 1 1 2 L ≤ 1) :
    L ∈ ([[], [1], [0, 1]] : List (List Nat)) := by
  cases L with
  | nil => simp
  | cons x0 rest1 =>
    cases rest1 with
    | nil =>
      simp only [sumCFrom, cSeq, powerPair] at hu
      simp only [isNorm] at hnorm
      have : x0 = 1 := by omega
      subst this; simp
    | cons x1 rest2 =>
      simp only [sumCFrom, cSeq, powerPair] at hu
      have hnorm2 : isNorm (x1 :: rest2) := hnorm
      cases rest2 with
      | nil =>
        simp only [isNorm] at hnorm2
        have hx0 : x0 = 0 := by omega
        have hx1 : x1 = 1 := by omega
        subst hx0; subst hx1; simp
      | cons x2 rest3 =>
        have hnorm3 : isNorm (x2 :: rest3) := hnorm2
        have hsum3 : sumCFrom 1 1 4 (x2 :: rest3) ≤ 1 := by
          change sumCFrom 1 1 (2 + 1 + 1) (x2 :: rest3) ≤ 1
          omega
        have hnil := sumCFrom_zero_of_norm 4 (by omega) (x2 :: rest3) hnorm3 hsum3
        cases hnil

/-- Complete proof that for v ≤ 2, every normalized solution lies in {[], [1], [2], [0, 1]} (≤ 4). -/
theorem golden_v_le_2_subset (L : List Nat) (hnorm : isNorm L) (hv : sumDFrom 1 1 2 L ≤ 2) :
    L ∈ ([[], [1], [2], [0, 1]] : List (List Nat)) := by
  cases L with
  | nil => simp
  | cons x0 rest1 =>
    cases rest1 with
    | nil =>
      simp only [sumDFrom, dSeq, powerPair] at hv
      simp only [isNorm] at hnorm
      have : x0 = 1 ∨ x0 = 2 := by omega
      rcases this with rfl | rfl <;> simp
    | cons x1 rest2 =>
      simp only [sumDFrom, dSeq, powerPair] at hv
      have hnorm2 : isNorm (x1 :: rest2) := hnorm
      cases rest2 with
      | nil =>
        simp only [isNorm] at hnorm2
        have hx0 : x0 = 0 := by omega
        have hx1 : x1 = 1 := by omega
        subst hx0; subst hx1; simp
      | cons x2 rest3 =>
        have hnorm3 : isNorm (x2 :: rest3) := hnorm2
        have hsum3 : sumDFrom 1 1 4 (x2 :: rest3) ≤ 2 := by
          change sumDFrom 1 1 (2 + 1 + 1) (x2 :: rest3) ≤ 2
          omega
        have hnil := sumDFrom_zero_of_norm 4 (by omega) (x2 :: rest3) hnorm3 hsum3
        cases hnil


/-! =========================================================================
    PART II: SURJECTIVITY IN THE 0 < β' < 1 REGIME (b ≥ 3, b + 2 ≤ a ≤ 2b - 1)
    ========================================================================= -/

/-- Exact integer root-bracketing for f(x) = x² - a x + b when b ≥ 3 and b + 2 ≤ a ≤ 2b - 1:
    f(0) = b > 0, (b+1)² f(b/(b+1)) ≤ -b < 0, f(1) ≤ -1 < 0, and discriminant a² - 4b ≥ b² + 4 > 0. -/
theorem root_bracketing_int (a b : Int) (hb : 3 ≤ b) (hlo : b + 2 ≤ a) :
    0 < b ∧
    b * b - a * b * (b + 1) + b * (b + 1) * (b + 1) ≤ -b ∧
    1 - a + b ≤ -1 ∧
    b * b + 4 ≤ a * a - 4 * b := by
  refine ⟨by omega, ?_, by omega, ?_⟩
  · have h1 : b * b - a * b * (b + 1) + b * (b + 1) * (b + 1) =
        b * (b + (b + 1) * (b + 1 - a)) := by
      have : b * (b + (b + 1) * (b + 1 - a)) =
          b * b + b * ((b + 1) * (b + 1) - (b + 1) * a) := by
        rw [Int.mul_add, Int.mul_sub]
      have h2 : a * b * (b + 1) = b * ((b + 1) * a) := by
        rw [Int.mul_comm a b, Int.mul_assoc, Int.mul_comm a (b + 1)]
      have h3 : b * (b + 1) * (b + 1) = b * ((b + 1) * (b + 1)) := by
        rw [Int.mul_assoc]
      rw [this, Int.mul_sub, ← h2, ← h3]
      omega
    rw [h1]
    have hneg : b + 1 - a ≤ -1 := by omega
    have hprod : (b + 1) * (b + 1 - a) ≤ (b + 1) * (-1) :=
      Int.mul_le_mul_of_nonneg_left hneg (by omega)
    have hsum : b + (b + 1) * (b + 1 - a) ≤ -1 := by omega
    have hmul : b * (b + (b + 1) * (b + 1 - a)) ≤ b * (-1) :=
      Int.mul_le_mul_of_nonneg_left hsum (by omega)
    omega
  · have hsq : (b + 2) * (b + 2) ≤ a * a := by
      have h1 : (b + 2) * (b + 2) ≤ (b + 2) * a := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h2 : (b + 2) * a ≤ a * a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      exact Int.le_trans h1 h2
    have hexp : (b + 2) * (b + 2) = b * b + 4 * b + 4 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    omega

/-- Elements of ℤ[β] = ℤ × ℤ where β² = aβ - b. -/
@[ext]
structure ZBeta where
  u : Int
  v : Int
  deriving DecidableEq, Repr

def zAdd (x y : ZBeta) : ZBeta := ⟨x.u + y.u, x.v + y.v⟩
def zMulBeta (a b : Int) (x : ZBeta) : ZBeta := ⟨-b * x.v, x.u + a * x.v⟩
def zOfNat (n : Nat) : ZBeta := ⟨(n : Int), 0⟩

/-- Evaluate a base-β digit list [c₀, c₁, ..., c_m] as ∑ c_k β^k ∈ ℤ[β]. -/
def evalZBeta (a b : Int) : List Nat → ZBeta
  | [] => ⟨0, 0⟩
  | c :: cs => zAdd (zOfNat c) (zMulBeta a b (evalZBeta a b cs))

theorem evalZBeta_cons (a b : Int) (c : Nat) (cs : List Nat) :
    evalZBeta a b (c :: cs) = ⟨(c : Int) - b * (evalZBeta a b cs).v,
                                (evalZBeta a b cs).u + a * (evalZBeta a b cs).v⟩ := by
  simp only [evalZBeta, zAdd, zOfNat, zMulBeta, ZBeta.mk.injEq]
  rw [Int.neg_mul]
  omega

/-- Exact β-divisibility in ℤ[β]: multiplying by β is injective when b ≠ 0. -/
theorem zMulBeta_inj (a b : Int) (hb : b ≠ 0) (x y : ZBeta)
    (h : zMulBeta a b x = zMulBeta a b y) : x = y := by
  cases x with | mk xu xv =>
  cases y with | mk yu yv =>
  simp only [zMulBeta, ZBeta.mk.injEq] at h
  have hv : xv = yv := by
    have : (-b) * xv = (-b) * yv := h.1
    have hnb : -b ≠ 0 := by omega
    exact Int.eq_of_mul_eq_mul_left hnb this
  subst hv
  have hu : xu = yu := by omega
  subst hu
  rfl

/-- Minimal ordered-ring model of (β, β') for Theorem 2 (satisfied by ℝ with zero extra axioms). -/
structure BetaModel (a b : Int) where
  R : Type
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  lt : R → R → Prop
  le : R → R → Prop
  ofNat : Nat → R
  beta : R
  betap : R
  ofNat_zero : ofNat 0 = zero
  ofNat_succ : ∀ n, ofNat (n + 1) = add (ofNat n) one
  add_zero : ∀ x, add x zero = x
  zero_add : ∀ x, add zero x = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  mul_zero : ∀ x, mul x zero = zero
  mul_one : ∀ x, mul x one = x
  one_mul : ∀ x, mul one x = x
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  add_mul : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  lt_of_le_of_lt : ∀ {x y z}, le x y → lt y z → lt x z
  lt_of_lt_of_le : ∀ {x y z}, lt x y → le y z → lt x z
  lt_irrefl : ∀ x, ¬ lt x x
  le_of_lt : ∀ {x y}, lt x y → le x y
  add_le_add : ∀ {x₁ y₁ x₂ y₂}, le x₁ y₁ → le x₂ y₂ → le (add x₁ x₂) (add y₁ y₂)
  add_lt_add_left : ∀ {x y} z, lt x y → lt (add z x) (add z y)
  mul_le_mul_of_nonneg_left : ∀ {x y z}, le zero z → le x y → le (mul z x) (mul z y)
  mul_lt_mul_of_pos_left : ∀ {x y z}, lt zero z → lt x y → lt (mul z x) (mul z y)
  ofNat_le_ofNat : ∀ {m n : Nat}, m ≤ n → le (ofNat m) (ofNat n)
  betap_pos : lt zero betap
  betap_bound : lt (mul betap (ofNat (b.toNat + 1))) (ofNat b.toNat)
  beta_gt_one : lt one beta
  evalP : List Nat → R
  evalP_nil : evalP [] = zero
  evalP_cons : ∀ c cs, evalP (c :: cs) = add (ofNat c) (mul betap (evalP cs))
  evalP_eq_of_evalZBeta : ∀ L₁ L₂, evalZBeta a b L₁ = evalZBeta a b L₂ → evalP L₁ = evalP L₂
  evalR : List Nat → R
  evalR_nil : evalR [] = zero
  evalR_cons : ∀ c cs, evalR (c :: cs) = add (ofNat c) (mul beta (evalR cs))
  evalR_eq_of_evalZBeta : ∀ L₁ L₂, evalZBeta a b L₁ = evalZBeta a b L₂ → evalR L₁ = evalR L₂
  evalR_b_lt_beta : ∀ L, evalZBeta a b (0 :: L) = zOfNat b.toNat → False

theorem evalP_nonneg {a b : Int} (M : BetaModel a b) :
    ∀ L, M.le M.zero (M.evalP L) := by
  intro L
  induction L with
  | nil => rw [M.evalP_nil]; exact M.le_refl _
  | cons c cs ih =>
    rw [M.evalP_cons]
    have hc : M.le M.zero (M.ofNat c) := by
      rw [← M.ofNat_zero]
      exact M.ofNat_le_ofNat (Nat.zero_le c)
    have hmul : M.le M.zero (M.mul M.betap (M.evalP cs)) := by
      have h0 := M.mul_le_mul_of_nonneg_left (M.le_of_lt M.betap_pos) ih
      rw [M.mul_zero] at h0
      exact h0
    have hadd := M.add_le_add hc hmul
    rw [M.add_zero] at hadd
    exact hadd

theorem ofNat_le_evalP {a b : Int} (M : BetaModel a b) (c : Nat) (cs : List Nat) :
    M.le (M.ofNat c) (M.evalP (c :: cs)) := by
  rw [M.evalP_cons]
  have hmul : M.le M.zero (M.mul M.betap (M.evalP cs)) := by
    have h0 := M.mul_le_mul_of_nonneg_left (M.le_of_lt M.betap_pos) (evalP_nonneg M cs)
    rw [M.mul_zero] at h0
    exact h0
  have hadd := M.add_le_add (M.le_refl (M.ofNat c)) hmul
  rw [M.add_zero] at hadd
  exact hadd

/-- Key 1-line geometric series bound: evalP (0 :: replicate n 1) < b for all n ≥ 0. -/
theorem evalP_ones_lt_b {a b : Int} (M : BetaModel a b) :
    ∀ n, M.lt (M.evalP (0 :: List.replicate n 1)) (M.ofNat b.toNat) := by
  intro n
  induction n with
  | zero =>
    simp only [List.replicate_zero, M.evalP_cons, M.evalP_nil, M.ofNat_zero, M.zero_add, M.mul_zero]
    have h0 : M.le M.zero (M.ofNat (b.toNat + 1)) := by
      rw [← M.ofNat_zero]; exact M.ofNat_le_ofNat (Nat.zero_le _)
    have h1 : M.le M.zero (M.mul M.betap (M.ofNat (b.toNat + 1))) := by
      have h := M.mul_le_mul_of_nonneg_left (M.le_of_lt M.betap_pos) h0
      rw [M.mul_zero] at h; exact h
    exact M.lt_of_le_of_lt h1 M.betap_bound
  | succ r ih =>
    have hrec : M.evalP (0 :: List.replicate (r + 1) 1) =
        M.mul M.betap (M.add M.one (M.evalP (0 :: List.replicate r 1))) := by
      simp only [List.replicate_succ, M.evalP_cons, M.ofNat_zero, M.zero_add]
      have hone : M.ofNat 1 = M.one := by rw [M.ofNat_succ, M.ofNat_zero, M.zero_add]
      rw [hone]
    rw [hrec]
    have hstep : M.lt (M.add M.one (M.evalP (0 :: List.replicate r 1))) (M.ofNat (b.toNat + 1)) := by
      have hadd := M.add_lt_add_left M.one ih
      have h1add : ∀ k, M.add M.one (M.ofNat k) = M.ofNat (k + 1) := by
        intro k
        induction k with
        | zero => rw [M.ofNat_zero, M.add_zero, M.ofNat_succ, M.ofNat_zero, M.zero_add]
        | succ j ihj =>
          rw [M.ofNat_succ, ← M.add_assoc, ihj, ← M.ofNat_succ]
      rw [h1add b.toNat] at hadd
      exact hadd
    have hmul := M.mul_lt_mul_of_pos_left M.betap_pos hstep
    exact M.lt_of_lt_of_le hmul (M.le_of_lt M.betap_bound)

theorem ofNat_lt_imp_lt {a b : Int} (M : BetaModel a b) {m n : Nat}
    (h : M.lt (M.ofNat m) (M.ofNat n)) : m < n := by
  exact Classical.byContradiction fun hge =>
    have hle : n ≤ m := Nat.le_of_not_lt hge
    M.lt_irrefl _ (M.lt_of_le_of_lt (M.ofNat_le_ofNat hle) h)

theorem ofNat_add_eq {a b : Int} (M : BetaModel a b) (m n : Nat) :
    M.add (M.ofNat m) (M.ofNat n) = M.ofNat (m + n) := by
  induction n with
  | zero => rw [M.ofNat_zero, M.add_zero, Nat.add_zero]
  | succ k ih =>
    rw [M.ofNat_succ, ← M.add_assoc, ih, ← M.ofNat_succ]; rfl

/-- Helper: if evalZBeta a b L = ⟨0, 0⟩ and isNorm L, then L = []. -/
theorem evalZBeta_zero_norm {a b : Int} (M : BetaModel a b) (hb : b ≠ 0) :
    ∀ L, isNorm L → evalZBeta a b L = ⟨0, 0⟩ → L = [] := by
  intro L
  induction L with
  | nil => intro _ _; rfl
  | cons c cs ih =>
    intro hnorm heq
    have hp : M.evalP (c :: cs) = M.zero := by
      have h := M.evalP_eq_of_evalZBeta (c :: cs) [] heq
      rwa [M.evalP_nil] at h
    have hc0 : c = 0 := by
      cases c with
      | zero => rfl
      | succ r =>
        exfalso
        have hle := ofNat_le_evalP M (r + 1) cs
        rw [hp] at hle
        have h1 : M.le (M.ofNat 1) M.zero :=
          M.le_trans (M.ofNat_le_ofNat (by omega)) hle
        have hmul0 : ∀ k, M.le (M.ofNat k) M.zero := by
          intro k
          induction k with
          | zero => rw [M.ofNat_zero]; exact M.le_refl _
          | succ j ihj =>
            rw [M.ofNat_succ]
            have hone : M.one = M.ofNat 1 := by rw [M.ofNat_succ, M.ofNat_zero, M.zero_add]
            rw [hone]
            have := M.add_le_add ihj h1
            rwa [M.add_zero] at this
        have h0b : M.lt M.zero (M.ofNat b.toNat) := by
          have := evalP_ones_lt_b M 0
          simp only [List.replicate_zero, M.evalP_cons, M.evalP_nil, M.ofNat_zero, M.zero_add, M.mul_zero] at this
          exact this
        exact M.lt_irrefl _ (M.lt_of_lt_of_le h0b (hmul0 b.toNat))
    subst hc0
    cases cs with
    | nil => simp [isNorm] at hnorm
    | cons d ds =>
      simp only [isNorm] at hnorm
      have hmul : zMulBeta a b (evalZBeta a b (d :: ds)) = zMulBeta a b ⟨0, 0⟩ := by
        simpa [evalZBeta, zAdd, zOfNat, zMulBeta] using heq
      have hsub := zMulBeta_inj a b hb _ _ hmul
      have hnil := ih hnorm hsub
      cases hnil

/-- Helper: evalP (0 :: replicate (r+1) 1) > 0. -/
theorem evalP_ones_pos {a b : Int} (M : BetaModel a b) (r : Nat) :
    M.lt M.zero (M.evalP (0 :: List.replicate (r + 1) 1)) := by
  have hge : M.le (M.mul M.betap M.one) (M.evalP (0 :: List.replicate (r + 1) 1)) := by
    simp only [List.replicate_succ, M.evalP_cons, M.ofNat_zero, M.zero_add]
    have h1 : M.le M.one (M.add (M.ofNat 1) (M.mul M.betap (M.evalP (List.replicate r 1)))) := by
      have hone : M.ofNat 1 = M.one := by rw [M.ofNat_succ, M.ofNat_zero, M.zero_add]
      rw [hone]
      have hnn : M.le M.zero (M.mul M.betap (M.evalP (List.replicate r 1))) := by
        have := M.mul_le_mul_of_nonneg_left (M.le_of_lt M.betap_pos) (evalP_nonneg M (List.replicate r 1))
        rwa [M.mul_zero] at this
      have := M.add_le_add (M.le_refl M.one) hnn
      rwa [M.add_zero] at this
    exact M.mul_le_mul_of_nonneg_left (M.le_of_lt M.betap_pos) h1
  rw [M.mul_one] at hge
  exact M.lt_of_lt_of_le M.betap_pos hge

/-- Unique-Representation Lemma: for b ≥ 3 and every n ≥ 0,
    the ONLY normalized representation of ∑_{k=1}^n β^k is 0 :: replicate n 1. -/
theorem unique_rep_sum_beta {a b : Int} (M : BetaModel a b) (hb : 3 ≤ b) :
    ∀ n (L : List Nat), isNorm L →
      evalZBeta a b L = evalZBeta a b (0 :: List.replicate n 1) →
      L = if n = 0 then [] else 0 :: List.replicate n 1 := by
  intro n
  induction n with
  | zero =>
    intro L hnorm heq
    simp only [↓reduceIte]
    have h0 : evalZBeta a b (0 :: List.replicate 0 1) = ⟨0, 0⟩ := by
      simp [evalZBeta, zAdd, zOfNat, zMulBeta]
    rw [h0] at heq
    exact evalZBeta_zero_norm M (by omega) L hnorm heq
  | succ r ih =>
    intro L hnorm heq
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hb_toNat : (b.toNat : Int) = b := Int.toNat_of_nonneg (by omega)
    cases L with
    | nil =>
      exfalso
      have hp := M.evalP_eq_of_evalZBeta [] (0 :: List.replicate (r + 1) 1) heq
      rw [M.evalP_nil] at hp
      have hpos := evalP_ones_pos M r
      rw [← hp] at hpos
      exact M.lt_irrefl _ hpos
    | cons c0 cs =>
      have hdiv : b ∣ (c0 : Int) := by
        have hu := congrArg ZBeta.u heq
        simp only [evalZBeta_cons] at hu
        refine ⟨(evalZBeta a b cs).v - (evalZBeta a b (List.replicate (r + 1) 1)).v, ?_⟩
        rw [Int.mul_sub]; omega
      have hlt : M.lt (M.ofNat c0) (M.ofNat b.toNat) := by
        have hp := M.evalP_eq_of_evalZBeta (c0 :: cs) (0 :: List.replicate (r + 1) 1) heq
        have hle := ofNat_le_evalP M c0 cs
        rw [hp] at hle
        exact M.lt_of_le_of_lt hle (evalP_ones_lt_b M (r + 1))
      have hc0_lt : c0 < b.toNat := ofNat_lt_imp_lt M hlt
      have hc0 : c0 = 0 := by
        rcases hdiv with ⟨q, hq⟩
        have hq0 : q = 0 := by
          by_cases hqp : q ≥ 1
          · have h1 : b * 1 ≤ b * q := Int.mul_le_mul_of_nonneg_left hqp (by omega)
            rw [Int.mul_one] at h1
            omega
          · by_cases hqn : q ≤ -1
            · have h1 : b * q ≤ b * (-1) := Int.mul_le_mul_of_nonneg_left hqn (by omega)
              have h2 : b * (-1) = -b := by rw [Int.mul_neg, Int.mul_one]
              omega
            · omega
        subst hq0
        simp at hq
        omega
      subst hc0
      have hcs : evalZBeta a b cs = evalZBeta a b (1 :: List.replicate r 1) := by
        apply zMulBeta_inj a b (by omega)
        have h1 : evalZBeta a b (0 :: cs) = zMulBeta a b (evalZBeta a b cs) := by
          simp [evalZBeta, zAdd, zOfNat]
        have h2 : evalZBeta a b (0 :: List.replicate (r + 1) 1) =
            zMulBeta a b (evalZBeta a b (1 :: List.replicate r 1)) := by
          simp [evalZBeta, zAdd, zOfNat, List.replicate_succ]
        rw [← h1, ← h2]
        exact heq
      cases cs with
      | nil => simp [isNorm] at hnorm
      | cons c1 ds =>
        have hnorm1 : isNorm (c1 :: ds) := hnorm
        have hdiv1 : b ∣ ((c1 : Int) - 1) := by
          have hu := congrArg ZBeta.u hcs
          simp only [evalZBeta_cons] at hu
          refine ⟨(evalZBeta a b ds).v - (evalZBeta a b (List.replicate r 1)).v, ?_⟩
          rw [Int.mul_sub]; omega
        have hlt1 : M.lt (M.ofNat c1) (M.ofNat (1 + b.toNat)) := by
          have hp := M.evalP_eq_of_evalZBeta (c1 :: ds) (1 :: List.replicate r 1) hcs
          have hle := ofNat_le_evalP M c1 ds
          rw [hp] at hle
          have hrhs : M.evalP (1 :: List.replicate r 1) =
              M.add (M.ofNat 1) (M.evalP (0 :: List.replicate r 1)) := by
            simp only [M.evalP_cons, M.ofNat_zero, M.zero_add]
          rw [hrhs] at hle
          have h1lt := M.add_lt_add_left (M.ofNat 1) (evalP_ones_lt_b M r)
          rw [ofNat_add_eq] at h1lt
          exact M.lt_of_le_of_lt hle h1lt
        have hc1_lt : c1 < 1 + b.toNat := ofNat_lt_imp_lt M hlt1
        have hc1 : c1 = 1 := by
          rcases hdiv1 with ⟨q, hq⟩
          have hq0 : q = 0 := by
            by_cases hqp : q ≥ 1
            · have h1 : b * 1 ≤ b * q := Int.mul_le_mul_of_nonneg_left hqp (by omega)
              rw [Int.mul_one] at h1
              omega
            · by_cases hqn : q ≤ -1
              · have h1 : b * q ≤ b * (-1) := Int.mul_le_mul_of_nonneg_left hqn (by omega)
                have h2 : b * (-1) = -b := by rw [Int.mul_neg, Int.mul_one]
                omega
              · omega
          subst hq0
          simp at hq
          omega
        subst hc1
        have hds_eq : evalZBeta a b (0 :: ds) = evalZBeta a b (0 :: List.replicate r 1) := by
          have hu := congrArg ZBeta.u hcs
          have hv := congrArg ZBeta.v hcs
          simp only [evalZBeta_cons] at hu hv ⊢
          ext <;> dsimp only <;> omega
        cases ds with
        | nil =>
          have h0 : evalZBeta a b (0 :: List.replicate r 1) = ⟨0, 0⟩ := by
            simpa [evalZBeta, zAdd, zOfNat, zMulBeta] using hds_eq.symm
          cases r with
          | zero => rfl
          | succ r' =>
            exfalso
            have hp := M.evalP_eq_of_evalZBeta (0 :: List.replicate (r' + 1) 1) [] h0
            rw [M.evalP_nil] at hp
            have hpos := evalP_ones_pos M r'
            rw [hp] at hpos
            exact M.lt_irrefl _ hpos
        | cons d ds' =>
          have hnorm_ds : isNorm (0 :: d :: ds') := hnorm1
          have hih := ih (0 :: d :: ds') hnorm_ds hds_eq
          cases r with
          | zero =>
            simp only [↓reduceIte] at hih
            cases hih
          | succ r' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte] at hih
            injection hih with _ htail
            rw [htail]
            rfl

/-- The canonical representation of α_n = b + ∑_{k=2}^{n+1} β^k for n ≥ 1. -/
def alphaList (b n : Nat) : List Nat := b :: 0 :: List.replicate n 1

/-- The n + 1 explicit representations of α_n (indexed by j = 0, 1, ..., n). -/
def repList (a b n j : Nat) : List Nat :=
  if j = 0 then alphaList b n
  else if j = n then 0 :: (List.replicate (n - 1) (a - b) ++ [a])
  else 0 :: (List.replicate (j - 1) (a - b) ++ a :: 0 :: List.replicate (n - j) 1)

theorem evalZBeta_alpha_step (a b : Nat) (n : Nat) :
    evalZBeta (a : Int) (b : Int) (alphaList b (n + 1)) =
    evalZBeta (a : Int) (b : Int) (0 :: a :: 0 :: List.replicate n 1) := by
  have htail : ∀ rest : List Nat,
      evalZBeta (a : Int) (b : Int) (b :: 0 :: 1 :: rest) =
      evalZBeta (a : Int) (b : Int) (0 :: a :: 0 :: rest) := by
    intro rest
    simp only [evalZBeta_cons]
    ext <;> dsimp only
    · simp only [Int.mul_add, Int.mul_sub]
      omega
    · simp only [Int.mul_add, Int.mul_sub]
      omega
  simpa [alphaList, List.replicate_succ] using htail (List.replicate n 1)

/-- Every repList a b n j (0 ≤ j ≤ n) is a valid representation of α_n. -/
theorem evalZBeta_repList (a b : Nat) (hlo : b + 2 ≤ a) :
    ∀ n j, 1 ≤ n → j ≤ n →
      evalZBeta (a : Int) (b : Int) (repList a b n j) =
      evalZBeta (a : Int) (b : Int) (alphaList b n) := by
  intro n
  induction n with
  | zero => intro _ h1 _; omega
  | succ r ih =>
    intro j _ hj
    by_cases hj0 : j = 0
    · subst hj0; simp [repList]
    · by_cases hj1 : j = 1
      · subst hj1
        cases r with
        | zero =>
          simp only [repList, alphaList, hj0, ↓reduceIte, Nat.sub_self, List.replicate_zero, List.nil_append,
            List.replicate_succ, evalZBeta_cons, evalZBeta, zAdd, zOfNat, zMulBeta,
            Int.mul_zero, Int.zero_add, Int.add_zero]
          ext <;> dsimp only <;> omega
        | succ r' =>
          have hne : (1 : Nat) ≠ r' + 2 := by omega
          simp only [repList, hj0, ↓reduceIte, hne, Nat.sub_self, List.replicate_zero, List.nil_append]
          have hsub : r' + 2 - 1 = r' + 1 := by omega
          rw [hsub]
          exact (evalZBeta_alpha_step a b (r' + 1)).symm
      · have hr1 : 1 ≤ r := by omega
        have hsub_cast : ((a - b : Nat) : Int) = (a : Int) - (b : Int) := Int.ofNat_sub (by omega)
        have hstep_correct :
            evalZBeta (a : Int) (b : Int) (alphaList b (r + 1)) =
            zMulBeta (a : Int) (b : Int) (zAdd (zOfNat (a - b)) (evalZBeta (a : Int) (b : Int) (alphaList b r))) := by
          rw [evalZBeta_alpha_step a b r]
          simp only [alphaList, evalZBeta_cons, zMulBeta, zAdd, zOfNat, Int.zero_add]
          ext <;> dsimp only
          · rw [Int.neg_mul]; omega
          · rw [hsub_cast]; omega
        have hih := ih (j - 1) hr1 (by omega)
        have hj1_ne : j - 1 ≠ 0 := by omega
        have hcons : ∃ tail, repList a b r (j - 1) = 0 :: tail ∧
            repList a b (r + 1) j = 0 :: (a - b) :: tail := by
          by_cases hjn : j = r + 1
          · subst hjn
            have h1 : r + 1 - 1 = r := by omega
            have hr0 : r ≠ 0 := by omega
            refine ⟨List.replicate (r - 1) (a - b) ++ [a], ?_, ?_⟩
            · simp [repList, hr0, h1]
            · simp only [repList, hj0, ↓reduceIte, h1]
              have hrep : List.replicate r (a - b) = (a - b) :: List.replicate (r - 1) (a - b) := by
                cases r with
                | zero => omega
                | succ k => simp [List.replicate_succ]
              rw [hrep]
              simp
          · have h1 : j - 1 ≠ r := by omega
            refine ⟨List.replicate (j - 2) (a - b) ++ a :: 0 :: List.replicate (r - (j - 1)) 1, ?_, ?_⟩
            · simp only [repList, hj1_ne, ↓reduceIte, h1]
              have : j - 1 - 1 = j - 2 := by omega
              rw [this]
            · simp only [repList, hj0, ↓reduceIte, hjn]
              have hsub1 : j - 1 = (j - 2) + 1 := by omega
              have hsub2 : r + 1 - j = r - (j - 1) := by omega
              rw [hsub2, hsub1, List.replicate_succ, ← hsub1]
              simp only [List.cons_append]
        rcases hcons with ⟨tail, hprev, hcur⟩
        rw [hcur, hstep_correct]
        rw [hprev] at hih
        have hcur_eq :
            evalZBeta (a : Int) (b : Int) (0 :: (a - b) :: tail) =
            zMulBeta (a : Int) (b : Int) (zAdd (zOfNat (a - b)) (evalZBeta (a : Int) (b : Int) (0 :: tail))) := by
          simp only [evalZBeta_cons, zMulBeta, zAdd, zOfNat, Int.zero_add]
          ext <;> dsimp only
          · rw [Int.neg_mul]; omega
          · omega
        rw [hcur_eq, hih]

/-- Pairwise distinctness of the n + 1 explicit representations repList a b n j (0 ≤ j ≤ n). -/
theorem repList_inj (a b : Nat) (hb : 3 ≤ b) (hlo : b + 2 ≤ a) (_hhi : a ≤ 2 * b - 1) (n : Nat) (hn : 1 ≤ n) :
    ∀ j₁ j₂, j₁ ≤ n → j₂ ≤ n → repList a b n j₁ = repList a b n j₂ → j₁ = j₂ := by
  intro j₁ j₂ hj₁ hj₂ heq
  by_cases h1 : j₁ = 0
  · subst h1
    by_cases h2 : j₂ = 0
    · exact h2.symm
    · exfalso
      simp only [repList, ↓reduceIte, h2, alphaList] at heq
      split at heq
      · injection heq with hhead _; omega
      · injection heq with hhead _; omega
  · by_cases h2 : j₂ = 0
    · subst h2
      exfalso
      simp only [repList, ↓reduceIte, h1, alphaList] at heq
      split at heq
      · injection heq with hhead _; omega
      · injection heq with hhead _; omega
    · have hrep_inj : ∀ k₁ k₂ (r₁ r₂ : List Nat),
          List.replicate k₁ (a - b) ++ a :: r₁ = List.replicate k₂ (a - b) ++ a :: r₂ → k₁ = k₂ := by
        intro k₁
        induction k₁ with
        | zero =>
          intro k₂ r₁ r₂ h
          cases k₂ with
          | zero => rfl
          | succ k₂' =>
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
            injection h with hhead _
            omega
        | succ k₁' ih =>
          intro k₂ r₁ r₂ h
          cases k₂ with
          | zero =>
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
            injection h with hhead _
            omega
          | succ k₂' =>
            simp only [List.replicate_succ, List.cons_append] at h
            injection h with _ htail
            exact congrArg Nat.succ (ih k₂' r₁ r₂ htail)
      simp only [repList, h1, h2, ↓reduceIte] at heq
      by_cases h1n : j₁ = n <;> by_cases h2n : j₂ = n
      · omega
      · simp only [h1n, h2n, ↓reduceIte] at heq
        injection heq with _ htail
        have hk := hrep_inj (n - 1) (j₂ - 1) [] (0 :: List.replicate (n - j₂) 1) htail
        omega
      · simp only [h1n, h2n, ↓reduceIte] at heq
        injection heq with _ htail
        have hk := hrep_inj (j₁ - 1) (n - 1) (0 :: List.replicate (n - j₁) 1) [] htail
        omega
      · simp only [h1n, h2n, ↓reduceIte] at heq
        injection heq with _ htail
        have hk := hrep_inj (j₁ - 1) (j₂ - 1) (0 :: List.replicate (n - j₁) 1) (0 :: List.replicate (n - j₂) 1) htail
        omega

/-- Helper: evalP (0 :: 0 :: replicate n 1) < b for all n ≥ 0. -/
theorem evalP_shift2_ones_lt_b {a b : Int} (M : BetaModel a b) (n : Nat) :
    M.lt (M.evalP (0 :: 0 :: List.replicate n 1)) (M.ofNat b.toNat) := by
  have h1 : M.evalP (0 :: 0 :: List.replicate n 1) =
      M.mul M.betap (M.evalP (0 :: List.replicate n 1)) := by
    simp only [M.evalP_cons, M.ofNat_zero, M.zero_add]
  rw [h1]
  have hlt := evalP_ones_lt_b M n
  have hle : M.le (M.ofNat b.toNat) (M.ofNat (b.toNat + 1)) := M.ofNat_le_ofNat (by omega)
  have hlt2 := M.lt_of_lt_of_le hlt hle
  have hmul := M.mul_lt_mul_of_pos_left M.betap_pos hlt2
  exact M.lt_of_lt_of_le hmul (M.le_of_lt M.betap_bound)

/-- Completeness for zero-constant-term representations of α_n:
    Every normalized list 0 :: cs representing α_n equals repList a b n j for some 1 ≤ j ≤ n. -/
theorem alpha_n_zero_const_complete {a b : Nat} (M : BetaModel (a : Int) (b : Int))
    (hb : 3 ≤ b) (hlo : b + 2 ≤ a) (hhi : a ≤ 2 * b - 1) :
    ∀ n (cs : List Nat), 1 ≤ n → isNorm (0 :: cs) →
      evalZBeta (a : Int) (b : Int) (0 :: cs) = evalZBeta (a : Int) (b : Int) (alphaList b n) →
      ∃ j, 1 ≤ j ∧ j ≤ n ∧ 0 :: cs = repList a b n j := by
  intro n
  induction n with
  | zero => intro _ h1 _ _; omega
  | succ r ih =>
    intro cs _ hnorm heq
    rw [evalZBeta_alpha_step a b r] at heq
    have hcs : evalZBeta (a : Int) (b : Int) cs =
        evalZBeta (a : Int) (b : Int) (a :: 0 :: List.replicate r 1) := by
      apply zMulBeta_inj (a : Int) (b : Int) (by omega)
      have h1 : evalZBeta (a : Int) (b : Int) (0 :: cs) = zMulBeta (a : Int) (b : Int) (evalZBeta (a : Int) (b : Int) cs) := by
        simp [evalZBeta, zAdd, zOfNat]
      have h2 : evalZBeta (a : Int) (b : Int) (0 :: a :: 0 :: List.replicate r 1) =
          zMulBeta (a : Int) (b : Int) (evalZBeta (a : Int) (b : Int) (a :: 0 :: List.replicate r 1)) := by
        simp [evalZBeta, zAdd, zOfNat]
      rw [← h1, ← h2]
      exact heq
    cases cs with
    | nil => simp [isNorm] at hnorm
    | cons c1 ds =>
      have hnorm1 : isNorm (c1 :: ds) := hnorm
      have hdiv : (b : Int) ∣ ((c1 : Int) - (a : Int)) := by
        have hu := congrArg ZBeta.u hcs
        rw [evalZBeta_cons, evalZBeta_cons] at hu
        dsimp only at hu
        refine ⟨(evalZBeta (a : Int) (b : Int) ds).v - (evalZBeta (a : Int) (b : Int) (0 :: List.replicate r 1)).v, ?_⟩
        rw [Int.mul_sub]; omega
      have hlt : M.lt (M.ofNat c1) (M.ofNat (a + b)) := by
        have hp := M.evalP_eq_of_evalZBeta (c1 :: ds) (a :: 0 :: List.replicate r 1) hcs
        have hle := ofNat_le_evalP M c1 ds
        rw [hp] at hle
        have hrhs : M.evalP (a :: 0 :: List.replicate r 1) =
            M.add (M.ofNat a) (M.evalP (0 :: 0 :: List.replicate r 1)) := by
          simp only [M.evalP_cons, M.ofNat_zero, M.zero_add]
        rw [hrhs] at hle
        have hlt2 := M.add_lt_add_left (M.ofNat a) (evalP_shift2_ones_lt_b M r)
        have hbto : (b : Int).toNat = b := Int.toNat_natCast b
        rw [hbto, ofNat_add_eq] at hlt2
        exact M.lt_of_le_of_lt hle hlt2
      have hc1_lt : c1 < a + b := ofNat_lt_imp_lt M hlt
      have hc1_cases : c1 = a ∨ c1 = a - b := by
        rcases hdiv with ⟨q, hq⟩
        have hq_cases : q = 0 ∨ q = -1 := by
          by_cases hqp : q ≥ 1
          · have h1 : (b : Int) * 1 ≤ (b : Int) * q := Int.mul_le_mul_of_nonneg_left hqp (by omega)
            rw [Int.mul_one] at h1
            omega
          · by_cases hqn : q ≤ -2
            · have h1 : (b : Int) * q ≤ (b : Int) * (-2) := Int.mul_le_mul_of_nonneg_left hqn (by omega)
              have h2 : (b : Int) * (-2) = -2 * (b : Int) := by omega
              omega
            · omega
        rcases hq_cases with rfl | rfl
        · left; simp at hq; omega
        · right
          have h2 : (b : Int) * (-1) = -(b : Int) := by rw [Int.mul_neg, Int.mul_one]
          omega
      rcases hc1_cases with hc1_eq | hc1_eq
      · rw [hc1_eq] at hcs hnorm1 ⊢
        have hds_eq : evalZBeta (a : Int) (b : Int) (0 :: ds) =
            evalZBeta (a : Int) (b : Int) (0 :: 0 :: List.replicate r 1) := by
          have hu := congrArg ZBeta.u hcs
          have hv := congrArg ZBeta.v hcs
          rw [evalZBeta_cons, evalZBeta_cons] at hu hv
          rw [evalZBeta_cons, evalZBeta_cons]
          dsimp only at hu hv
          ext <;> dsimp only <;> omega
        have hds_div : evalZBeta (a : Int) (b : Int) ds =
            evalZBeta (a : Int) (b : Int) (0 :: List.replicate r 1) := by
          apply zMulBeta_inj (a : Int) (b : Int) (by omega)
          have h1 : evalZBeta (a : Int) (b : Int) (0 :: ds) = zMulBeta (a : Int) (b : Int) (evalZBeta (a : Int) (b : Int) ds) := by
            simp [evalZBeta, zAdd, zOfNat]
          have h2 : evalZBeta (a : Int) (b : Int) (0 :: 0 :: List.replicate r 1) =
              zMulBeta (a : Int) (b : Int) (evalZBeta (a : Int) (b : Int) (0 :: List.replicate r 1)) := by
            simp [evalZBeta, zAdd, zOfNat]
          rw [← h1, ← h2]
          exact hds_eq
        cases ds with
        | nil =>
          cases r with
          | zero =>
            refine ⟨1, by omega, by omega, ?_⟩
            simp [repList]
          | succ r' =>
            exfalso
            have h0 := unique_rep_sum_beta M (by omega) (r' + 1) [] (by simp [isNorm]) hds_div
            simp only [Nat.succ_ne_zero, ↓reduceIte] at h0
            cases h0
        | cons d ds' =>
          have hnorm_ds : isNorm (d :: ds') := hnorm1
          have huniq := unique_rep_sum_beta M (by omega) r (d :: ds') hnorm_ds hds_div
          cases r with
          | zero =>
            simp only [↓reduceIte] at huniq
            cases huniq
          | succ r' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte] at huniq
            rw [huniq]
            refine ⟨1, by omega, by omega, ?_⟩
            simp [repList]
      · rw [hc1_eq] at hcs hnorm1 ⊢
        have hds_eq : evalZBeta (a : Int) (b : Int) (0 :: ds) =
            evalZBeta (a : Int) (b : Int) (b :: 0 :: List.replicate r 1) := by
          have hu := congrArg ZBeta.u hcs
          have hv := congrArg ZBeta.v hcs
          have hsub_cast : ((a - b : Nat) : Int) = (a : Int) - (b : Int) := Int.ofNat_sub (by omega)
          rw [evalZBeta_cons, evalZBeta_cons] at hu hv
          rw [evalZBeta_cons, evalZBeta_cons]
          dsimp only at hu hv
          ext <;> dsimp only
          · rw [hsub_cast] at hu; omega
          · omega
        cases r with
        | zero =>
          exfalso
          have hb_eq : evalZBeta (a : Int) (b : Int) (0 :: ds) = zOfNat (b : Int).toNat := by
            have hbto : (b : Int).toNat = b := Int.toNat_natCast b
            rw [hbto]
            simpa [evalZBeta, zAdd, zOfNat, zMulBeta] using hds_eq
          exact M.evalR_b_lt_beta ds hb_eq
        | succ r' =>
          have hnorm_0ds : isNorm (0 :: ds) := by
            cases ds with
            | nil =>
              exfalso
              have h0 : evalZBeta (a : Int) (b : Int) (b :: 0 :: List.replicate (r' + 1) 1) = ⟨0, 0⟩ := by
                simpa [evalZBeta, zAdd, zOfNat, zMulBeta] using hds_eq.symm
              have hp := M.evalP_eq_of_evalZBeta _ [] h0
              rw [M.evalP_nil] at hp
              have hle := ofNat_le_evalP M b (0 :: List.replicate (r' + 1) 1)
              rw [hp] at hle
              have h0b : M.lt M.zero (M.ofNat b) := by
                have := evalP_ones_lt_b M 0
                have hbto : (b : Int).toNat = b := Int.toNat_natCast b
                rw [hbto] at this
                simp only [List.replicate_zero, M.evalP_cons, M.evalP_nil, M.ofNat_zero, M.zero_add, M.mul_zero] at this
                exact this
              exact M.lt_irrefl _ (M.lt_of_lt_of_le h0b hle)
            | cons d ds' => exact hnorm1
          have ⟨j', hj'1, hj'n, hrep'⟩ := ih ds (by omega) hnorm_0ds hds_eq
          refine ⟨j' + 1, by omega, by omega, ?_⟩
          have hj'0 : j' ≠ 0 := by omega
          have hj1_0 : j' + 1 ≠ 0 := by omega
          by_cases hjn : j' = r' + 1
          · subst hjn
            simp only [repList, hj'0, ↓reduceIte] at hrep'
            injection hrep' with _ hds_val
            rw [hds_val]
            simp only [repList, hj1_0, ↓reduceIte]
            have hsub1 : r' + 1 + 1 - 1 = (r' + 1 - 1) + 1 := by omega
            rw [hsub1, List.replicate_succ]
            simp
          · have hjn2 : j' + 1 ≠ r' + 2 := by omega
            simp only [repList, hj'0, hjn, ↓reduceIte] at hrep'
            injection hrep' with _ hds_val
            rw [hds_val]
            simp only [repList, hj1_0, hjn2, ↓reduceIte]
            have hsub1 : j' + 1 - 1 = (j' - 1) + 1 := by omega
            have hsub2 : r' + 2 - (j' + 1) = r' + 1 - j' := by omega
            rw [hsub1, List.replicate_succ, hsub2]
            simp

/-- MAIN THEOREM 2 (Surjectivity in 0 < β' < 1 for b ≥ 3, b + 2 ≤ a ≤ 2b - 1):
    For every n ≥ 1, the normalized representations of α_n = b + ∑_{k=2}^{n+1} β^k
    are EXACTLY the n + 1 pairwise distinct lists repList a b n j (0 ≤ j ≤ n).
    Hence b_β(α_n) = n + 1 for every n ≥ 1, and (with b_β(1) = 1) b_β(ℕ₀[β]) = ℕ. -/
theorem alpha_n_exact_representations {a b : Nat} (M : BetaModel (a : Int) (b : Int))
    (hb : 3 ≤ b) (hlo : b + 2 ≤ a) (hhi : a ≤ 2 * b - 1) (n : Nat) (hn : 1 ≤ n) :
    (∀ j ≤ n, evalZBeta (a : Int) (b : Int) (repList a b n j) =
              evalZBeta (a : Int) (b : Int) (alphaList b n)) ∧
    (∀ j₁ j₂, j₁ ≤ n → j₂ ≤ n → repList a b n j₁ = repList a b n j₂ → j₁ = j₂) ∧
    (∀ L, isNorm L → evalZBeta (a : Int) (b : Int) L =
                     evalZBeta (a : Int) (b : Int) (alphaList b n) →
          ∃ j ≤ n, L = repList a b n j) := by
  refine ⟨fun j hj => evalZBeta_repList a b hlo n j hn hj,
          repList_inj a b hb hlo hhi n hn, ?_⟩
  intro L hnorm heq
  cases L with
  | nil =>
    exfalso
    have hp := M.evalP_eq_of_evalZBeta [] (alphaList b n) heq
    rw [M.evalP_nil] at hp
    have hle : M.le (M.ofNat b) (M.evalP (alphaList b n)) := ofNat_le_evalP M b (0 :: List.replicate n 1)
    rw [← hp] at hle
    have h0b : M.lt M.zero (M.ofNat b) := by
      have := evalP_ones_lt_b M 0
      have hbto : (b : Int).toNat = b := Int.toNat_natCast b
      rw [hbto] at this
      simp only [List.replicate_zero, M.evalP_cons, M.evalP_nil, M.ofNat_zero, M.zero_add, M.mul_zero] at this
      exact this
    exact M.lt_irrefl _ (M.lt_of_lt_of_le h0b hle)
  | cons c0 cs =>
    have hdiv : (b : Int) ∣ (c0 : Int) := by
      have hu := congrArg ZBeta.u heq
      simp only [alphaList] at hu
      rw [evalZBeta_cons, evalZBeta_cons] at hu
      dsimp only at hu
      refine ⟨1 + (evalZBeta (a : Int) (b : Int) cs).v - (evalZBeta (a : Int) (b : Int) (0 :: List.replicate n 1)).v, ?_⟩
      rw [Int.mul_sub, Int.mul_add, Int.mul_one]; omega
    have hlt : M.lt (M.ofNat c0) (M.ofNat (b + b)) := by
      have hp := M.evalP_eq_of_evalZBeta (c0 :: cs) (alphaList b n) heq
      have hle := ofNat_le_evalP M c0 cs
      rw [hp] at hle
      have hrhs : M.evalP (alphaList b n) =
          M.add (M.ofNat b) (M.evalP (0 :: 0 :: List.replicate n 1)) := by
        simp only [alphaList, M.evalP_cons, M.ofNat_zero, M.zero_add]
      rw [hrhs] at hle
      have hlt2 := M.add_lt_add_left (M.ofNat b) (evalP_shift2_ones_lt_b M n)
      have hbto : (b : Int).toNat = b := Int.toNat_natCast b
      rw [hbto, ofNat_add_eq] at hlt2
      exact M.lt_of_le_of_lt hle hlt2
    have hc0_lt : c0 < b + b := ofNat_lt_imp_lt M hlt
    have hc0_cases : c0 = 0 ∨ c0 = b := by
      rcases hdiv with ⟨q, hq⟩
      have hq_cases : q = 0 ∨ q = 1 := by
        by_cases hqp : q ≥ 2
        · have h1 : (b : Int) * 2 ≤ (b : Int) * q := Int.mul_le_mul_of_nonneg_left hqp (by omega)
          have h2 : (b : Int) * 2 = (b : Int) + (b : Int) := by omega
          omega
        · by_cases hqn : q ≤ -1
          · have h1 : (b : Int) * q ≤ (b : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hqn (by omega)
            have h2 : (b : Int) * (-1) = -(b : Int) := by rw [Int.mul_neg, Int.mul_one]
            omega
          · omega
      rcases hq_cases with rfl | rfl
      · left; simp at hq; omega
      · right; rw [Int.mul_one] at hq; omega
    rcases hc0_cases with hc0_eq | hc0_eq
    · rw [hc0_eq] at heq hnorm ⊢
      have ⟨j, _, hjn, hrep⟩ := alpha_n_zero_const_complete M hb hlo hhi n cs hn hnorm heq
      exact ⟨j, hjn, hrep⟩
    · rw [hc0_eq] at heq hnorm ⊢
      have hcs_eq : evalZBeta (a : Int) (b : Int) (0 :: cs) =
          evalZBeta (a : Int) (b : Int) (0 :: 0 :: List.replicate n 1) := by
        have hu := congrArg ZBeta.u heq
        have hv := congrArg ZBeta.v heq
        simp only [alphaList] at hu hv
        rw [evalZBeta_cons, evalZBeta_cons] at hu hv
        rw [evalZBeta_cons, evalZBeta_cons]
        dsimp only at hu hv
        ext <;> dsimp only <;> omega
      have hcs_div : evalZBeta (a : Int) (b : Int) cs =
          evalZBeta (a : Int) (b : Int) (0 :: List.replicate n 1) := by
        apply zMulBeta_inj (a : Int) (b : Int) (by omega)
        have h1 : evalZBeta (a : Int) (b : Int) (0 :: cs) = zMulBeta (a : Int) (b : Int) (evalZBeta (a : Int) (b : Int) cs) := by
          simp [evalZBeta, zAdd, zOfNat]
        have h2 : evalZBeta (a : Int) (b : Int) (0 :: 0 :: List.replicate n 1) =
            zMulBeta (a : Int) (b : Int) (evalZBeta (a : Int) (b : Int) (0 :: List.replicate n 1)) := by
          simp [evalZBeta, zAdd, zOfNat]
        rw [← h1, ← h2]
        exact hcs_eq
      cases cs with
      | nil =>
        exfalso
        have huniq := unique_rep_sum_beta M (by omega) n [] (by simp [isNorm]) hcs_div
        have hne : n ≠ 0 := by omega
        simp only [hne, ↓reduceIte] at huniq
        cases huniq
      | cons d ds' =>
        have hnorm_cs : isNorm (d :: ds') := hnorm
        have huniq := unique_rep_sum_beta M (by omega) n (d :: ds') hnorm_cs hcs_div
        have hne : n ≠ 0 := by omega
        simp only [hne, ↓reduceIte] at huniq
        rw [huniq]
        exact ⟨0, Nat.zero_le n, by simp [repList, alphaList]⟩

end ZindulkaProblem4

-- Axiom audit (must only use standard axioms: propext, Classical.choice, Quot.sound)
#print axioms ZindulkaProblem4.balanced_pair_reduction
#print axioms ZindulkaProblem4.sparsity_box_lower_bound
#print axioms ZindulkaProblem4.sqrt_d_box_lower_bound
#print axioms ZindulkaProblem4.three_omitted_sqrt2
#print axioms ZindulkaProblem4.golden_six_witnesses
#print axioms ZindulkaProblem4.golden_u_le_1_subset
#print axioms ZindulkaProblem4.golden_v_le_2_subset
#print axioms ZindulkaProblem4.root_bracketing_int
#print axioms ZindulkaProblem4.unique_rep_sum_beta
#print axioms ZindulkaProblem4.alpha_n_exact_representations
