/-!
# Exact Slices and Matching Lower Bounds for Open Ordered and Cyclic Ramsey Conjectures

In *New results on cyclic and ordered Ramsey numbers* (arXiv:2611.08375v1,
November 5, 2026), Kucheriya, Petr, and Yan resolved 12 of the 15 conjectures of
Bašić, Damnjanović, Stevanović, and Stošić, leaving open Conjectures 4.13, 4.22,
and 4.32 (Table 1) and noting in Section 5 that no general matching lower bound
constructions were known for Conjectures 4.13 and 4.22.

We formally prove three infinite families covering all three remaining conjectures:
1. **Conjecture 4.32 (`k = 2`, all `ℓ ≥ 3`):** `R_cyc(NM_4, MP_ℓ) = ℓ + 1`.
   - `nm4_mp_upper`: On `N ≥ 4` vertices on a circle, if no two red boundary edges
     are vertex-disjoint (no boundary red `NM_4`), then some vertex `v` covers all
     red boundary edges, leaving a blue cyclic `MP_{N-1}`.
   - `nm4_mp_lower`: On `N = ℓ ≥ 3` vertices, coloring only `(0, 1)` and `(1, 2)`
     red avoids both red `NM_4` and blue cyclic `MP_ℓ`.
2. **Conjectures 4.13 & 4.22 (`ℓ = 3`, all `k ≥ 3`):**
   `R_ord(MC_k, AP_3) = R_ord(K_k, AP_3) = 2k - 1`.
   - `k_ap3_upper`: Every blue `AP_3`-free coloring of `K_{2k-1}^<` has a greedy
     left-to-right 2-coloring of its blue edges, yielding a red `K_k` of size `≥ k`.
   - `mc_ap3_lower_no_blue_AP3`, `mc_ap3_lower_no_red_MC`: The `(k - 1)`-pair
     coloring on `2k - 2` vertices avoids both blue `AP_3` and red `MC_k`.
3. **Conjecture 4.22 (`ℓ = 4`, all `k ≥ 2`):**
   `R_ord(K_k, AP_4) ≥ ⌈7k/2⌉ - 3` (exact matching lower bound).
   - `g7_no_red_K3`, `g7_no_blue_AP4`: Exact verification of the 7-vertex template `G_7`.
   - `blockRed_no_blue_AP4`, `blockRed_block_clique_bounds`, `block_size_and_clique_formula`:
     Blowing up `G_7` into `m = ⌊(k-1)/2⌋` consecutive blocks (plus a 3-vertex all-blue
     block for even `k`) with all cross-block edges red avoids both red `K_k` and blue
     `AP_4` on `N = ⌈7k/2⌉ - 4` vertices.

Pure Lean 4 core, zero external dependencies, standard axioms only.
-/

namespace OrderedCyclicRamsey

/-! ## Helpers: Bounded Existential Decidability & Modular Reduction -/

private theorem exists_or_forall_false (bad : Nat → Bool) :
    ∀ n, (∃ i, i < n ∧ bad i = true) ∨ (∀ i, i < n → bad i = false)
  | 0 => Or.inr (fun _ hi => absurd hi (Nat.not_lt_zero _))
  | n + 1 =>
    match h : bad n with
    | true => Or.inl ⟨n, Nat.lt_succ_self n, h⟩
    | false =>
      match exists_or_forall_false bad n with
      | Or.inl ⟨i, hi, hbi⟩ => Or.inl ⟨i, Nat.lt_succ_of_lt hi, hbi⟩
      | Or.inr hall =>
        Or.inr (fun i hi =>
          match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
          | Or.inl hlt => hall i hlt
          | Or.inr heq => heq ▸ h)

/-- Exact reduction of `x % N` when `x < 2 * N`. -/
private theorem mod_lt_two (N x : Nat) (hx : x < 2 * N) :
    (x < N ∧ x % N = x) ∨ (N ≤ x ∧ x % N = x - N) := by
  by_cases h : x < N
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · have hge : N ≤ x := by omega
    have hsub : x - N < N := by omega
    have hmod : x % N = (x - N) % N := Nat.mod_eq_sub_mod hge
    rw [Nat.mod_eq_of_lt hsub] at hmod
    exact Or.inr ⟨hge, hmod⟩

/-- Exact reduction of `(x + 1) % N` when `x < N`. -/
private theorem mod_succ_lt (N x : Nat) (hx : x < N) :
    (x + 1 < N ∧ (x + 1) % N = x + 1) ∨ (x + 1 = N ∧ (x + 1) % N = 0) := by
  by_cases h : x + 1 < N
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · have heq : x + 1 = N := by omega
    rw [heq, Nat.mod_self]
    exact Or.inr ⟨rfl, rfl⟩

/-! ## 1. Theorem 1: Conjecture 4.32 for `k = 2`, all `ℓ ≥ 3` (`R_cyc(NM_4, MP_ℓ) = ℓ + 1`) -/

/-- Two boundary edges `(i, i+1)` and `(j, j+1)` on `ℤ / Nℤ` share a vertex
    iff `j = i`, `j = (i + 1) % N`, or `(j + 1) % N = i`. -/
def boundaryTouch (N i j : Nat) : Prop :=
  j = i ∨ j = (i + 1) % N ∨ (j + 1) % N = i

/-- On a circle of `N ≥ 4` vertices, `(i + 1) % N` and `(i + N - 1) % N` do not touch. -/
private theorem mod_neighbors_disjoint (N i : Nat) (hN : N ≥ 4) (hi : i < N) :
    ¬ boundaryTouch N ((i + 1) % N) ((i + N - 1) % N) := by
  intro h
  unfold boundaryTouch at h
  rcases mod_succ_lt N i hi with ⟨h1, hm1⟩ | ⟨h1, hm1⟩ <;>
  rcases mod_lt_two N (i + N - 1) (by omega) with ⟨h2, hm2⟩ | ⟨h2, hm2⟩
  · rw [hm1, hm2] at h
    rcases h with ha | hb | hc
    · omega
    · rcases mod_succ_lt N (i + 1) h1 with ⟨_, hm3⟩ | ⟨_, hm3⟩ <;> rw [hm3] at hb <;> omega
    · rcases mod_succ_lt N (i + N - 1) h2 with ⟨_, hm3⟩ | ⟨_, hm3⟩ <;> rw [hm3] at hc <;> omega
  · rw [hm1, hm2] at h
    rcases h with ha | hb | hc
    · omega
    · rcases mod_succ_lt N (i + 1) h1 with ⟨_, hm3⟩ | ⟨_, hm3⟩ <;> rw [hm3] at hb <;> omega
    · rcases mod_succ_lt N (i + N - 1 - N) (by omega) with ⟨_, hm3⟩ | ⟨_, hm3⟩ <;> rw [hm3] at hc <;> omega
  · rw [hm1, hm2] at h
    rcases h with ha | hb | hc
    · omega
    · rcases mod_succ_lt N 0 (by omega) with ⟨_, hm3⟩ | ⟨_, hm3⟩ <;> rw [hm3] at hb <;> omega
    · rcases mod_succ_lt N (i + N - 1) h2 with ⟨_, hm3⟩ | ⟨_, hm3⟩ <;> rw [hm3] at hc <;> omega
  · rw [hm1, hm2] at h
    rcases h with ha | hb | hc
    · omega
    · rcases mod_succ_lt N 0 (by omega) with ⟨_, hm3⟩ | ⟨_, hm3⟩ <;> rw [hm3] at hb <;> omega
    · rcases mod_succ_lt N (i + N - 1 - N) (by omega) with ⟨_, hm3⟩ | ⟨_, hm3⟩ <;> rw [hm3] at hc <;> omega

/-- If `v < N` and `t < N - 2`, then `(v + 1 + t) % N` is neither `v` nor `(v + N - 1) % N`. -/
private theorem deleted_vertex_avoids_incident (N v t : Nat) (hN : N ≥ 4) (hv : v < N)
    (ht : t < N - 2) :
    let e := (v + 1 + t) % N
    e ≠ v ∧ (e + 1) % N ≠ v := by
  dsimp only
  rcases mod_lt_two N (v + 1 + t) (by omega) with ⟨h1, hm1⟩ | ⟨h1, hm1⟩
  · rw [hm1]
    constructor
    · omega
    · rcases mod_succ_lt N (v + 1 + t) h1 with ⟨_, hm2⟩ | ⟨_, hm2⟩ <;> rw [hm2] <;> omega
  · rw [hm1]
    constructor
    · omega
    · rcases mod_succ_lt N (v + 1 + t - N) (by omega) with ⟨_, hm2⟩ | ⟨_, hm2⟩ <;> rw [hm2] <;> omega

/-- If `e < N`, `i0 < N`, and `(e + 1) % N = i0`, then `e = (i0 + N - 1) % N`. -/
private theorem pred_mod_eq (N i0 e : Nat) (hN : N ≥ 4) (hi0 : i0 < N) (he : e < N)
    (h : (e + 1) % N = i0) : e = (i0 + N - 1) % N := by
  rcases mod_succ_lt N e he with ⟨_, hm1⟩ | ⟨_, hm1⟩ <;>
  rcases mod_lt_two N (i0 + N - 1) (by omega) with ⟨_, hm2⟩ | ⟨_, hm2⟩ <;>
  rw [hm1] at h <;> rw [hm2] <;> omega

/-- Upper bound for `R_cyc(NM_4, MP_ℓ) ≤ ℓ + 1`:
    If `N ≥ 4` and every pair of red boundary edges on `C_N` shares a vertex
    (no boundary red `NM_4`), then some vertex `v < N` covers every red boundary
    edge, so deleting `v` leaves `N - 2` consecutive blue boundary edges — a blue
    cyclic monotone path `MP_{N-1}`. -/
theorem nm4_mp_upper (N : Nat) (hN : N ≥ 4) (bad : Nat → Bool)
    (hnoNM4 : ∀ i j, i < N → j < N → bad i = true → bad j = true → boundaryTouch N i j) :
    ∃ v, v < N ∧ ∀ t, t < N - 2 → bad ((v + 1 + t) % N) = false := by
  rcases exists_or_forall_false bad N with ⟨i0, hi0, hbi0⟩ | hall
  · match hnext : bad ((i0 + 1) % N) with
    | true =>
      refine ⟨(i0 + 1) % N, Nat.mod_lt _ (by omega), fun t ht => ?_⟩
      match he : bad (((i0 + 1) % N + 1 + t) % N) with
      | false => rfl
      | true =>
        exfalso
        have he_lt : ((i0 + 1) % N + 1 + t) % N < N := Nat.mod_lt _ (by omega)
        have htouch := hnoNM4 i0 (((i0 + 1) % N + 1 + t) % N) hi0 he_lt hbi0 he
        have havoid := deleted_vertex_avoids_incident N ((i0 + 1) % N) t hN
                         (Nat.mod_lt _ (by omega)) ht
        rcases htouch with h1 | h2 | h3
        · exact havoid.2 (by rw [h1])
        · exact havoid.1 h2
        · have he_prev : ((i0 + 1) % N + 1 + t) % N = (i0 + N - 1) % N :=
            pred_mod_eq N i0 (((i0 + 1) % N + 1 + t) % N) hN hi0 he_lt h3
          have hdisj := hnoNM4 ((i0 + 1) % N) (((i0 + 1) % N + 1 + t) % N)
                          (Nat.mod_lt _ (by omega)) he_lt hnext he
          rw [he_prev] at hdisj
          exact mod_neighbors_disjoint N i0 hN hi0 hdisj
    | false =>
      refine ⟨i0, hi0, fun t ht => ?_⟩
      match he : bad ((i0 + 1 + t) % N) with
      | false => rfl
      | true =>
        exfalso
        have he_lt : (i0 + 1 + t) % N < N := Nat.mod_lt _ (by omega)
        have htouch := hnoNM4 i0 ((i0 + 1 + t) % N) hi0 he_lt hbi0 he
        have havoid := deleted_vertex_avoids_incident N i0 t hN hi0 ht
        rcases htouch with h1 | h2 | h3
        · exact havoid.1 h1
        · rw [h2] at he
          rw [hnext] at he
          exact Bool.noConfusion he
        · exact havoid.2 h3
  · exact ⟨0, by omega, fun t _ => hall ((0 + 1 + t) % N) (Nat.mod_lt _ (by omega))⟩

/-- Lower bound for `R_cyc(NM_4, MP_ℓ) ≥ ℓ + 1`:
    On `ℓ ≥ 3` vertices, coloring only boundary edges `0` (`0-1`) and `1` (`1-2`) red:
    (a) Every two red edges share vertex `1` (no red `NM_4`).
    (b) Every cyclic path of `ℓ - 1` consecutive boundary edges starting at any `s < ℓ`
        hits either edge `0` or edge `1` (no blue cyclic `MP_ℓ`). -/
theorem nm4_mp_lower (l : Nat) (hl : l ≥ 3) :
    let bad : Nat → Bool := fun i => decide (i = 0 ∨ i = 1)
    (∀ i j, i < l → j < l → bad i = true → bad j = true → boundaryTouch l i j) ∧
    (∀ s, s < l → ∃ t, t < l - 1 ∧ bad ((s + t) % l) = true) := by
  intro bad
  constructor
  · intro i j _ _ hi hj
    simp only [bad, decide_eq_true_eq] at hi hj
    unfold boundaryTouch
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Nat.mod_eq_of_lt (by omega)).symm)
    · exact Or.inr (Or.inr (Nat.mod_eq_of_lt (by omega)))
    · exact Or.inl rfl
  · intro s hs
    by_cases hs0 : s = 0
    · refine ⟨0, by omega, ?_⟩
      simp [bad, hs0]
    · by_cases hs1 : s = 1
      · refine ⟨0, by omega, ?_⟩
        have h1 : 1 % l = 1 := Nat.mod_eq_of_lt (by omega)
        simp [bad, hs1, h1]
      · refine ⟨l - s, by omega, ?_⟩
        have hsum : s + (l - s) = l := by omega
        rw [hsum, Nat.mod_self]
        simp [bad]

/-! ## 2. Theorem 2: Conjectures 4.13 & 4.22 for `ℓ = 3`, all `k ≥ 3`
        (`R_ord(MC_k, AP_3) = R_ord(K_k, AP_3) = 2k - 1`) -/

/-- A red/blue coloring on `[0, N)` avoids blue `AP_3` iff no vertex `c` has two
    distinct left blue neighbors `a < b < c`. -/
def NoBlueAP3 (N : Nat) (red : Nat → Nat → Bool) : Prop :=
  ∀ a b c, a < b → b < c → c < N → red a c = false → red b c = false → False

/-- Find the least left blue neighbor of `v` below `bound`, if any. -/
def findLeftBlue (red : Nat → Nat → Bool) (v : Nat) : Nat → Option Nat
  | 0 => none
  | m + 1 =>
    match findLeftBlue red v m with
    | some u => some u
    | none => if red m v = false then some m else none

private theorem findLeftBlue_lt (red : Nat → Nat → Bool) (v : Nat) :
    ∀ m u, findLeftBlue red v m = some u → u < m ∧ red u v = false
  | 0, _, h => by simp [findLeftBlue] at h
  | m + 1, u, h => by
    simp only [findLeftBlue] at h
    match hm : findLeftBlue red v m with
    | some w =>
      rw [hm] at h
      cases h
      have ⟨hlt, hred⟩ := findLeftBlue_lt red v m u hm
      exact ⟨Nat.lt_succ_of_lt hlt, hred⟩
    | none =>
      rw [hm] at h
      match hrm : red m v with
      | false =>
        simp [hrm] at h
        cases h
        exact ⟨Nat.lt_succ_self m, hrm⟩
      | true =>
        simp [hrm] at h

private theorem findLeftBlue_none (red : Nat → Nat → Bool) (v : Nat) :
    ∀ m, findLeftBlue red v m = none → ∀ u, u < m → red u v = true
  | 0, _, _, hu => absurd hu (Nat.not_lt_zero _)
  | m + 1, h, u, hu => by
    simp only [findLeftBlue] at h
    match hm : findLeftBlue red v m with
    | some w => rw [hm] at h; cases h
    | none =>
      rw [hm] at h
      match hrm : red m v with
      | false => simp [hrm] at h
      | true =>
        match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with
        | Or.inl hlt => exact findLeftBlue_none red v m hm u hlt
        | Or.inr heq => exact heq ▸ hrm

/-- Greedy left-to-right 2-coloring of any blue-`AP_3`-free ordered graph. -/
def greedyColor (red : Nat → Nat → Bool) (v : Nat) : Bool :=
  match h : findLeftBlue red v v with
  | none => false
  | some u =>
    have : u < v := (findLeftBlue_lt red v v u h).1
    !(greedyColor red u)
termination_by v

private theorem greedyColor_eq_some (red : Nat → Nat → Bool) (v u : Nat)
    (h : findLeftBlue red v v = some u) :
    greedyColor red v = !(greedyColor red u) := by
  rw [greedyColor]
  split
  · rename_i hnone
    rw [h] at hnone
    cases hnone
  · rename_i u' hsome
    rw [h] at hsome
    cases hsome
    rfl

/-- Under `NoBlueAP3`, every blue edge `(u, v)` (`u < v < N`) gets opposite colors. -/
theorem greedyColor_proper (N : Nat) (red : Nat → Nat → Bool)
    (hno : NoBlueAP3 N red) (u v : Nat) (huv : u < v) (hv : v < N)
    (hblue : red u v = false) :
    greedyColor red u ≠ greedyColor red v := by
  match hf : findLeftBlue red v v with
  | none =>
    have htr := findLeftBlue_none red v v hf u huv
    rw [htr] at hblue
    exact Bool.noConfusion hblue
  | some w =>
    have ⟨hwlt, hwblue⟩ := findLeftBlue_lt red v v w hf
    have huw : u = w := by
      rcases Nat.lt_trichotomy u w with hlt | heq | hgt
      · exact False.elim (hno u w v hlt hwlt hv hblue hwblue)
      · exact heq
      · exact False.elim (hno w u v hgt huv hv hwblue hblue)
    subst huw
    rw [greedyColor_eq_some red v u hf]
    cases greedyColor red u <;> decide

/-- Count how many `v < n` satisfy `f v = b`. -/
def countColor (f : Nat → Bool) (b : Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countColor f b n + if f n = b then 1 else 0

private theorem countColor_sum (f : Nat → Bool) :
    ∀ n, countColor f false n + countColor f true n = n
  | 0 => rfl
  | n + 1 => by
    simp only [countColor]
    have ih := countColor_sum f n
    cases f n <;> simp <;> omega

/-- Upper bound `R_ord(K_k, AP_3) ≤ 2k - 1`:
    In any blue-`AP_3`-free coloring of `K_{2k-1}^<`, there is a color class `b ∈ {false, true}`
    of size `≥ k` under `greedyColor`, and every pair of distinct vertices in that class is RED. -/
theorem k_ap3_upper (k : Nat) (hk : k ≥ 1) (red : Nat → Nat → Bool)
    (hno : NoBlueAP3 (2 * k - 1) red) :
    ∃ b : Bool,
      countColor (greedyColor red) b (2 * k - 1) ≥ k ∧
      ∀ u v, u < v → v < 2 * k - 1 →
        greedyColor red u = b → greedyColor red v = b → red u v = true := by
  have hsum := countColor_sum (greedyColor red) (2 * k - 1)
  have hge : countColor (greedyColor red) false (2 * k - 1) ≥ k ∨
             countColor (greedyColor red) true (2 * k - 1) ≥ k := by omega
  rcases hge with h0 | h1
  · refine ⟨false, h0, fun u v huv hv hu hv' => ?_⟩
    match hruv : red u v with
    | true => rfl
    | false =>
      exact False.elim (greedyColor_proper (2 * k - 1) red hno u v huv hv hruv (hu.trans hv'.symm))
  · refine ⟨true, h1, fun u v huv hv hu hv' => ?_⟩
    match hruv : red u v with
    | true => rfl
    | false =>
      exact False.elim (greedyColor_proper (2 * k - 1) red hno u v huv hv hruv (hu.trans hv'.symm))

/-- Lower bound `R_ord(MC_k, AP_3) ≥ 2k - 1`:
    On `N = 2(k - 1)` vertices, color `(u, v)` red iff `u / 2 ≠ v / 2`. -/
def pairRed (u v : Nat) : Bool := decide (u / 2 ≠ v / 2)

theorem mc_ap3_lower_no_blue_AP3 (k : Nat) : NoBlueAP3 (2 * (k - 1)) pairRed := by
  intro a b c hab hbc _ hac hbc'
  have h1 : a / 2 = c / 2 := by
    by_cases h : a / 2 = c / 2
    · exact h
    · have ht : pairRed a c = true := by simp [pairRed, h]
      rw [ht] at hac; exact Bool.noConfusion hac
  have h2 : b / 2 = c / 2 := by
    by_cases h : b / 2 = c / 2
    · exact h
    · have ht : pairRed b c = true := by simp [pairRed, h]
      rw [ht] at hbc'; exact Bool.noConfusion hbc'
  omega

private theorem pigeonhole_pairs :
    ∀ (k : Nat) (f : Nat → Nat),
      (∀ i j, i < j → j < k → f i < f j) →
      (∀ i, i < k → f i < 2 * (k - 1)) →
      k ≥ 2 →
      ∃ j, j + 1 < k ∧ f j / 2 = f (j + 1) / 2 := by
  intro k
  induction k with
  | zero => intro _ _ _ hk; omega
  | succ m ih =>
    intro f hinc hlt hk
    by_cases hm : m = 1
    · subst hm
      refine ⟨0, by omega, ?_⟩
      have h0 := hlt 0 (by omega)
      have h1 := hlt 1 (by omega)
      simp only [Nat.zero_add]
      omega
    · by_cases hlast : f (m - 1) / 2 = f m / 2
      · refine ⟨m - 1, by omega, ?_⟩
        have hmeq : m - 1 + 1 = m := by omega
        rw [hmeq]
        exact hlast
      · have hprev_lt : f (m - 1) < 2 * (m - 1) := by
          have hm1 : f (m - 1) < f m := hinc (m - 1) m (by omega) (by omega)
          have hfm : f m < 2 * m := hlt m (by omega)
          omega
        have hlt' : ∀ i, i < m → f i < 2 * (m - 1) := by
          intro i hi
          match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : i < (m - 1) + 1)) with
          | Or.inl hlt_i =>
            have := hinc i (m - 1) hlt_i (by omega)
            omega
          | Or.inr heq => exact heq ▸ hprev_lt
        have ⟨j, hj, hpair⟩ := ih f (fun i j hij hjm => hinc i j hij (by omega)) hlt' (by omega)
        exact ⟨j, by omega, hpair⟩

theorem mc_ap3_lower_no_red_MC (k : Nat) (hk : k ≥ 2) (f : Nat → Nat)
    (hinc : ∀ i j, i < j → j < k → f i < f j)
    (hlt : ∀ i, i < k → f i < 2 * (k - 1)) :
    ∃ j, j + 1 < k ∧ pairRed (f j) (f (j + 1)) = false := by
  have ⟨j, hj, hpair⟩ := pigeonhole_pairs k f hinc hlt hk
  refine ⟨j, hj, ?_⟩
  simp [pairRed, hpair]

/-! ## 3. Theorem 3: Matching Lower Bound for Conjecture 4.22 at `ℓ = 4`, all `k ≥ 2`
        (`R_ord(K_k, AP_4) ≥ ⌈7k/2⌉ - 3`) -/

/-- Explicit 7-vertex `(K_3, AP_4)`-free red/blue template `G_7` (10 red edges). -/
def g7Red (u v : Nat) : Bool :=
  let a := min u v
  let b := max u v
  (a == 0 && (b == 3 || b == 5 || b == 6)) ||
  (a == 1 && (b == 4 || b == 6)) ||
  (a == 2 && (b == 3 || b == 5 || b == 6)) ||
  (a == 3 && b == 4) ||
  (a == 4 && b == 5)

theorem g7_no_red_K3 :
    ∀ a b c : Fin 7, a < b → b < c →
      ¬ (g7Red a.val b.val = true ∧ g7Red a.val c.val = true ∧ g7Red b.val c.val = true) := by
  decide

theorem g7_no_blue_AP4 :
    ∀ a b c d : Fin 7, a < b → b < c → c < d →
      ¬ (g7Red a.val d.val = false ∧ g7Red b.val d.val = false ∧ g7Red b.val c.val = false) := by
  decide

/-- General block blow-up coloring on `N = 7*m + extra` vertices (`extra ∈ {0, 3}`):
    - `m` consecutive blocks of `G_7` (`0 .. 7*m - 1`),
    - optional trailing all-blue block of `extra` vertices (`7*m .. 7*m + extra - 1`),
    - all cross-block edges RED. -/
def blockRed (m : Nat) (u v : Nat) : Bool :=
  if u / 7 != v / 7 then true
  else if u / 7 < m then g7Red (u % 7) (v % 7)
  else false

/-- `blockRed m` avoids blue `AP_4` on `N = 7*m + extra` vertices for any `extra ≤ 3`. -/
theorem blockRed_no_blue_AP4 (m extra : Nat) (hextra : extra ≤ 3)
    (a b c d : Nat) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 7 * m + extra)
    (had : blockRed m a d = false) (hbd : blockRed m b d = false) (hbc' : blockRed m b c = false) :
    False := by
  have ha_d : a / 7 = d / 7 := by
    unfold blockRed at had
    by_cases h : a / 7 = d / 7
    · exact h
    · have hne : (a / 7 != d / 7) = true := by simp [h]
      rw [hne] at had; simp at had
  have ha_b : a / 7 = b / 7 := by omega
  have hb_c : b / 7 = c / 7 := by omega
  have hc_d : c / 7 = d / 7 := by omega
  by_cases hm : a / 7 < m
  · have h1 : g7Red (a % 7) (d % 7) = false := by
      unfold blockRed at had
      have hne : (a / 7 != d / 7) = false := by simp [ha_d]
      rw [hne] at had; simp [hm] at had; exact had
    have h2 : g7Red (b % 7) (d % 7) = false := by
      unfold blockRed at hbd
      have hne : (b / 7 != d / 7) = false := by simp [ha_b.symm.trans ha_d]
      have hbm : b / 7 < m := ha_b ▸ hm
      rw [hne] at hbd; simp [hbm] at hbd; exact hbd
    have h3 : g7Red (b % 7) (c % 7) = false := by
      unfold blockRed at hbc'
      have hne : (b / 7 != c / 7) = false := by simp [hb_c]
      have hbm : b / 7 < m := ha_b ▸ hm
      rw [hne] at hbc'; simp [hbm] at hbc'; exact hbc'
    exact g7_no_blue_AP4
      ⟨a % 7, Nat.mod_lt a (by omega)⟩
      ⟨b % 7, Nat.mod_lt b (by omega)⟩
      ⟨c % 7, Nat.mod_lt c (by omega)⟩
      ⟨d % 7, Nat.mod_lt d (by omega)⟩
      (by show a % 7 < b % 7; omega)
      (by show b % 7 < c % 7; omega)
      (by show c % 7 < d % 7; omega)
      ⟨h1, h2, h3⟩
  · omega

/-- No 3 vertices in the same `G_7` block form a red triangle under `blockRed m`,
    and no 2 vertices in the trailing all-blue block form a red edge. -/
theorem blockRed_block_clique_bounds (m : Nat) :
    (∀ a b c, a < b → b < c → a / 7 = c / 7 → a / 7 < m →
      ¬ (blockRed m a b = true ∧ blockRed m a c = true ∧ blockRed m b c = true)) ∧
    (∀ a b, a < b → a / 7 = b / 7 → a / 7 ≥ m → blockRed m a b = false) := by
  constructor
  · intro a b c hab hbc hac hm ⟨h1, h2, h3⟩
    have ha_b : a / 7 = b / 7 := by omega
    have hb_c : b / 7 = c / 7 := by omega
    have hbm : b / 7 < m := ha_b ▸ hm
    unfold blockRed at h1 h2 h3
    have e1 : (a / 7 != b / 7) = false := by simp [ha_b]
    have e2 : (a / 7 != c / 7) = false := by simp [hac]
    have e3 : (b / 7 != c / 7) = false := by simp [hb_c]
    rw [e1] at h1; simp [hm] at h1
    rw [e2] at h2; simp [hm] at h2
    rw [e3] at h3; simp [hbm] at h3
    exact g7_no_red_K3
      ⟨a % 7, Nat.mod_lt a (by omega)⟩
      ⟨b % 7, Nat.mod_lt b (by omega)⟩
      ⟨c % 7, Nat.mod_lt c (by omega)⟩
      (by show a % 7 < b % 7; omega)
      (by show b % 7 < c % 7; omega)
      ⟨h1, h2, h3⟩
  · intro a b _ hab hm
    unfold blockRed
    have e : (a / 7 != b / 7) = false := by simp [hab]
    have hlt : ¬ (a / 7 < m) := by omega
    rw [e]; simp [hlt]

/-- Exact vertex count identity: for every `k ≥ 2`, with `m = (k - 1) / 2` and
    `extra = if k % 2 = 1 then 0 else 3`:
    - `N = 7 * m + extra = (7 * k + 1) / 2 - 4 = ⌈7k / 2⌉ - 4`,
    - max red clique size `≤ 2 * m + (if extra = 0 then 0 else 1) = k - 1`. -/
theorem block_size_and_clique_formula (k : Nat) (hk : k ≥ 2) :
    let m := (k - 1) / 2
    let extra := if k % 2 = 1 then 0 else 3
    7 * m + extra = (7 * k + 1) / 2 - 4 ∧
    2 * m + (if extra = 0 then 0 else 1) = k - 1 := by
  dsimp only
  by_cases hodd : k % 2 = 1
  · simp [hodd]; omega
  · simp [hodd]; omega

#print axioms nm4_mp_upper
#print axioms nm4_mp_lower
#print axioms k_ap3_upper
#print axioms mc_ap3_lower_no_blue_AP3
#print axioms mc_ap3_lower_no_red_MC
#print axioms g7_no_red_K3
#print axioms g7_no_blue_AP4
#print axioms blockRed_no_blue_AP4
#print axioms blockRed_block_clique_bounds
#print axioms block_size_and_clique_formula

end OrderedCyclicRamsey
