/-!
# Counterexample to Conjecture 4.4 of Allie, Du Preez, Hefty, and Mafunda (arXiv:2611.27685)

Conjecture 4.4 of *Proximity and Remoteness in Trees with given Segment Sequence*
(arXiv:2611.27685v1, November 2026) asserts that for every segment sequence `D`,
a `D`-tree minimizing remoteness is either starlike (1 branch vertex) or a
`(Δ, 2)`-`D`-tree (2 branch vertices).

We refute this conjecture using the 14-segment sequence
  `D = (500, 100, 10, 10, 10, 10, 10, 1, 1, 1, 1, 1, 1, 1)`
of order `n = 658` (`M = n - 1 = 657`, segment-sum constant `C(D) = 130582`).

We construct an explicit `(8, 3)`-`D`-tree `T*` (3 branch vertices `b₀ --100-- b₁ --500-- b₂`,
with 7 length-1 leaf segments at `b₀`, 2 length-10 leaf segments at `b₁`, and 3 length-10
leaf segments at `b₂`) and prove:
1. Every leaf (hence every vertex, since outposts are leaves) of `T*` has transmission `≤ 201252`.
2. The unique starlike `D`-tree has maximum transmission `209082 > 201252`.
3. Every `(Δ, 2)`-`D`-tree has maximum transmission `≥ 201282 > 201252`.

Pure Lean 4 core, zero external dependencies, standard axioms only.
-/

namespace AllieRemoteness

/-- Sum of segment lengths `M = n - 1 = 657`. -/
def M : Nat := 657

/-- Order of every `D`-tree: `n = M + 1 = 658`. -/
def N : Nat := 658

/-- Segment-internal distance constant `C(D) = ∑ ℓ(ℓ + 1)/2 = 130582`. -/
def C_D : Nat :=
  500 * 501 / 2 + 100 * 101 / 2 + 5 * (10 * 11 / 2) + 7 * (1 * 2 / 2)

theorem C_D_eq : C_D = 130582 := by decide

/-- Leaf-offset function `f(ℓ) = ℓ * (M - ℓ)`. -/
def leafOffset (l : Nat) : Nat := l * (M - l)

/-! ## 1. The `(8, 3)`-`D`-tree Counterexample `T*` -/

/-- Excess transmission of the three branch vertices `b₀, b₁, b₂` of `T*`:
    `b₀ --100-- b₁ --500-- b₂`, with leaf sums `s₀ = 7`, `s₁ = 20`, `s₂ = 30`. -/
def tStar_b0 : Nat := 500 * 100 + 20 * 100 + 30 * (500 + 100)
def tStar_b1 : Nat := 7 * 100 + 30 * 500
def tStar_b2 : Nat := 100 * 500 + 7 * (500 + 100) + 20 * 500

/-- Exact transmissions of leaves attached to `b₀` (length 1), `b₁` (length 10), `b₂` (length 10). -/
def sigStar_leaf0 : Nat := C_D + tStar_b0 + leafOffset 1
def sigStar_leaf1 : Nat := C_D + tStar_b1 + leafOffset 10
def sigStar_leaf2 : Nat := C_D + tStar_b2 + leafOffset 10

/-- Maximum transmission of `T*`. -/
def maxSigTStar : Nat := max sigStar_leaf0 (max sigStar_leaf1 sigStar_leaf2)

theorem maxSigTStar_eq : maxSigTStar = 201252 := by decide

theorem sigStar_leaves_values :
    sigStar_leaf0 = 201238 ∧ sigStar_leaf1 = 152752 ∧ sigStar_leaf2 = 201252 := by
  decide

/-! ## 2. The Unique Starlike `D`-tree `T₁` -/

/-- Maximum transmission of the unique starlike `D`-tree (attained at the length-500 leaf). -/
def maxSigStarlike : Nat := C_D + leafOffset 500

theorem maxSigStarlike_eq : maxSigStarlike = 209082 := by decide

theorem tStar_beats_starlike : maxSigTStar < maxSigStarlike := by decide

/-! ## 3. Universal Lower Bound for Every `(Δ, 2)`-`D`-tree -/

/-- The four distinct segment lengths in `D`, encoded by index `0..3`:
    `0 ↦ 500` (count 1), `1 ↦ 100` (count 1), `2 ↦ 10` (count 5), `3 ↦ 1` (count 7). -/
structure Delta2Config where
  /-- Length of the unique internal segment (`∈ {500, 100, 10, 1}`). -/
  internalIdx : Fin 4
  /-- Multiplicity of each length `(500, 100, 10, 1)` on side `A`. -/
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat

def segLen : Fin 4 → Nat
  | ⟨0, _⟩ => 500
  | ⟨1, _⟩ => 100
  | ⟨2, _⟩ => 10
  | ⟨3, _⟩ => 1

def totalCount : Fin 4 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 7

def remCount (idx i : Fin 4) : Nat :=
  totalCount i - (if idx = i then 1 else 0)

/-- A `Delta2Config` represents a valid `(Δ, 2)`-`D`-tree iff `A` is a sub-multiset
    of `D \ {L}` and both sides `A` and `B = (D \ {L}) \ A` contain at least 2 segments
    (ensuring both branch vertices have degree `≥ 3`). -/
def Delta2Config.valid (c : Delta2Config) : Prop :=
  c.a0 ≤ remCount c.internalIdx ⟨0, by decide⟩ ∧
  c.a1 ≤ remCount c.internalIdx ⟨1, by decide⟩ ∧
  c.a2 ≤ remCount c.internalIdx ⟨2, by decide⟩ ∧
  c.a3 ≤ remCount c.internalIdx ⟨3, by decide⟩ ∧
  c.a0 + c.a1 + c.a2 + c.a3 ≥ 2 ∧
  (remCount c.internalIdx ⟨0, by decide⟩ - c.a0) +
  (remCount c.internalIdx ⟨1, by decide⟩ - c.a1) +
  (remCount c.internalIdx ⟨2, by decide⟩ - c.a2) +
  (remCount c.internalIdx ⟨3, by decide⟩ - c.a3) ≥ 2

def Delta2Config.sumA (c : Delta2Config) : Nat :=
  500 * c.a0 + 100 * c.a1 + 10 * c.a2 + c.a3

def Delta2Config.sumB (c : Delta2Config) : Nat :=
  let b0 := remCount c.internalIdx ⟨0, by decide⟩ - c.a0
  let b1 := remCount c.internalIdx ⟨1, by decide⟩ - c.a1
  let b2 := remCount c.internalIdx ⟨2, by decide⟩ - c.a2
  let b3 := remCount c.internalIdx ⟨3, by decide⟩ - c.a3
  500 * b0 + 100 * b1 + 10 * b2 + b3

def maxSegOfCounts (c0 c1 c2 c3 : Nat) : Nat :=
  if c0 > 0 then 500
  else if c1 > 0 then 100
  else if c2 > 0 then 10
  else if c3 > 0 then 1
  else 0

/-- Linearized equivalent of `leafOffset (maxSegOfCounts c0 c1 c2 c3)`. -/
def leafOffsetMax (c0 c1 c2 c3 : Nat) : Nat :=
  if c0 > 0 then 78500
  else if c1 > 0 then 55700
  else if c2 > 0 then 6470
  else if c3 > 0 then 656
  else 0

theorem leafOffset_maxSegOfCounts (c0 c1 c2 c3 : Nat) :
    leafOffset (maxSegOfCounts c0 c1 c2 c3) = leafOffsetMax c0 c1 c2 c3 := by
  cases c0 with
  | succ _ => simp [maxSegOfCounts, leafOffset, leafOffsetMax, M]
  | zero =>
    cases c1 with
    | succ _ => simp [maxSegOfCounts, leafOffset, leafOffsetMax, M]
    | zero =>
      cases c2 with
      | succ _ => simp [maxSegOfCounts, leafOffset, leafOffsetMax, M]
      | zero =>
        cases c3 with
        | succ _ => simp [maxSegOfCounts, leafOffset, leafOffsetMax, M]
        | zero => simp [maxSegOfCounts, leafOffset, leafOffsetMax, M]

def Delta2Config.maxA (c : Delta2Config) : Nat :=
  maxSegOfCounts c.a0 c.a1 c.a2 c.a3

def Delta2Config.maxB (c : Delta2Config) : Nat :=
  maxSegOfCounts
    (remCount c.internalIdx ⟨0, by decide⟩ - c.a0)
    (remCount c.internalIdx ⟨1, by decide⟩ - c.a1)
    (remCount c.internalIdx ⟨2, by decide⟩ - c.a2)
    (remCount c.internalIdx ⟨3, by decide⟩ - c.a3)

/-- Exact maximum transmission of a `(Δ, 2)`-`D`-tree. -/
def Delta2Config.maxSig (c : Delta2Config) : Nat :=
  let L := segLen c.internalIdx
  max (C_D + L * c.sumB + leafOffset c.maxA)
      (C_D + L * c.sumA + leafOffset c.maxB)

/-- Helper for `L = 500`, `100` on side `A` (`a0 = 0, a1 = 1`):
    either `b2 = 5 - a2 ≥ 3` (`W_B ≥ 30`, side `A` ≥ `201282`),
    or `b2 ≤ 2` (`W_B ≤ 27`, side `B` ≥ `202052` or `206238`). -/
private theorem case_L500_a1_1 (a2 a3 : Nat)
    (ha2 : a2 ≤ 5) (ha3 : a3 ≤ 7) (hA : 1 + a2 + a3 ≥ 2) (hB : (5 - a2) + (7 - a3) ≥ 2) :
    max (130582 + 500 * (10 * (5 - a2) + (7 - a3)) + leafOffsetMax 0 1 a2 a3)
        (130582 + 500 * (100 + 10 * a2 + a3) + leafOffsetMax 0 0 (5 - a2) (7 - a3)) ≥ 201282 := by
  have hL : leafOffsetMax 0 1 a2 a3 = 55700 := rfl
  rw [hL]
  match a2, ha2 with
  | 0, _ | 1, _ | 2, _ =>
    -- 5 - a2 ≥ 3, so sumB ≥ 30 and side A ≥ 130582 + 15000 + 55700 = 201282
    exact Nat.le_trans (by omega) (Nat.le_max_left _ _)
  | 3, _ | 4, _ =>
    -- 5 - a2 ∈ {1, 2}, so leafOffsetMax on side B is 6470 and sumA ≥ 130
    exact Nat.le_trans (by simp [leafOffsetMax]; omega) (Nat.le_max_right _ _)
  | 5, _ =>
    -- 5 - a2 = 0, so sumA ≥ 150 and side B ≥ 130582 + 75000 = 205582
    exact Nat.le_trans (by omega) (Nat.le_max_right _ _)
  | _ + 6, h => exfalso; omega

/-- Symmetric helper for `L = 500`, `100` on side `B` (`a0 = 0, a1 = 0`). -/
private theorem case_L500_a1_0 (a2 a3 : Nat)
    (ha2 : a2 ≤ 5) (ha3 : a3 ≤ 7) (hA : a2 + a3 ≥ 2) (hB : 1 + (5 - a2) + (7 - a3) ≥ 2) :
    max (130582 + 500 * (100 + 10 * (5 - a2) + (7 - a3)) + leafOffsetMax 0 0 a2 a3)
        (130582 + 500 * (10 * a2 + a3) + leafOffsetMax 0 1 (5 - a2) (7 - a3)) ≥ 201282 := by
  have hR : leafOffsetMax 0 1 (5 - a2) (7 - a3) = 55700 := rfl
  rw [hR]
  match a2, ha2 with
  | 0, _ =>
    -- a2 = 0, so sumB ≥ 150 and side A ≥ 130582 + 75000 = 205582
    exact Nat.le_trans (by omega) (Nat.le_max_left _ _)
  | 1, _ | 2, _ =>
    -- a2 ∈ {1, 2}, so leafOffsetMax on side A is 6470 and sumB ≥ 130
    exact Nat.le_trans (by simp [leafOffsetMax]; omega) (Nat.le_max_left _ _)
  | 3, _ | 4, _ | 5, _ =>
    -- a2 ≥ 3, so sumA ≥ 30 and side B ≥ 130582 + 15000 + 55700 = 201282
    exact Nat.le_trans (by omega) (Nat.le_max_right _ _)
  | _ + 6, h => exfalso; omega

/-- Every valid `(Δ, 2)`-`D`-tree has maximum transmission at least `201282`. -/
theorem every_delta2_ge_201282 (c : Delta2Config) (hv : c.valid) :
    c.maxSig ≥ 201282 := by
  rcases c with ⟨⟨idx, hidx⟩, a0, a1, a2, a3⟩
  simp only [Delta2Config.valid, Delta2Config.maxSig, Delta2Config.sumA, Delta2Config.sumB,
    Delta2Config.maxA, Delta2Config.maxB, leafOffset_maxSegOfCounts,
    remCount, totalCount, segLen, C_D] at hv ⊢
  match idx, hidx with
  | 0, _ =>
    -- Internal segment L = 500; remaining counts: (0, 1, 5, 7)
    simp at hv ⊢
    cases a0 with
    | succ _ => omega
    | zero =>
      cases a1 with
      | zero =>
        have h := case_L500_a1_0 a2 a3 (by omega) (by omega) (by omega) (by omega)
        simp at h ⊢
        exact h
      | succ a1' =>
        cases a1' with
        | zero =>
          have h := case_L500_a1_1 a2 a3 (by omega) (by omega) (by omega) (by omega)
          simp at h ⊢
          exact h
        | succ _ => omega
  | 1, _ | 2, _ | 3, _ =>
    -- Internal segment L ∈ {100, 10, 1}; the 500-segment is a leaf, so maxSig ≥ 209082 > 201282
    simp at hv ⊢
    cases a0 with
    | zero =>
      refine Nat.le_trans ?_ (Nat.le_max_right _ _)
      simp [leafOffsetMax]
      omega
    | succ a0' =>
      refine Nat.le_trans ?_ (Nat.le_max_left _ _)
      simp [leafOffsetMax]
      omega
  | _ + 4, h =>
    exfalso; omega

/-- Main refutation theorem: `T*` (a `(8, 3)`-`D`-tree with 3 branch vertices) has strictly
    smaller maximum transmission (and hence strictly smaller remoteness) than the unique
    starlike `D`-tree and every `(Δ, 2)`-`D`-tree. -/
theorem conjecture_4_4_refuted :
    maxSigTStar < maxSigStarlike ∧
    ∀ c : Delta2Config, c.valid → maxSigTStar < c.maxSig := by
  refine ⟨tStar_beats_starlike, ?_⟩
  intro c hv
  have h1 : maxSigTStar = 201252 := maxSigTStar_eq
  have h2 : c.maxSig ≥ 201282 := every_delta2_ge_201282 c hv
  omega

#print axioms conjecture_4_4_refuted

end AllieRemoteness
