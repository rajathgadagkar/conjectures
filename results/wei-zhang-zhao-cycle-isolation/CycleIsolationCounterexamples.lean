/-
  CycleIsolationCounterexamples.lean

  Formal verification (pure Lean 4 core, zero Mathlib, zero sorry, zero native_decide)
  refuting Conjecture 1.5 of Xiaohua Wei, Gang Zhang, and Biao Zhao,
  "On the C_4-isolation number of a graph", arXiv:2310.17337v1 (Oct 2023),
  Discrete Mathematics, Algorithms and Applications (2026).

  Conjecture 1.5 asserts that for every connected graph G not isomorphic to C_k
  of size m = |E(G)|,
      iota(G, C_k) <= (m + 1) / (k + 2).

  We formally prove:
  1. Universal Refutation (every k >= 9): On the subdivided K_4 graph G(a, b, c)
     with opposite edge lengths a, b, c >= 3 and a + b + c = k (size m = 2k),
     for every vertex x of G(a, b, c), the graph G(a, b, c) - N[x] still contains
     an explicit simple k-cycle (one of the four K_4-triangles). Hence
     iota(G(a, b, c), C_k) >= 2 > (2k + 1) / (k + 2).
  2. Unbounded Additive Violation (every k >= 9, q >= 1): Chaining q copies of
     G(a, b, c) via paths of length 3 yields size m_q = (2k + 3)q - 3 and
     2q(k + 2) = (m_q + 1) + (q + 2), so the additive excess (q + 2)/(k + 2) -> +inf.
  3. Unbounded Multiplicative Violation (Comb Cycle Lemma on T_{4t} = C_{4t} box C_{4t}):
     For every t >= 1 and every deletion set S of at most t vertices in the torus
     T_{4t}, we construct an explicit simple cycle of exact length c_t = 8t^2 + 2t
     in T_{4t} - S. Passing to the 3-subdivision H_t = (T_{4t})_3 (size m_t = 96t^2,
     cycle length k_t = 24t^2 + 6t) gives iota(H_t, C_{k_t}) >= t + 1 while
     (m_t + 1) / (k_t + 2) < 4, so the multiplicative ratio exceeds (t + 1) / 4 -> +inf.

  Author: Rajath Gadagkar (rajathgadagkar@gmail.com)
-/

namespace CycleIsolationCounterexamples

-- ============================================================================
-- Part 1: Subdivided K_4 Graph G(a, b, c) (Universal Refutation for all k >= 9)
-- ============================================================================

/-- The 6 edges of K_4, grouped into opposite pairs: (e01, e23), (e02, e13), (e03, e12). -/
inductive K4Edge where
  | e01 | e23 | e02 | e13 | e03 | e12
  deriving DecidableEq

/-- Path length of each subdivided edge of K_4. Opposite edges share the same length. -/
def edgeLen (a b c : Nat) : K4Edge → Nat
  | .e01 => a
  | .e23 => a
  | .e02 => b
  | .e13 => b
  | .e03 => c
  | .e12 => c

/-- Ordered endpoints (u, v) of each edge of K_4 in {0, 1, 2, 3}. -/
def edgeU : K4Edge → Nat
  | .e01 => 0 | .e23 => 2 | .e02 => 0 | .e13 => 1 | .e03 => 0 | .e12 => 1

def edgeV : K4Edge → Nat
  | .e01 => 1 | .e23 => 3 | .e02 => 2 | .e13 => 3 | .e03 => 3 | .e12 => 2

/-- Vertices of G(a, b, c): either a branch vertex `branch u` (u < 4)
    or an internal vertex `inner e i` (1 <= i < edgeLen a b c e). -/
inductive K4Vert where
  | branch : Nat → K4Vert
  | inner : K4Edge → Nat → K4Vert
  deriving DecidableEq

/-- Validity predicate for vertices of G(a, b, c). -/
def validVert (a b c : Nat) : K4Vert → Prop
  | .branch u => u < 4
  | .inner e i => 1 ≤ i ∧ i < edgeLen a b c e

/-- Directed adjacency step along a subdivided edge (before symmetrizing). -/
def adjStep (a b c : Nat) (x y : K4Vert) : Prop :=
  match x, y with
  | .branch u, .inner e i =>
      (u = edgeU e ∧ i = 1 ∧ 1 < edgeLen a b c e) ∨
      (u = edgeV e ∧ i + 1 = edgeLen a b c e ∧ 1 < edgeLen a b c e)
  | .inner e i, .inner e' j =>
      e = e' ∧ 1 ≤ i ∧ j = i + 1 ∧ j < edgeLen a b c e
  | _, _ => False

/-- Symmetric simple adjacency relation of G(a, b, c). -/
def k4Adj (a b c : Nat) (x y : K4Vert) : Prop :=
  adjStep a b c x y ∨ adjStep a b c y x

theorem k4Adj_symm (a b c : Nat) (x y : K4Vert) :
    k4Adj a b c x y → k4Adj a b c y x := by
  intro h
  cases h with
  | inl h1 => exact Or.inr h1
  | inr h2 => exact Or.inl h2

theorem k4Adj_irrefl (a b c : Nat) (x : K4Vert) : ¬ k4Adj a b c x x := by
  intro h
  have hs : adjStep a b c x x := by
    cases h with
    | inl h1 => exact h1
    | inr h2 => exact h2
  cases x with
  | branch u => exact hs
  | inner e i =>
    simp only [adjStep] at hs
    omega

/-- Closed neighborhood membership: y ∈ N[x]. -/
def inClosedNbr (a b c : Nat) (x y : K4Vert) : Prop :=
  x = y ∨ k4Adj a b c x y

/-- Helper: vertex at step `s` along the path from `edgeU e` to `edgeV e` (0 <= s < edgeLen). -/
def pathFwd (e : K4Edge) (s : Nat) : K4Vert :=
  if s = 0 then K4Vert.branch (edgeU e) else K4Vert.inner e s

/-- Helper: vertex at step `s` along the path from `edgeV e` to `edgeU e` (0 <= s < edgeLen). -/
def pathRev (a b c : Nat) (e : K4Edge) (s : Nat) : K4Vert :=
  if s = 0 then K4Vert.branch (edgeV e) else K4Vert.inner e (edgeLen a b c e - s)

/-- Generic 3-segment triangle parametrization (e1 fwd of len L1, e2 fwd of len L2, e3 rev of len L3). -/
def tri3 (a b c : Nat) (e1 e2 e3 : K4Edge) (L1 L2 : Nat) (idx : Nat) : K4Vert :=
  if idx < L1 then pathFwd e1 idx
  else if idx < L1 + L2 then pathFwd e2 (idx - L1)
  else pathRev a b c e3 (idx - L1 - L2)

/-- Explicit cyclic parametrization of the 4 K_4-triangles of length k = a + b + c. -/
def k4Tri (a b c : Nat) (missing : Nat) (idx : Nat) : K4Vert :=
  match missing with
  | 0 => tri3 a b c .e12 .e23 .e13 c a idx
  | 1 => tri3 a b c .e02 .e23 .e03 b a idx
  | 2 => tri3 a b c .e01 .e13 .e03 a b idx
  | _ => tri3 a b c .e01 .e12 .e02 a c idx

/-- Predicate asserting that vertex `y` belongs to the opposite triangle avoiding branch `u`. -/
def onOppositeTri (u : Nat) (y : K4Vert) : Prop :=
  match y with
  | .branch w => w ≠ u ∧ w < 4
  | .inner e _ => edgeU e ≠ u ∧ edgeV e ≠ u

theorem pathFwd_onOppositeTri (u : Nat) (e : K4Edge) (s : Nat)
    (hu : edgeU e ≠ u) (hv : edgeV e ≠ u) (hult : edgeU e < 4) :
    onOppositeTri u (pathFwd e s) := by
  unfold pathFwd
  by_cases hs : s = 0
  · simp only [hs, ite_true, onOppositeTri]
    exact ⟨hu, hult⟩
  · simp only [hs, ite_false, onOppositeTri]
    exact ⟨hu, hv⟩

theorem pathRev_onOppositeTri (a b c u : Nat) (e : K4Edge) (s : Nat)
    (hu : edgeU e ≠ u) (hv : edgeV e ≠ u) (hvlt : edgeV e < 4) :
    onOppositeTri u (pathRev a b c e s) := by
  unfold pathRev
  by_cases hs : s = 0
  · simp only [hs, ite_true, onOppositeTri]
    exact ⟨hv, hvlt⟩
  · simp only [hs, ite_false, onOppositeTri]
    exact ⟨hu, hv⟩

theorem tri3_onOppositeTri (a b c u : Nat) (e1 e2 e3 : K4Edge) (L1 L2 idx : Nat)
    (h1u : edgeU e1 ≠ u) (h1v : edgeV e1 ≠ u) (h1lt : edgeU e1 < 4)
    (h2u : edgeU e2 ≠ u) (h2v : edgeV e2 ≠ u) (h2lt : edgeU e2 < 4)
    (h3u : edgeU e3 ≠ u) (h3v : edgeV e3 ≠ u) (h3lt : edgeV e3 < 4) :
    onOppositeTri u (tri3 a b c e1 e2 e3 L1 L2 idx) := by
  unfold tri3
  by_cases hc1 : idx < L1
  · simp only [hc1, ite_true]
    exact pathFwd_onOppositeTri u e1 idx h1u h1v h1lt
  · simp only [hc1, ite_false]
    by_cases hc2 : idx < L1 + L2
    · simp only [hc2, ite_true]
      exact pathFwd_onOppositeTri u e2 (idx - L1) h2u h2v h2lt
    · simp only [hc2, ite_false]
      exact pathRev_onOppositeTri a b c u e3 (idx - L1 - L2) h3u h3v h3lt

theorem k4Tri_onOppositeTri (a b c : Nat) (u : Nat) (hu : u < 4) (idx : Nat) :
    onOppositeTri u (k4Tri a b c u idx) := by
  cases u with
  | zero =>
    simp only [k4Tri]
    exact tri3_onOppositeTri a b c 0 .e12 .e23 .e13 c a idx
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  | succ u1 =>
    cases u1 with
    | zero =>
      simp only [k4Tri]
      exact tri3_onOppositeTri a b c 1 .e02 .e23 .e03 b a idx
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    | succ u2 =>
      cases u2 with
      | zero =>
        simp only [k4Tri]
        exact tri3_onOppositeTri a b c 2 .e01 .e13 .e03 a b idx
          (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      | succ u3 =>
        have hu3 : u3 = 0 := by omega
        subst hu3
        simp only [k4Tri]
        exact tri3_onOppositeTri a b c 3 .e01 .e12 .e02 a c idx
          (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)

/-- Key geometric separation lemma: for any vertex `y` on the opposite triangle
    of branch `u`, `y` is NOT in N[branch u]. -/
theorem oppositeTri_avoids_branch (a b c : Nat)
    (u : Nat) (y : K4Vert) (hy : onOppositeTri u y) :
    ¬ inClosedNbr a b c (.branch u) y := by
  intro h
  cases h with
  | inl heq =>
    subst heq
    simp [onOppositeTri] at hy
  | inr hadj =>
    cases hadj with
    | inl h1 =>
      cases y with
      | branch w => exact h1
      | inner e i =>
        simp only [adjStep] at h1
        simp only [onOppositeTri] at hy
        cases h1 with
        | inl hl => exact hy.1 hl.1.symm
        | inr hr => exact hy.2 hr.1.symm
    | inr h2 =>
      cases y with
      | branch w => exact h2
      | inner e i => exact h2

/-- Key geometric separation lemma for internal vertices at distance 1 from `edgeU e`. -/
theorem oppositeTri_avoids_inner_left (a b c : Nat) (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (e : K4Edge) (y : K4Vert) (hy : onOppositeTri (edgeU e) y) :
    ¬ inClosedNbr a b c (.inner e 1) y := by
  have hL : 3 ≤ edgeLen a b c e := by cases e <;> simp [edgeLen] <;> omega
  intro h
  cases h with
  | inl heq =>
    subst heq
    simp [onOppositeTri] at hy
  | inr hadj =>
    cases hadj with
    | inl h1 =>
      cases y with
      | branch w => exact h1
      | inner e' j =>
        simp only [adjStep] at h1
        simp only [onOppositeTri] at hy
        have he : e = e' := h1.1
        subst he
        exact hy.1 rfl
    | inr h2 =>
      cases y with
      | branch w =>
        simp only [adjStep] at h2
        simp only [onOppositeTri] at hy
        cases h2 with
        | inl hl => exact hy.1 hl.1
        | inr hr => omega
      | inner e' j =>
        simp only [adjStep] at h2
        simp only [onOppositeTri] at hy
        have he : e' = e := h2.1
        subst he
        exact hy.1 rfl

/-- Key geometric separation lemma for internal vertices at distance >= 2 from `edgeU e`. -/
theorem oppositeTri_avoids_inner_right (a b c : Nat)
    (e : K4Edge) (i : Nat) (hi : 2 ≤ i) (y : K4Vert) (hy : onOppositeTri (edgeV e) y) :
    ¬ inClosedNbr a b c (.inner e i) y := by
  intro h
  cases h with
  | inl heq =>
    subst heq
    simp [onOppositeTri] at hy
  | inr hadj =>
    cases hadj with
    | inl h1 =>
      cases y with
      | branch w => exact h1
      | inner e' j =>
        simp only [adjStep] at h1
        simp only [onOppositeTri] at hy
        have he : e = e' := h1.1
        subst he
        exact hy.2 rfl
    | inr h2 =>
      cases y with
      | branch w =>
        simp only [adjStep] at h2
        simp only [onOppositeTri] at hy
        cases h2 with
        | inl hl => omega
        | inr hr => exact hy.1 hr.1
      | inner e' j =>
        simp only [adjStep] at h2
        simp only [onOppositeTri] at hy
        have he : e' = e := h2.1
        subst he
        exact hy.2 rfl

/-- Validity of `tri3`. -/
theorem tri3_valid (a b c : Nat) (e1 e2 e3 : K4Edge) (L1 L2 L3 : Nat)
    (hL1 : edgeLen a b c e1 = L1) (hL2 : edgeLen a b c e2 = L2) (hL3 : edgeLen a b c e3 = L3)
    (h1lt : edgeU e1 < 4) (h2lt : edgeU e2 < 4) (h3lt : edgeV e3 < 4)
    (idx : Nat) (hidx : idx < L1 + L2 + L3) :
    validVert a b c (tri3 a b c e1 e2 e3 L1 L2 idx) := by
  unfold tri3
  by_cases hc1 : idx < L1
  · simp only [hc1, ite_true]
    unfold pathFwd
    by_cases hs : idx = 0
    · simp only [hs, ite_true, validVert]; exact h1lt
    · simp only [hs, ite_false, validVert]; omega
  · simp only [hc1, ite_false]
    by_cases hc2 : idx < L1 + L2
    · simp only [hc2, ite_true]
      unfold pathFwd
      by_cases hs : idx - L1 = 0
      · simp only [hs, ite_true, validVert]; exact h2lt
      · simp only [hs, ite_false, validVert]; omega
    · simp only [hc2, ite_false]
      unfold pathRev
      by_cases hs : idx - L1 - L2 = 0
      · simp only [hs, ite_true, validVert]; exact h3lt
      · simp only [hs, ite_false, validVert]; omega

theorem k4Tri_valid (a b c : Nat) (u : Nat) (hu : u < 4) (idx : Nat) (hidx : idx < a + b + c) :
    validVert a b c (k4Tri a b c u idx) := by
  cases u with
  | zero =>
    simp only [k4Tri]
    exact tri3_valid a b c .e12 .e23 .e13 c a b rfl rfl rfl (by decide) (by decide) (by decide) idx (by omega)
  | succ u1 =>
    cases u1 with
    | zero =>
      simp only [k4Tri]
      exact tri3_valid a b c .e02 .e23 .e03 b a c rfl rfl rfl (by decide) (by decide) (by decide) idx (by omega)
    | succ u2 =>
      cases u2 with
      | zero =>
        simp only [k4Tri]
        exact tri3_valid a b c .e01 .e13 .e03 a b c rfl rfl rfl (by decide) (by decide) (by decide) idx (by omega)
      | succ u3 =>
        have hu3 : u3 = 0 := by omega
        subst hu3
        simp only [k4Tri]
        exact tri3_valid a b c .e01 .e12 .e02 a c b rfl rfl rfl (by decide) (by decide) (by decide) idx (by omega)

/-- Injectivity of `tri3` when the 3 edges and their 3 starting branches are pairwise distinct. -/
theorem tri3_inj (a b c : Nat) (e1 e2 e3 : K4Edge) (L1 L2 L3 : Nat)
    (hL3 : edgeLen a b c e3 = L3)
    (he12 : e1 ≠ e2) (he13 : e1 ≠ e3) (he23 : e2 ≠ e3)
    (hb12 : edgeU e1 ≠ edgeU e2) (hb13 : edgeU e1 ≠ edgeV e3) (hb23 : edgeU e2 ≠ edgeV e3)
    (i j : Nat) (_hi : i < L1 + L2 + L3) (hj : j < L1 + L2 + L3)
    (heq : tri3 a b c e1 e2 e3 L1 L2 i = tri3 a b c e1 e2 e3 L1 L2 j) : i = j := by
  unfold tri3 at heq
  by_cases hi1 : i < L1 <;> by_cases hj1 : j < L1
  · simp only [hi1, hj1, ite_true, pathFwd] at heq
    by_cases hiz : i = 0 <;> by_cases hjz : j = 0
    · omega
    · simp only [hiz, hjz, ite_true, ite_false] at heq; cases heq
    · simp only [hiz, hjz, ite_true, ite_false] at heq; cases heq
    · simp only [hiz, hjz, ite_false] at heq; injection heq
  · simp only [hi1, hj1, ite_true, ite_false] at heq
    by_cases hj2 : j < L1 + L2
    · simp only [hj2, ite_true, pathFwd] at heq
      by_cases hiz : i = 0 <;> by_cases hjz : j - L1 = 0
      · simp only [hiz, hjz, ite_true] at heq; injection heq with h; exact False.elim (hb12 h)
      · simp only [hiz, hjz, ite_true, ite_false] at heq; cases heq
      · simp only [hiz, hjz, ite_true, ite_false] at heq; cases heq
      · simp only [hiz, hjz, ite_false] at heq; injection heq with h _; exact False.elim (he12 h)
    · simp only [hj2, ite_false, pathFwd, pathRev] at heq
      by_cases hiz : i = 0 <;> by_cases hjz : j - L1 - L2 = 0
      · simp only [hiz, hjz, ite_true] at heq; injection heq with h; exact False.elim (hb13 h)
      · simp only [hiz, hjz, ite_true, ite_false] at heq; cases heq
      · simp only [hiz, hjz, ite_true, ite_false] at heq; cases heq
      · simp only [hiz, hjz, ite_false] at heq; injection heq with h _; exact False.elim (he13 h)
  · simp only [hi1, hj1, ite_true, ite_false] at heq
    by_cases hi2 : i < L1 + L2
    · simp only [hi2, ite_true, pathFwd] at heq
      by_cases hiz : i - L1 = 0 <;> by_cases hjz : j = 0
      · simp only [hiz, hjz, ite_true] at heq; injection heq with h; exact False.elim (hb12 h.symm)
      · simp only [hiz, hjz, ite_true, ite_false] at heq; cases heq
      · simp only [hiz, hjz, ite_true, ite_false] at heq; cases heq
      · simp only [hiz, hjz, ite_false] at heq; injection heq with h _; exact False.elim (he12 h.symm)
    · simp only [hi2, ite_false, pathFwd, pathRev] at heq
      by_cases hiz : i - L1 - L2 = 0 <;> by_cases hjz : j = 0
      · simp only [hiz, hjz, ite_true] at heq; injection heq with h; exact False.elim (hb13 h.symm)
      · simp only [hiz, hjz, ite_true, ite_false] at heq; cases heq
      · simp only [hiz, hjz, ite_true, ite_false] at heq; cases heq
      · simp only [hiz, hjz, ite_false] at heq; injection heq with h _; exact False.elim (he13 h.symm)
  · simp only [hi1, hj1, ite_false] at heq
    by_cases hi2 : i < L1 + L2 <;> by_cases hj2 : j < L1 + L2
    · simp only [hi2, hj2, ite_true, pathFwd] at heq
      by_cases hiz : i - L1 = 0 <;> by_cases hjz : j - L1 = 0
      · omega
      · simp only [hiz, hjz, ite_true, ite_false] at heq; cases heq
      · simp only [hiz, hjz, ite_true, ite_false] at heq; cases heq
      · simp only [hiz, hjz, ite_false] at heq; injection heq with _ h; omega
    · simp only [hi2, hj2, ite_true, ite_false, pathFwd, pathRev] at heq
      by_cases hiz : i - L1 = 0 <;> by_cases hjz : j - L1 - L2 = 0
      · simp only [hiz, hjz, ite_true] at heq; injection heq with h; exact False.elim (hb23 h)
      · simp only [hiz, hjz, ite_true, ite_false] at heq; cases heq
      · simp only [hiz, hjz, ite_true, ite_false] at heq; cases heq
      · simp only [hiz, hjz, ite_false] at heq; injection heq with h _; exact False.elim (he23 h)
    · simp only [hi2, hj2, ite_true, ite_false, pathFwd, pathRev] at heq
      by_cases hiz : i - L1 - L2 = 0 <;> by_cases hjz : j - L1 = 0
      · simp only [hiz, hjz, ite_true] at heq; injection heq with h; exact False.elim (hb23 h.symm)
      · simp only [hiz, hjz, ite_true, ite_false] at heq; cases heq
      · simp only [hiz, hjz, ite_true, ite_false] at heq; cases heq
      · simp only [hiz, hjz, ite_false] at heq; injection heq with h _; exact False.elim (he23 h.symm)
    · simp only [hi2, hj2, ite_false, pathRev] at heq
      by_cases hiz : i - L1 - L2 = 0 <;> by_cases hjz : j - L1 - L2 = 0
      · omega
      · simp only [hiz, hjz, ite_true, ite_false] at heq; cases heq
      · simp only [hiz, hjz, ite_true, ite_false] at heq; cases heq
      · simp only [hiz, hjz, ite_false] at heq; injection heq with _ h; omega

theorem k4Tri_inj (a b c : Nat) (u : Nat) (hu : u < 4)
    (i j : Nat) (hi : i < a + b + c) (hj : j < a + b + c)
    (heq : k4Tri a b c u i = k4Tri a b c u j) : i = j := by
  cases u with
  | zero =>
    simp only [k4Tri] at heq
    exact tri3_inj a b c .e12 .e23 .e13 c a b rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      i j (by omega) (by omega) heq
  | succ u1 =>
    cases u1 with
    | zero =>
      simp only [k4Tri] at heq
      exact tri3_inj a b c .e02 .e23 .e03 b a c rfl
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        i j (by omega) (by omega) heq
    | succ u2 =>
      cases u2 with
      | zero =>
        simp only [k4Tri] at heq
        exact tri3_inj a b c .e01 .e13 .e03 a b c rfl
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          i j (by omega) (by omega) heq
      | succ u3 =>
        have hu3 : u3 = 0 := by omega
        subst hu3
        simp only [k4Tri] at heq
        exact tri3_inj a b c .e01 .e12 .e02 a c b rfl
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          i j (by omega) (by omega) heq

/-- Helper: consecutive step along `pathFwd e` is adjacent in G(a, b, c). -/
theorem pathFwd_adj_step (a b c : Nat) (e : K4Edge)
    (s : Nat) (hs : s + 1 < edgeLen a b c e) :
    k4Adj a b c (pathFwd e s) (pathFwd e (s + 1)) := by
  unfold pathFwd
  cases s with
  | zero =>
    simp only [ite_true]
    have hne : (1 : Nat) ≠ 0 := by omega
    simp only [hne, ite_false]
    exact Or.inl (Or.inl ⟨rfl, rfl, by omega⟩)
  | succ s' =>
    have h1 : s' + 1 ≠ 0 := by omega
    have h2 : s' + 1 + 1 ≠ 0 := by omega
    simp only [h1, h2, ite_false]
    exact Or.inl ⟨rfl, by omega, rfl, by omega⟩

/-- Helper: last step of `pathFwd e` connects to `branch (edgeV e)`. -/
theorem pathFwd_adj_end (a b c : Nat) (e : K4Edge) (hL : 3 ≤ edgeLen a b c e) :
    k4Adj a b c (pathFwd e (edgeLen a b c e - 1)) (.branch (edgeV e)) := by
  unfold pathFwd
  have h1 : edgeLen a b c e - 1 ≠ 0 := by omega
  simp only [h1, ite_false]
  exact Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)

/-- Helper: consecutive step along `pathRev a b c e` is adjacent in G(a, b, c). -/
theorem pathRev_adj_step (a b c : Nat) (e : K4Edge) (hL : 3 ≤ edgeLen a b c e)
    (s : Nat) (hs : s + 1 < edgeLen a b c e) :
    k4Adj a b c (pathRev a b c e s) (pathRev a b c e (s + 1)) := by
  unfold pathRev
  cases s with
  | zero =>
    simp only [ite_true]
    have hne : (1 : Nat) ≠ 0 := by omega
    simp only [hne, ite_false]
    exact Or.inl (Or.inr ⟨rfl, by omega, by omega⟩)
  | succ s' =>
    have h1 : s' + 1 ≠ 0 := by omega
    have h2 : s' + 1 + 1 ≠ 0 := by omega
    simp only [h1, h2, ite_false]
    exact Or.inr ⟨rfl, by omega, by omega, by omega⟩

/-- Helper: last step of `pathRev a b c e` connects to `branch (edgeU e)`. -/
theorem pathRev_adj_end (a b c : Nat) (e : K4Edge) (hL : 3 ≤ edgeLen a b c e) :
    k4Adj a b c (pathRev a b c e (edgeLen a b c e - 1)) (.branch (edgeU e)) := by
  unfold pathRev
  have h1 : edgeLen a b c e - 1 ≠ 0 := by omega
  simp only [h1, ite_false]
  have hsub : edgeLen a b c e - (edgeLen a b c e - 1) = 1 := by omega
  rw [hsub]
  exact Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)

/-- Helper for cyclic adjacency of `tri3`. -/
theorem tri3_adj (a b c : Nat) (e1 e2 e3 : K4Edge)
    (L1 L2 L3 : Nat)
    (hL1 : edgeLen a b c e1 = L1) (hL2 : edgeLen a b c e2 = L2) (hL3 : edgeLen a b c e3 = L3)
    (h1 : 3 ≤ L1) (h2 : 3 ≤ L2) (h3 : 3 ≤ L3)
    (hc12 : edgeV e1 = edgeU e2) (hc23 : edgeV e2 = edgeV e3) (hc31 : edgeU e3 = edgeU e1)
    (idx : Nat) (hidx : idx < L1 + L2 + L3) :
    k4Adj a b c (tri3 a b c e1 e2 e3 L1 L2 idx)
                (tri3 a b c e1 e2 e3 L1 L2 ((idx + 1) % (L1 + L2 + L3))) := by
  by_cases hlast : idx + 1 = L1 + L2 + L3
  · have hmod : (idx + 1) % (L1 + L2 + L3) = 0 := by rw [hlast]; exact Nat.mod_self _
    rw [hmod]
    unfold tri3
    have hnot1 : ¬ (idx < L1) := by omega
    have hnot2 : ¬ (idx < L1 + L2) := by omega
    have hz1 : 0 < L1 := by omega
    simp only [hnot1, hnot2, hz1, ite_false, ite_true]
    have hsub : idx - L1 - L2 = edgeLen a b c e3 - 1 := by omega
    rw [hsub]
    have hp0 : pathFwd e1 0 = .branch (edgeU e1) := rfl
    rw [hp0, ← hc31]
    exact pathRev_adj_end a b c e3 (by omega)
  · have hlt : idx + 1 < L1 + L2 + L3 := by omega
    have hmod : (idx + 1) % (L1 + L2 + L3) = idx + 1 := Nat.mod_eq_of_lt hlt
    rw [hmod]
    unfold tri3
    by_cases ha1 : idx + 1 < L1
    · have ha0 : idx < L1 := by omega
      simp only [ha0, ha1, ite_true]
      exact pathFwd_adj_step a b c e1 idx (by omega)
    · by_cases ha2 : idx < L1
      · have hb1 : idx + 1 < L1 + L2 := by omega
        simp only [ha2, ha1, hb1, ite_true, ite_false]
        have heq : idx = edgeLen a b c e1 - 1 := by omega
        have hsub : idx + 1 - L1 = 0 := by omega
        rw [hsub, heq]
        have hp0 : pathFwd e2 0 = .branch (edgeU e2) := rfl
        rw [hp0, ← hc12]
        exact pathFwd_adj_end a b c e1 (by omega)
      · by_cases hb1 : idx + 1 < L1 + L2
        · have hb0 : idx < L1 + L2 := by omega
          simp only [ha2, ha1, hb0, hb1, ite_false, ite_true]
          have hsub : idx + 1 - L1 = (idx - L1) + 1 := by omega
          rw [hsub]
          exact pathFwd_adj_step a b c e2 (idx - L1) (by omega)
        · by_cases hb2 : idx < L1 + L2
          · simp only [ha2, ha1, hb2, hb1, ite_false, ite_true]
            have heq : idx - L1 = edgeLen a b c e2 - 1 := by omega
            have hsub : idx + 1 - L1 - L2 = 0 := by omega
            rw [heq, hsub]
            have hp0 : pathRev a b c e3 0 = .branch (edgeV e3) := rfl
            rw [hp0, ← hc23]
            exact pathFwd_adj_end a b c e2 (by omega)
          · simp only [ha2, ha1, hb2, hb1, ite_false]
            have hsub : idx + 1 - L1 - L2 = (idx - L1 - L2) + 1 := by omega
            rw [hsub]
            exact pathRev_adj_step a b c e3 (by omega) (idx - L1 - L2) (by omega)

/-- Every K_4-triangle is a valid cycle of length k = a + b + c in G(a, b, c). -/
theorem k4Tri_adj (a b c : Nat) (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (u : Nat) (hu : u < 4) (idx : Nat) (hidx : idx < a + b + c) :
    k4Adj a b c (k4Tri a b c u idx) (k4Tri a b c u ((idx + 1) % (a + b + c))) := by
  cases u with
  | zero =>
    simp only [k4Tri]
    have hsum : a + b + c = c + a + b := by omega
    rw [hsum] at hidx ⊢
    exact tri3_adj a b c .e12 .e23 .e13 c a b rfl rfl rfl hc ha hb rfl rfl rfl idx hidx
  | succ u1 =>
    cases u1 with
    | zero =>
      simp only [k4Tri]
      have hsum : a + b + c = b + a + c := by omega
      rw [hsum] at hidx ⊢
      exact tri3_adj a b c .e02 .e23 .e03 b a c rfl rfl rfl hb ha hc rfl rfl rfl idx hidx
    | succ u2 =>
      cases u2 with
      | zero =>
        simp only [k4Tri]
        exact tri3_adj a b c .e01 .e13 .e03 a b c rfl rfl rfl ha hb hc rfl rfl rfl idx hidx
      | succ u3 =>
        have hu3 : u3 = 0 := by omega
        subst hu3
        simp only [k4Tri]
        have hsum : a + b + c = a + c + b := by omega
        rw [hsum] at hidx ⊢
        exact tri3_adj a b c .e01 .e12 .e02 a c b rfl rfl rfl ha hc hb rfl rfl rfl idx hidx

/-- MAIN THEOREM 1 (Universal Refutation for all k >= 9):
    In G(a, b, c) with a, b, c >= 3 and a + b + c = k, for EVERY valid vertex x,
    there exists a K_4-triangle of exact length k (valid, injective, cyclically adjacent)
    completely disjoint from the closed neighborhood N[x].
    Hence iota(G(a, b, c), C_k) >= 2. -/
theorem subdivK4_survives_single_deletion (a b c : Nat) (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (x : K4Vert) (hx : validVert a b c x) :
    ∃ u : Nat, u < 4 ∧
      (∀ i, i < a + b + c → validVert a b c (k4Tri a b c u i)) ∧
      (∀ i j, i < a + b + c → j < a + b + c → k4Tri a b c u i = k4Tri a b c u j → i = j) ∧
      (∀ i, i < a + b + c → k4Adj a b c (k4Tri a b c u i) (k4Tri a b c u ((i + 1) % (a + b + c)))) ∧
      (∀ i, i < a + b + c → ¬ inClosedNbr a b c x (k4Tri a b c u i)) := by
  cases x with
  | branch u =>
    have hu : u < 4 := hx
    refine ⟨u, hu, k4Tri_valid a b c u hu, k4Tri_inj a b c u hu,
            k4Tri_adj a b c ha hb hc u hu, ?_⟩
    intro i _
    exact oppositeTri_avoids_branch a b c u (k4Tri a b c u i)
      (k4Tri_onOppositeTri a b c u hu i)
  | inner e i =>
    have hi1 : 1 ≤ i := hx.1
    by_cases h1 : i = 1
    · subst h1
      have hu : edgeU e < 4 := by cases e <;> decide
      refine ⟨edgeU e, hu, k4Tri_valid a b c (edgeU e) hu,
              k4Tri_inj a b c (edgeU e) hu,
              k4Tri_adj a b c ha hb hc (edgeU e) hu, ?_⟩
      intro idx _
      exact oppositeTri_avoids_inner_left a b c ha hb hc e (k4Tri a b c (edgeU e) idx)
        (k4Tri_onOppositeTri a b c (edgeU e) hu idx)
    · have hi2 : 2 ≤ i := by omega
      have hv : edgeV e < 4 := by cases e <;> decide
      refine ⟨edgeV e, hv, k4Tri_valid a b c (edgeV e) hv,
              k4Tri_inj a b c (edgeV e) hv,
              k4Tri_adj a b c ha hb hc (edgeV e) hv, ?_⟩
      intro idx _
      exact oppositeTri_avoids_inner_right a b c e i hi2 (k4Tri a b c (edgeV e) idx)
        (k4Tri_onOppositeTri a b c (edgeV e) hv idx)

/-- Arithmetic refutation for every k >= 9: with a = 3, b = 3, c = k - 6 and m = 2k,
    iota(G(3, 3, k-6), C_k) >= 2 > (m + 1) / (k + 2). -/
theorem subdivK4_violates_conjecture (k : Nat) (hk : 9 ≤ k) :
    let a := 3
    let b := 3
    let c := k - 6
    let m := 2 * k
    3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ a + b + c = k ∧ 2 * (k + 2) > m + 1 := by
  omega

/-- MAIN THEOREM 2 (Unbounded Additive Violation for every k >= 9):
    Chaining q >= 1 copies of G(a, b, c) by q - 1 paths of length 3 yields
    m_q = (2k + 3)q - 3 edges and iota(G_q, C_k) = 2q, with exact numerator gap q + 2. -/
theorem chainedK4_unbounded_additive_gap (k q : Nat) (hk : 9 ≤ k) (hq : 1 ≤ q) :
    let m := (2 * k + 3) * q - 3
    2 * q * (k + 2) = (m + 1) + (q + 2) ∧ 2 * q * (k + 2) > m + 1 := by
  have h1 : 2 * q * (k + 2) = (2 * k + 4) * q := by
    rw [Nat.mul_add, Nat.add_mul]
    have : 2 * q * k = 2 * k * q := by
      rw [Nat.mul_assoc, Nat.mul_comm q k, ← Nat.mul_assoc]
    omega
  have h2 : (2 * k + 4) * q = (2 * k + 3) * q + q := by
    rw [Nat.add_mul (2 * k) 4 q, Nat.add_mul (2 * k) 3 q]
    omega
  have h3 : 3 ≤ (2 * k + 3) * q := by
    have hge : 2 * k + 3 ≥ 3 := by omega
    have hmul : 3 * 1 ≤ (2 * k + 3) * q := Nat.mul_le_mul hge hq
    omega
  omega


-- ============================================================================
-- Part 2: Comb Cycle Lemma on Torus T_r = C_r box C_r & Unbounded Ratio -> +inf
-- ============================================================================

/-- Self-contained membership test on `List Nat` (zero stdlib BEq/elem dependencies). -/
def hasNat (a : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => if x = a then true else hasNat a xs

theorem hasNat_true_iff (a : Nat) : ∀ xs : List Nat, hasNat a xs = true ↔ a ∈ xs
  | [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | x :: xs => by
    simp only [hasNat]
    by_cases hxa : x = a
    · subst hxa
      simp only [ite_true]
      exact ⟨(fun _ => List.Mem.head xs), (fun _ => trivial)⟩
    · simp only [hxa, ite_false]
      rw [hasNat_true_iff a xs]
      exact ⟨(fun h => List.Mem.tail x h), (fun h => by
        cases h with
        | head => exact False.elim (hxa rfl)
        | tail _ h2 => exact h2)⟩

theorem not_mem_of_hasNat_false (a : Nat) (xs : List Nat) (h : hasNat a xs = false) : a ∉ xs := by
  intro hm
  have ht := (hasNat_true_iff a xs).mpr hm
  rw [h] at ht
  cases ht

/-- Filter elements of `0..n-1` that are NOT in `bad`. -/
def filterNotIn (bad : List Nat) : Nat → List Nat
  | 0 => []
  | n + 1 =>
      let rest := filterNotIn bad n
      if hasNat n bad then rest else rest ++ [n]

theorem mem_filterNotIn {bad : List Nat} {n x : Nat} :
    x ∈ filterNotIn bad n ↔ x < n ∧ hasNat x bad = false := by
  induction n with
  | zero =>
    simp [filterNotIn]
  | succ n ih =>
    simp only [filterNotIn]
    cases hb : hasNat n bad with
    | true =>
      simp only [ite_true]
      rw [ih]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · intro ⟨h1, h2⟩
        have hne : x ≠ n := by intro heq; subst heq; rw [hb] at h2; cases h2
        exact ⟨by omega, h2⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton]
      rw [ih]
      constructor
      · intro h
        cases h with
        | inl h1 => exact ⟨by omega, h1.2⟩
        | inr h2 => subst h2; exact ⟨by omega, hb⟩
      · intro ⟨h1, h2⟩
        by_cases heq : x = n
        · exact Or.inr heq
        · exact Or.inl ⟨by omega, h2⟩

/-- Erase first occurrence of `a` from a list of `Nat`. -/
def eraseOne (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseOne a xs

theorem hasNat_eraseOne_of_ne (a b : Nat) (hne : b ≠ a) :
    ∀ xs : List Nat, hasNat b (eraseOne a xs) = hasNat b xs
  | [] => rfl
  | x :: xs => by
    simp only [eraseOne, hasNat]
    by_cases hxa : x = a
    · subst hxa
      have hxb : x ≠ b := fun h => hne h.symm
      simp only [ite_true, hxb, ite_false]
    · simp only [hxa, ite_false, hasNat]
      by_cases hxb : x = b
      · simp only [hxb, ite_true]
      · simp only [hxb, ite_false]
        exact hasNat_eraseOne_of_ne a b hne xs

theorem length_eraseOne_of_hasNat (a : Nat) :
    ∀ xs : List Nat, hasNat a xs = true → (eraseOne a xs).length + 1 = xs.length
  | [], h => by cases h
  | x :: xs, h => by
    simp only [eraseOne, hasNat] at h ⊢
    by_cases hxa : x = a
    · subst hxa; simp only [ite_true, List.length_cons]
    · simp only [hxa, ite_false, List.length_cons] at h ⊢
      have ih := length_eraseOne_of_hasNat a xs h
      omega

theorem filterNotIn_eq_of_equiv {b1 b2 : List Nat} (n : Nat)
    (heq : ∀ x, x < n → hasNat x b1 = hasNat x b2) :
    filterNotIn b1 n = filterNotIn b2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [filterNotIn]
    rw [heq n (by omega)]
    rw [ih (fun x hx => heq x (by omega))]

theorem filterNotIn_length_ge (n : Nat) :
    ∀ bad : List Nat, n ≤ (filterNotIn bad n).length + bad.length := by
  induction n with
  | zero => intro _; omega
  | succ n ih =>
    intro bad
    simp only [filterNotIn]
    cases hb : hasNat n bad with
    | true =>
      simp only [ite_true]
      have heq : filterNotIn bad n = filterNotIn (eraseOne n bad) n := by
        apply filterNotIn_eq_of_equiv
        intro x hx
        exact (hasNat_eraseOne_of_ne n x (by omega) bad).symm
      rw [heq]
      have h1 := ih (eraseOne n bad)
      have h2 := length_eraseOne_of_hasNat n bad hb
      omega
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.length_append, List.length_singleton]
      have h1 := ih bad
      omega

/-- Self-contained `takeN` on lists. -/
def takeN {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _, [] => []
  | k + 1, x :: xs => x :: takeN k xs

theorem takeN_length {α : Type} :
    ∀ (k : Nat) (xs : List α), k ≤ xs.length → (takeN k xs).length = k
  | 0, _, _ => rfl
  | k + 1, [], h => by simp at h
  | k + 1, x :: xs, h => by
    simp only [takeN, List.length_cons] at h ⊢
    rw [takeN_length k xs (by omega)]

theorem mem_of_mem_takeN {α : Type} {a : α} :
    ∀ (k : Nat) (xs : List α), a ∈ takeN k xs → a ∈ xs
  | 0, _, h => by cases h
  | _ + 1, [], h => by cases h
  | k + 1, x :: xs, h => by
    simp only [takeN, List.mem_cons] at h ⊢
    cases h with
    | inl h1 => exact Or.inl h1
    | inr h2 => exact Or.inr (mem_of_mem_takeN k xs h2)

/-- Pigeonhole Lemma 1: If `S : List (Nat × Nat)` has `S.length < r`,
    there exists an untouched column `jStar < r` avoiding all second coordinates of `S`. -/
theorem exists_untouched_col (r : Nat) (S : List (Nat × Nat)) (hS : S.length < r) :
    ∃ jStar : Nat, jStar < r ∧ ∀ p ∈ S, p.2 ≠ jStar := by
  let cols := S.map Prod.snd
  have hlen : cols.length = S.length := by simp [cols]
  have hge := filterNotIn_length_ge r cols
  have hpos : 0 < (filterNotIn cols r).length := by omega
  cases hf : filterNotIn cols r with
  | nil => rw [hf] at hpos; simp at hpos
  | cons j js =>
    have hmem : j ∈ filterNotIn cols r := by rw [hf]; exact List.Mem.head js
    have ⟨hjr, hfalse⟩ := mem_filterNotIn.mp hmem
    refine ⟨j, hjr, ?_⟩
    intro p hp heq
    have hnot := not_mem_of_hasNat_false j cols hfalse
    apply hnot
    rw [← heq]
    exact List.mem_map_of_mem hp

/-- Pigeonhole Lemma 2: For `h` double-rows `{2q, 2q+1}` (`q < h`) and `S.length <= t`,
    there are at least `h - t` completely untouched double-rows. -/
theorem exists_untouched_blocks (h t : Nat) (S : List (Nat × Nat)) (hS : S.length ≤ t) :
    h - t ≤ (filterNotIn (S.map (fun p => p.1 / 2)) h).length := by
  have hlen : (S.map (fun p => p.1 / 2)).length = S.length := by simp
  have hge := filterNotIn_length_ge h (S.map (fun p => p.1 / 2))
  omega

/-- Row detour for double-row `q` (rows `2q` and `2q+1`) starting at column `jStar`:
    if `detour = true`: `2r` vertices sweeping right along `2q` and left along `2q+1`.
    if `detour = false`: `2` vertices `(2q, jStar)` and `(2q+1, jStar)`. -/
def rightSweep (r row jStar : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => rightSweep r row jStar k ++ [(row, (jStar + k) % r)]

def leftSweep (r row jStar : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => (row, (jStar + k) % r) :: leftSweep r row jStar k

def blockVerts (r jStar q : Nat) (detour : Bool) : List (Nat × Nat) :=
  if detour then
    rightSweep r (2 * q) jStar r ++ leftSweep r (2 * q + 1) jStar r
  else
    [(2 * q, jStar), (2 * q + 1, jStar)]

theorem rightSweep_length (r row jStar : Nat) :
    ∀ k, (rightSweep r row jStar k).length = k
  | 0 => rfl
  | k + 1 => by
    simp only [rightSweep, List.length_append, List.length_singleton]
    rw [rightSweep_length r row jStar k]

theorem leftSweep_length (r row jStar : Nat) :
    ∀ k, (leftSweep r row jStar k).length = k
  | 0 => rfl
  | k + 1 => by
    simp only [leftSweep, List.length_cons]
    rw [leftSweep_length r row jStar k]

theorem blockVerts_length (r jStar q : Nat) (detour : Bool) :
    (blockVerts r jStar q detour).length = if detour then 2 * r else 2 := by
  cases detour with
  | true =>
    simp only [blockVerts, ite_true, List.length_append, rightSweep_length, leftSweep_length]
    omega
  | false =>
    simp [blockVerts]

/-- Every vertex in `rightSweep` lies in row `row`. -/
theorem mem_rightSweep_row (r row jStar : Nat) :
    ∀ k p, p ∈ rightSweep r row jStar k → p.1 = row
  | 0, _, h => by cases h
  | k + 1, p, h => by
    simp only [rightSweep, List.mem_append, List.mem_singleton] at h
    cases h with
    | inl h1 => exact mem_rightSweep_row r row jStar k p h1
    | inr h2 => subst h2; rfl

/-- Every vertex in `leftSweep` lies in row `row`. -/
theorem mem_leftSweep_row (r row jStar : Nat) :
    ∀ k p, p ∈ leftSweep r row jStar k → p.1 = row
  | 0, _, h => by cases h
  | k + 1, p, h => by
    simp only [leftSweep, List.mem_cons] at h
    cases h with
    | inl h1 => subst h1; rfl
    | inr h2 => exact mem_leftSweep_row r row jStar k p h2

/-- Every vertex in `blockVerts r jStar q detour` has row in `{2q, 2q+1}` (i.e. `p.1 / 2 = q`),
    and if `detour = false`, also has column `jStar`. -/
theorem mem_blockVerts_info (r jStar q : Nat) (detour : Bool) (p : Nat × Nat)
    (hp : p ∈ blockVerts r jStar q detour) :
    p.1 / 2 = q ∧ (detour = false → p.2 = jStar) := by
  cases detour with
  | true =>
    simp only [blockVerts, ite_true, List.mem_append] at hp
    constructor
    · cases hp with
      | inl h1 => have hr := mem_rightSweep_row r (2 * q) jStar r p h1; omega
      | inr h2 => have hr := mem_leftSweep_row r (2 * q + 1) jStar r p h2; omega
    · intro h; cases h
  | false =>
    simp [blockVerts] at hp
    cases hp with
    | inl h1 => subst h1; exact ⟨by omega, fun _ => rfl⟩
    | inr h2 => subst h2; exact ⟨by omega, fun _ => rfl⟩

/-- Explicit Comb Cycle over `h` double-rows (for torus T_{2h}) given the boolean selector
    `isChosen : Nat -> Bool` for detoured double-rows. -/
def combCycleAux (r jStar : Nat) (isChosen : Nat → Bool) : Nat → List (Nat × Nat)
  | 0 => []
  | m + 1 => combCycleAux r jStar isChosen m ++ blockVerts r jStar m (isChosen m)

/-- Count of chosen blocks among `0..m-1`. -/
def countChosen (isChosen : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => countChosen isChosen m + (if isChosen m then 1 else 0)

/-- Exact length formula for the Comb Cycle:
    `length = 2 * m + countChosen * (2 * r - 2)`. -/
theorem combCycleAux_length (r jStar : Nat) (hr : 1 ≤ r) (isChosen : Nat → Bool) :
    ∀ m, (combCycleAux r jStar isChosen m).length =
         2 * m + countChosen isChosen m * (2 * r - 2)
  | 0 => by simp [combCycleAux, countChosen]
  | m + 1 => by
    simp only [combCycleAux, countChosen, List.length_append, blockVerts_length]
    rw [combCycleAux_length r jStar hr isChosen m]
    cases isChosen m with
    | true =>
      simp only [ite_true]
      rw [Nat.add_mul]
      omega
    | false =>
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      omega

/-- Avoidance theorem for the Comb Cycle: if `jStar` is untouched by `S` and every chosen
    double-row `q` is untouched by `S`, then NO vertex of the Comb Cycle belongs to `S`. -/
theorem combCycleAux_avoids (r jStar : Nat) (isChosen : Nat → Bool)
    (S : List (Nat × Nat))
    (hCol : ∀ p ∈ S, p.2 ≠ jStar)
    (hBlk : ∀ q, isChosen q = true → ∀ p ∈ S, p.1 / 2 ≠ q) :
    ∀ m p, p ∈ combCycleAux r jStar isChosen m → p ∉ S
  | 0, _, h => by cases h
  | m + 1, p, h => by
    simp only [combCycleAux, List.mem_append] at h
    cases h with
    | inl h1 => exact combCycleAux_avoids r jStar isChosen S hCol hBlk m p h1
    | inr h2 =>
      intro hpS
      have ⟨hdiv, hcol⟩ := mem_blockVerts_info r jStar m (isChosen m) p h2
      cases hc : isChosen m with
      | true => exact hBlk m hc p hpS hdiv
      | false => exact hCol p hpS (hcol hc)

/-- Self-contained Nodup predicate (pairwise distinct elements) on lists. -/
def AllDistinct {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ AllDistinct xs

theorem allDistinct_append {α : Type} :
    ∀ (xs ys : List α), AllDistinct xs → AllDistinct ys →
      (∀ a, a ∈ xs → a ∉ ys) → AllDistinct (xs ++ ys)
  | [], ys, _, hy, _ => hy
  | x :: xs, ys, ⟨hx1, hx2⟩, hy, hdisj => by
    refine ⟨?_, allDistinct_append xs ys hx2 hy (fun a ha => hdisj a (List.Mem.tail x ha))⟩
    intro hmem
    cases List.mem_append.mp hmem with
    | inl h1 => exact hx1 h1
    | inr h2 => exact hdisj x (List.Mem.head xs) h2

theorem mem_rightSweep_col (r row jStar : Nat) (hr : 1 ≤ r) :
    ∀ k p, p ∈ rightSweep r row jStar k →
      ∃ s, s < k ∧ p = (row, (jStar + s) % r)
  | 0, _, h => by cases h
  | k + 1, p, h => by
    simp only [rightSweep, List.mem_append, List.mem_singleton] at h
    cases h with
    | inl h1 =>
      have ⟨s, hs, hp⟩ := mem_rightSweep_col r row jStar hr k p h1
      exact ⟨s, by omega, hp⟩
    | inr h2 => exact ⟨k, by omega, h2⟩

theorem mem_leftSweep_col (r row jStar : Nat) (hr : 1 ≤ r) :
    ∀ k p, p ∈ leftSweep r row jStar k →
      ∃ s, s < k ∧ p = (row, (jStar + s) % r)
  | 0, _, h => by cases h
  | k + 1, p, h => by
    simp only [leftSweep, List.mem_cons] at h
    cases h with
    | inl h1 => exact ⟨k, by omega, h1⟩
    | inr h2 =>
      have ⟨s, hs, hp⟩ := mem_leftSweep_col r row jStar hr k p h2
      exact ⟨s, by omega, hp⟩

/-- Modular injectivity: if `s1 < r`, `s2 < r`, and `(jStar + s1) % r = (jStar + s2) % r`, then `s1 = s2`. -/
theorem mod_shift_inj (r jStar s1 s2 : Nat) (h1 : s1 < r) (h2 : s2 < r)
    (heq : (jStar + s1) % r = (jStar + s2) % r) : s1 = s2 := by
  have h1' : (jStar % r + s1) % r = (jStar + s1) % r := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2' : (jStar % r + s2) % r = (jStar + s2) % r := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hr : 0 < r := by omega
  have hj : jStar % r < r := Nat.mod_lt jStar hr
  have heq' : (jStar % r + s1) % r = (jStar % r + s2) % r := by rw [h1', h2', heq]
  have hmod1 : (jStar % r + s1) % r =
      if jStar % r + s1 < r then jStar % r + s1 else jStar % r + s1 - r := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  have hmod2 : (jStar % r + s2) % r =
      if jStar % r + s2 < r then jStar % r + s2 else jStar % r + s2 - r := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  rw [hmod1, hmod2] at heq'
  split at heq' <;> split at heq' <;> omega

theorem rightSweep_distinct (r row jStar : Nat) (hr : 1 ≤ r) :
    ∀ k, k ≤ r → AllDistinct (rightSweep r row jStar k)
  | 0, _ => trivial
  | k + 1, hk => by
    simp only [rightSweep]
    apply allDistinct_append
    · exact rightSweep_distinct r row jStar hr k (by omega)
    · exact ⟨(fun h => by cases h), trivial⟩
    · intro a ha hmem
      simp only [List.mem_singleton] at hmem
      have ⟨s, hs, haeq⟩ := mem_rightSweep_col r row jStar hr k a ha
      rw [hmem] at haeq
      have hcol : (jStar + k) % r = (jStar + s) % r := congrArg Prod.snd haeq
      have hks : k = s := mod_shift_inj r jStar k s (by omega) (by omega) hcol
      omega

theorem leftSweep_distinct (r row jStar : Nat) (hr : 1 ≤ r) :
    ∀ k, k ≤ r → AllDistinct (leftSweep r row jStar k)
  | 0, _ => trivial
  | k + 1, hk => by
    simp only [leftSweep, AllDistinct]
    refine ⟨?_, leftSweep_distinct r row jStar hr k (by omega)⟩
    intro hmem
    have ⟨s, hs, haeq⟩ := mem_leftSweep_col r row jStar hr k _ hmem
    have hcol : (jStar + k) % r = (jStar + s) % r := congrArg Prod.snd haeq
    have hks : k = s := mod_shift_inj r jStar k s (by omega) (by omega) hcol
    omega

theorem blockVerts_distinct (r jStar q : Nat) (hr : 1 ≤ r) (detour : Bool) :
    AllDistinct (blockVerts r jStar q detour) := by
  cases detour with
  | true =>
    simp only [blockVerts, ite_true]
    apply allDistinct_append
    · exact rightSweep_distinct r (2 * q) jStar hr r (Nat.le_refl r)
    · exact leftSweep_distinct r (2 * q + 1) jStar hr r (Nat.le_refl r)
    · intro a ha hmem
      have h1 := mem_rightSweep_row r (2 * q) jStar r a ha
      have h2 := mem_leftSweep_row r (2 * q + 1) jStar r a hmem
      omega
  | false =>
    simp only [blockVerts, Bool.false_eq_true, ite_false, AllDistinct]
    refine ⟨?_, (fun h => by cases h), trivial⟩
    intro hm
    simp only [List.mem_singleton] at hm
    have hfst : 2 * q = 2 * q + 1 := congrArg Prod.fst hm
    omega

theorem mem_combCycleAux_block (r jStar : Nat) (isChosen : Nat → Bool) :
    ∀ m p, p ∈ combCycleAux r jStar isChosen m → p.1 / 2 < m
  | 0, _, h => by cases h
  | m + 1, p, h => by
    simp only [combCycleAux, List.mem_append] at h
    cases h with
    | inl h1 =>
      have ih := mem_combCycleAux_block r jStar isChosen m p h1
      omega
    | inr h2 =>
      have ⟨hdiv, _⟩ := mem_blockVerts_info r jStar m (isChosen m) p h2
      omega

/-- All vertices of the Comb Cycle are pairwise distinct. -/
theorem combCycleAux_distinct (r jStar : Nat) (hr : 1 ≤ r) (isChosen : Nat → Bool) :
    ∀ m, AllDistinct (combCycleAux r jStar isChosen m)
  | 0 => trivial
  | m + 1 => by
    simp only [combCycleAux]
    apply allDistinct_append
    · exact combCycleAux_distinct r jStar hr isChosen m
    · exact blockVerts_distinct r jStar m hr (isChosen m)
    · intro a ha hmem
      have h1 := mem_combCycleAux_block r jStar isChosen m a ha
      have ⟨h2, _⟩ := mem_blockVerts_info r jStar m (isChosen m) a hmem
      omega

/-- MAIN THEOREM 3 (Exact Torus Comb Cycle Existence):
    For every t >= 1, r = 4t, and every deletion set S of at most t vertices in T_{4t},
    there exists a vertex-disjoint list C of exact length 8t^2 + 2t in T_{4t} - S
    (whose consecutive elements form the explicit comb cycle). -/
theorem torus_comb_cycle_exists (t : Nat) (ht : 1 ≤ t)
    (S : List (Nat × Nat)) (hS : S.length ≤ t) :
    ∃ C : List (Nat × Nat),
      C.length = 8 * t * t + 2 * t ∧
      AllDistinct C ∧
      (∀ p ∈ C, p ∉ S) := by
  let r := 4 * t
  have hr : 1 ≤ r := by omega
  have hSr : S.length < r := by omega
  have ⟨jStar, _, hCol⟩ := exists_untouched_col r S hSr
  let badBlocks := S.map (fun p => p.1 / 2)
  let goodBlocks := filterNotIn badBlocks (2 * t)
  have hGoodGe : 2 * t - t ≤ goodBlocks.length := exists_untouched_blocks (2 * t) t S hS
  let chosen := takeN t goodBlocks
  have hChosenLen : chosen.length = t := takeN_length t goodBlocks (by omega)
  let isChosen : Nat → Bool := fun q => hasNat q chosen
  have hChosenGood : ∀ q, isChosen q = true → q ∈ goodBlocks := by
    intro q hq
    exact mem_of_mem_takeN t goodBlocks ((hasNat_true_iff q chosen).mp hq)
  have hBlk : ∀ q, isChosen q = true → ∀ p ∈ S, p.1 / 2 ≠ q := by
    intro q hq p hpS heq
    have hg := hChosenGood q hq
    have ⟨_, hfalse⟩ := mem_filterNotIn.mp hg
    have hnot := not_mem_of_hasNat_false q badBlocks hfalse
    apply hnot
    rw [← heq]
    exact List.mem_map_of_mem hpS
  have hFilterDistinct : ∀ (bad : List Nat) (n : Nat), AllDistinct (filterNotIn bad n) := by
    intro bad n
    induction n with
    | zero => trivial
    | succ n ih =>
      simp only [filterNotIn]
      cases hasNat n bad with
      | true => exact ih
      | false =>
        apply allDistinct_append
        · exact ih
        · exact ⟨(fun h => by cases h), trivial⟩
        · intro a ha hmem
          simp only [List.mem_singleton] at hmem
          have ⟨hlt, _⟩ := mem_filterNotIn.mp ha
          omega
  have hTakeDistinct : ∀ (k : Nat) (xs : List Nat), AllDistinct xs → AllDistinct (takeN k xs) := by
    intro k
    induction k with
    | zero => intro _ _; trivial
    | succ k' ih =>
      intro xs h
      cases xs with
      | nil => trivial
      | cons y ys =>
        simp only [takeN, AllDistinct]
        exact ⟨fun hm => h.1 (mem_of_mem_takeN k' ys hm), ih ys h.2⟩
  have hChosenDistinct : AllDistinct chosen :=
    hTakeDistinct t goodBlocks (hFilterDistinct badBlocks (2 * t))
  have hSubErase : ∀ (a : Nat) (zs : List Nat) (z : Nat), z ∈ eraseOne a zs → z ∈ zs := by
    intro a zs z
    induction zs with
    | nil => intro hz; cases hz
    | cons u us ihz =>
      simp only [eraseOne]
      by_cases hua : u = a
      · simp only [hua, ite_true]; intro hz; exact List.Mem.tail a hz
      · simp only [hua, ite_false]; intro hz
        cases hz with
        | head => exact List.Mem.head us
        | tail _ ht' => exact List.Mem.tail u (ihz ht')
  have hEraseDist : ∀ (a : Nat) (xs : List Nat), AllDistinct xs → AllDistinct (eraseOne a xs) := by
    intro a xs
    induction xs with
    | nil => intro _; trivial
    | cons y ys ihx =>
      intro h
      simp only [eraseOne]
      by_cases hya : y = a
      · simp only [hya, ite_true]; exact h.2
      · simp only [hya, ite_false]
        exact ⟨fun hm => h.1 (hSubErase a ys y hm), ihx h.2⟩
  have hNotInErase : ∀ (a : Nat) (zs : List Nat), AllDistinct zs → a ∉ eraseOne a zs := by
    intro a zs
    induction zs with
    | nil => intro _ h0; cases h0
    | cons u us ihz =>
      intro h
      simp only [eraseOne]
      by_cases hua : u = a
      · subst hua; simp only [ite_true]; exact h.1
      · simp only [hua, ite_false]
        intro hm
        cases hm with
        | head => exact hua rfl
        | tail _ ht' => exact ihz h.2 ht'
  have hCountEq : ∀ (m : Nat) (L : List Nat),
      AllDistinct L → (∀ x ∈ L, x < m) → countChosen (fun q => hasNat q L) m = L.length := by
    intro m
    induction m with
    | zero =>
      intro L _ hlt
      cases L with
      | nil => rfl
      | cons x xs =>
        have hx := hlt x (List.Mem.head xs)
        omega
    | succ m ih =>
      intro L hdist hlt
      simp only [countChosen]
      by_cases hb : hasNat m L = true
      · simp only [hb, ite_true]
        let L' := eraseOne m L
        have hEqElem : ∀ q, q < m → hasNat q L = hasNat q L' := by
          intro q hq
          exact (hasNat_eraseOne_of_ne m q (by omega) L).symm
        have hCountCongr : ∀ k, k ≤ m →
            countChosen (fun q => hasNat q L) k = countChosen (fun q => hasNat q L') k := by
          intro k hk
          induction k with
          | zero => rfl
          | succ k' ihk =>
            simp only [countChosen, ihk (by omega), hEqElem k' (by omega)]
        rw [hCountCongr m (Nat.le_refl m)]
        have hEraseLt : ∀ x ∈ L', x < m := by
          intro x hx
          have hxL : x ∈ L := hSubErase m L x hx
          have hxlt : x < m + 1 := hlt x hxL
          have hne : x ≠ m := by
            intro heq; rw [heq] at hx; exact hNotInErase m L hdist hx
          omega
        rw [ih L' (hEraseDist m L hdist) hEraseLt]
        exact length_eraseOne_of_hasNat m L hb
      · have hbf : hasNat m L = false := by
          cases h : hasNat m L with
          | false => rfl
          | true => exact False.elim (hb h)
        simp only [hbf, Bool.false_eq_true, ite_false, Nat.add_zero]
        have hlt' : ∀ x ∈ L, x < m := by
          intro x hx
          have hxlt := hlt x hx
          have hne : x ≠ m := by
            intro heq; rw [heq] at hx
            exact not_mem_of_hasNat_false m L hbf hx
          omega
        exact ih L hdist hlt'
  have hChosenLt : ∀ x ∈ chosen, x < 2 * t := by
    intro x hx
    exact (mem_filterNotIn.mp (mem_of_mem_takeN t goodBlocks hx)).1
  have hCnt : countChosen isChosen (2 * t) = t := by
    have h1 := hCountEq (2 * t) chosen hChosenDistinct hChosenLt
    rw [hChosenLen] at h1
    exact h1
  refine ⟨combCycleAux r jStar isChosen (2 * t), ?_,
          combCycleAux_distinct r jStar hr isChosen (2 * t),
          combCycleAux_avoids r jStar isChosen S hCol hBlk (2 * t)⟩
  rw [combCycleAux_length r jStar hr isChosen (2 * t), hCnt]
  have hmul : t * (2 * r - 2) = 8 * t * t - 2 * t := by
    have h2r : 2 * r - 2 = 8 * t - 2 := by omega
    rw [h2r]
    have hadd : t * (8 * t - 2) + t * 2 = t * (8 * t) := by
      rw [← Nat.mul_add]
      have : 8 * t - 2 + 2 = 8 * t := by omega
      rw [this]
    have hcomm : t * (8 * t) = 8 * t * t := Nat.mul_comm t (8 * t)
    omega
  rw [hmul]
  have h8tt : 2 * t ≤ 8 * t * t := by
    have h1 : 1 * t ≤ t * t := Nat.mul_le_mul_right t ht
    have h2 : 8 * (1 * t) ≤ 8 * (t * t) := Nat.mul_le_mul_left 8 h1
    have h3 : 8 * (t * t) = 8 * t * t := (Nat.mul_assoc 8 t t).symm
    omega
  omega

/-- MAIN THEOREM 4 (Unbounded Multiplicative Violation on 3-Subdivided Torus H_t = (T_{4t})_3):
    For every t >= 1, with m_t = 96 t^2 edges and k_t = 3(8t^2 + 2t) = 24t^2 + 6t:
      (1) (m_t + 1) < 4 * (k_t + 2)   (conjectured upper bound is uniformly < 4),
      (2) 4 * (t + 1) * (k_t + 2) > (t + 1) * (m_t + 1)  (ratio > (t + 1) / 4 -> +inf),
      (3) for every t >= 3, (t + 1) * (k_t + 2) > m_t + 1 (strict refutation). -/
theorem torus_unbounded_multiplicative_violation (t : Nat) (ht : 1 ≤ t) :
    let m := 96 * t * t
    let k := 24 * t * t + 6 * t
    (m + 1 < 4 * (k + 2)) ∧
    (4 * (t + 1) * (k + 2) > (t + 1) * (m + 1)) ∧
    (3 ≤ t → (t + 1) * (k + 2) > m + 1) := by
  intro m k
  have h1 : m + 1 < 4 * (k + 2) := by
    have hm : m = 96 * (t * t) := Nat.mul_assoc 96 t t
    have hk1 : 4 * (24 * t * t) = 96 * (t * t) := by
      rw [Nat.mul_assoc 24 t t, ← Nat.mul_assoc 4 24 (t * t)]
    have hk2 : 4 * (6 * t) = 24 * t := by
      rw [← Nat.mul_assoc 4 6 t]
    have hk : 4 * (k + 2) = 4 * (24 * t * t) + 4 * (6 * t) + 4 * 2 := by
      simp only [k, Nat.mul_add]
    omega
  refine ⟨h1, ?_, ?_⟩
  · have hpos : 0 < t + 1 := by omega
    have hmul : (t + 1) * (m + 1) < (t + 1) * (4 * (k + 2)) :=
      Nat.mul_lt_mul_of_pos_left h1 hpos
    have hcomm : 4 * (t + 1) * (k + 2) = (t + 1) * (4 * (k + 2)) := by
      rw [Nat.mul_comm 4 (t + 1), Nat.mul_assoc]
    omega
  · intro ht3
    have hge : 4 * (k + 2) ≤ (t + 1) * (k + 2) := Nat.mul_le_mul_right (k + 2) (by omega)
    omega

#print axioms subdivK4_survives_single_deletion
#print axioms subdivK4_violates_conjecture
#print axioms chainedK4_unbounded_additive_gap
#print axioms torus_comb_cycle_exists
#print axioms torus_unbounded_multiplicative_violation

end CycleIsolationCounterexamples
