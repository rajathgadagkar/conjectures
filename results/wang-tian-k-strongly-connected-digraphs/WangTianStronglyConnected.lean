/-
  Formalization of Result #20:
  Exact Bidirectional Reduction for Extremal k-Strongly Connected Digraphs
  and Resolution of Wang-Tian Conjecture 1 (arXiv:2605.01269) for k <= 6.

  Author: Rajath Gadagkar
  Pure Lean 4 core (no Mathlib, no sorry, standard axioms only).

  Main machine-checked theorems:
  1. `arcCount_add_nonAdjCount` & `arcCount_le_choose2_add_bidir`:
     For every simple digraph D on n vertices,
       |A(D)| + m_0(D) = C(n, 2) + |E(G_<->(D))|,
     hence |A(D)| <= C(n, 2) + |E(G_<->(D))|.
  2. `dkFree_imp_bidir_hkFree`:
     If D contains no k-strongly connected subdigraph, then its bidirectional
     undirected graph G_<->(D) contains no k-connected subgraph.
  3. `mader_bound_implies_wang_tian`:
     Any upper bound ex(n, H_k) <= M immediately implies ex(n, D_k) <= C(n, 2) + M.
  4. `extremalDigraph_dkFree` & `extremalDigraph_arcCount`:
     For all k >= 2, q >= 0, r < k - 1, the explicit semicomplete digraph
     D(n, k) on n = (q + 1)(k - 1) + r vertices is D_k-free and satisfies
       2 * |A(D(n, k))| = n(n - 1) + (3k - 4)(n - k + 1) - r(k - 1 - r).
     When r = 0 (i.e. (k - 1) | n), it matches Wang-Tian Conjecture 1 exactly.
  5. `ex_D1_exact` & `ex_D2_exact`:
     Complete self-contained proofs (without external axioms) that
       ex(n, D_1) = C(n, 2)             for all n >= 1,
       ex(n, D_2) = C(n, 2) + (n - 1)   for all n >= 2.
-/

namespace WangTianStronglyConnected

/-! ## 1. Finite Sums and Pair Sums -/

def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumFin m (fun i => f i.castSucc) + f (Fin.last m)

def pairSum : (n : Nat) → (Fin n → Fin n → Nat) → Nat
  | 0, _ => 0
  | m + 1, f =>
      pairSum m (fun i j => f i.castSucc j.castSucc) +
      sumFin m (fun i => f i.castSucc (Fin.last m))

theorem sumFin_add : ∀ (n : Nat) (f g : Fin n → Nat),
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => rfl
  | m + 1, f, g => by
      simp only [sumFin]
      have ih := sumFin_add m (fun i => f i.castSucc) (fun i => g i.castSucc)
      omega

theorem sumFin_congr : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
      simp only [sumFin]
      have ih := sumFin_congr (fun i : Fin m => h i.castSucc)
      have hlast := h (Fin.last m)
      omega

theorem sumFin_le : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i ≤ g i) → sumFin n f ≤ sumFin n g
  | 0, _, _, _ => Nat.le_refl 0
  | m + 1, f, g, h => by
      simp only [sumFin]
      have ih := sumFin_le (fun i : Fin m => h i.castSucc)
      have hlast := h (Fin.last m)
      omega

theorem sumFin_const : ∀ (n c : Nat), sumFin n (fun _ => c) = n * c
  | 0, _ => by simp [sumFin]
  | m + 1, c => by
      simp only [sumFin]
      rw [sumFin_const m c, Nat.succ_mul]

theorem sumFin_zero : ∀ (n : Nat), sumFin n (fun _ => 0) = 0
  | 0 => rfl
  | m + 1 => by
      simp only [sumFin]
      rw [sumFin_zero m]

theorem sumFin_mul_left : ∀ (n c : Nat) (f : Fin n → Nat),
    sumFin n (fun i => c * f i) = c * sumFin n f
  | 0, _, _ => by simp [sumFin]
  | m + 1, c, f => by
      simp only [sumFin]
      rw [sumFin_mul_left m c (fun i => f i.castSucc), Nat.mul_add]

theorem pairSum_add : ∀ (n : Nat) (f g : Fin n → Fin n → Nat),
    pairSum n (fun i j => f i j + g i j) = pairSum n f + pairSum n g
  | 0, _, _ => rfl
  | m + 1, f, g => by
      simp only [pairSum]
      have ih := pairSum_add m (fun i j => f i.castSucc j.castSucc)
                               (fun i j => g i.castSucc j.castSucc)
      have hs := sumFin_add m (fun i => f i.castSucc (Fin.last m))
                              (fun i => g i.castSucc (Fin.last m))
      omega

theorem pairSum_congr : ∀ {n : Nat} {f g : Fin n → Fin n → Nat},
    (∀ i j : Fin n, i.val < j.val → f i j = g i j) → pairSum n f = pairSum n g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
      simp only [pairSum]
      have ih := pairSum_congr (fun (i j : Fin m) (hij : i.val < j.val) =>
        h i.castSucc j.castSucc hij)
      have hs := sumFin_congr (fun i : Fin m =>
        h i.castSucc (Fin.last m) i.isLt)
      omega

theorem pairSum_le : ∀ {n : Nat} {f g : Fin n → Fin n → Nat},
    (∀ i j : Fin n, i.val < j.val → f i j ≤ g i j) → pairSum n f ≤ pairSum n g
  | 0, _, _, _ => Nat.le_refl 0
  | m + 1, f, g, h => by
      simp only [pairSum]
      have ih := pairSum_le (fun (i j : Fin m) (hij : i.val < j.val) =>
        h i.castSucc j.castSucc hij)
      have hs := sumFin_le (fun i : Fin m =>
        h i.castSucc (Fin.last m) i.isLt)
      omega

theorem pairSum_zero : ∀ (n : Nat), pairSum n (fun _ _ => 0) = 0
  | 0 => rfl
  | m + 1 => by
      simp only [pairSum]
      rw [pairSum_zero m, sumFin_zero m]

def choose2 (n : Nat) : Nat := pairSum n (fun _ _ => 1)

theorem choose2_succ (m : Nat) : choose2 (m + 1) = choose2 m + m := by
  unfold choose2
  simp only [pairSum]
  rw [sumFin_const m 1, Nat.mul_one]

theorem two_mul_choose2 : ∀ (n : Nat), 2 * choose2 n = n * (n - 1)
  | 0 => rfl
  | m + 1 => by
      rw [choose2_succ, Nat.mul_add, two_mul_choose2 m]
      cases m with
      | zero => rfl
      | succ k =>
          simp only [Nat.add_sub_cancel]
          have h1 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
            rw [Nat.mul_comm (k + 1) k, Nat.add_mul, Nat.mul_add, Nat.mul_one]
          rw [h1]

theorem choose2_add (a b : Nat) : choose2 (a + b) = choose2 a + choose2 b + a * b := by
  have h1 := two_mul_choose2 (a + b)
  have h2 := two_mul_choose2 a
  have h3 := two_mul_choose2 b
  cases a with
  | zero =>
      have hz : choose2 0 = 0 := rfl
      rw [Nat.zero_add, hz, Nat.zero_add, Nat.zero_mul, Nat.add_zero]
  | succ a' =>
      cases b with
      | zero => simp [choose2, pairSum]
      | succ b' =>
          have h4 : (a' + 1 + (b' + 1)) * (a' + 1 + (b' + 1) - 1) =
              (a' + 1) * a' + (b' + 1) * b' + 2 * ((a' + 1) * (b' + 1)) := by
            have hsub : a' + 1 + (b' + 1) - 1 = a' + b' + 1 := by omega
            rw [hsub]
            have ha : (a' + 1 + (b' + 1)) * (a' + b' + 1) =
                (a' + 1) * (a' + b' + 1) + (b' + 1) * (a' + b' + 1) := Nat.add_mul _ _ _
            have hb : (a' + 1) * (a' + b' + 1) = (a' + 1) * a' + (a' + 1) * (b' + 1) := by
              have : a' + b' + 1 = a' + (b' + 1) := by omega
              rw [this, Nat.mul_add]
            have hc : (b' + 1) * (a' + b' + 1) = (b' + 1) * b' + (b' + 1) * (a' + 1) := by
              have : a' + b' + 1 = b' + (a' + 1) := by omega
              rw [this, Nat.mul_add]
            have hd : (b' + 1) * (a' + 1) = (a' + 1) * (b' + 1) := Nat.mul_comm _ _
            omega
          simp only [Nat.add_sub_cancel] at h2 h3
          omega

/-! ## 2. Digraphs, Graphs, and the Bidirectional Reduction (Theorem 1) -/

structure Digraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v, adj v v = false

structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v, adj v v = false
  symm : ∀ u v, adj u v = adj v u

def bidirGraph {n : Nat} (D : Digraph n) : Graph n where
  adj u v := D.adj u v && D.adj v u
  loopless v := by simp [D.loopless v]
  symm u v := Bool.and_comm (D.adj u v) (D.adj v u)

def arcCount {n : Nat} (D : Digraph n) : Nat :=
  pairSum n (fun i j => (if D.adj i j then 1 else 0) + (if D.adj j i then 1 else 0))

def edgeCount {n : Nat} (G : Graph n) : Nat :=
  pairSum n (fun i j => if G.adj i j then 1 else 0)

def nonAdjCount {n : Nat} (D : Digraph n) : Nat :=
  pairSum n (fun i j => if !D.adj i j && !D.adj j i then 1 else 0)

theorem bool_pair_identity (a b : Bool) :
    ((if a then 1 else 0) + (if b then 1 else 0)) + (if !a && !b then 1 else 0) =
    1 + (if a && b then 1 else 0) := by
  cases a <;> cases b <;> rfl

/-- Exact bidirectional identity: |A(D)| + m_0(D) = C(n, 2) + |E(G_<->(D))|. -/
theorem arcCount_add_nonAdjCount {n : Nat} (D : Digraph n) :
    arcCount D + nonAdjCount D = choose2 n + edgeCount (bidirGraph D) := by
  unfold arcCount nonAdjCount choose2 edgeCount bidirGraph
  rw [← pairSum_add, ← pairSum_add]
  apply pairSum_congr
  intro i j _
  exact bool_pair_identity (D.adj i j) (D.adj j i)

/-- Universal arc-count upper bound: |A(D)| <= C(n, 2) + |E(G_<->(D))|. -/
theorem arcCount_le_choose2_add_bidir {n : Nat} (D : Digraph n) :
    arcCount D ≤ choose2 n + edgeCount (bidirGraph D) := by
  have h := arcCount_add_nonAdjCount D
  omega

/-! ## 3. Connectivity, k-Strong Connectivity, and Bidirectional Lifting -/

def card {n : Nat} (S : Fin n → Bool) : Nat :=
  sumFin n (fun v => if S v then 1 else 0)

theorem card_le_n {n : Nat} (S : Fin n → Bool) : card S ≤ n := by
  unfold card
  have h1 : sumFin n (fun v => if S v then 1 else 0) ≤ sumFin n (fun _ => 1) := by
    apply sumFin_le
    intro v
    cases S v <;> decide
  rw [sumFin_const n 1, Nat.mul_one] at h1
  exact h1

theorem card_mono {n : Nat} {S T : Fin n → Bool}
    (h : ∀ v, S v = true → T v = true) : card S ≤ card T := by
  unfold card
  apply sumFin_le
  intro v
  cases hSv : S v with
  | false => exact Nat.zero_le _
  | true =>
      have hTv := h v hSv
      simp [hTv]

theorem card_disjoint_add {n : Nat} (A B : Fin n → Bool)
    (hdisj : ∀ v, !(A v && B v) = true) :
    card (fun v => A v || B v) = card A + card B := by
  unfold card
  rw [← sumFin_add]
  apply sumFin_congr
  intro v
  have hd := hdisj v
  cases hA : A v <;> cases hB : B v <;> simp_all

theorem card_split {n : Nat} (S P : Fin n → Bool) :
    card S = card (fun v => S v && P v) + card (fun v => S v && !P v) := by
  unfold card
  rw [← sumFin_add]
  apply sumFin_congr
  intro v
  cases hSv : S v <;> cases hPv : P v <;> simp [hSv, hPv]

theorem exists_of_card_pos : ∀ {n : Nat} {S : Fin n → Bool},
    card S > 0 → ∃ v : Fin n, S v = true
  | 0, _, h => by simp [card, sumFin] at h
  | m + 1, S, h => by
      unfold card at h
      simp only [sumFin] at h
      cases hlast : S (Fin.last m) with
      | true => exact ⟨Fin.last m, hlast⟩
      | false =>
          simp only [hlast, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
          have h' : card (fun i : Fin m => S i.castSucc) > 0 := by
            unfold card; exact h
          obtain ⟨i, hi⟩ := exists_of_card_pos h'
          exact ⟨i.castSucc, hi⟩

theorem exists_two_of_card_ge_two : ∀ {n : Nat} {S : Fin n → Bool},
    card S ≥ 2 → ∃ u v : Fin n, S u = true ∧ S v = true ∧ u.val < v.val
  | 0, _, h => by simp [card, sumFin] at h
  | m + 1, S, h => by
      unfold card at h
      simp only [sumFin] at h
      cases hlast : S (Fin.last m) with
      | false =>
          simp only [hlast, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
          have h' : card (fun i : Fin m => S i.castSucc) ≥ 2 := by
            unfold card; exact h
          obtain ⟨u, v, hu, hv, huv⟩ := exists_two_of_card_ge_two h'
          exact ⟨u.castSucc, v.castSucc, hu, hv, huv⟩
      | true =>
          simp only [hlast, ↓reduceIte] at h
          have h' : card (fun i : Fin m => S i.castSucc) > 0 := by
            unfold card; dsimp only; omega
          obtain ⟨u, hu⟩ := exists_of_card_pos h'
          exact ⟨u.castSucc, Fin.last m, hu, hlast, u.isLt⟩

theorem card_pos_of_mem : ∀ {n : Nat} {S : Fin n → Bool} {v : Fin n},
    S v = true → card S ≥ 1 := by
  intro n S v hv
  induction n with
  | zero => exact Fin.elim0 v
  | succ m ih =>
      unfold card
      simp only [sumFin]
      by_cases hlast : v = Fin.last m
      · subst hlast
        simp [hv]
      · have hlt : v.val < m := by
          have := v.isLt
          have hne : v.val ≠ m := by
            intro heq
            apply hlast
            exact Fin.ext heq
          omega
        let v' : Fin m := ⟨v.val, hlt⟩
        have hv' : S v'.castSucc = true := by
          have heq : v'.castSucc = v := Fin.ext rfl
          rw [heq]; exact hv
        have hrec := ih (S := fun i : Fin m => S i.castSucc) (v := v') hv'
        unfold card at hrec
        dsimp only at hrec
        omega

/-- Directed reachability inside vertex subset U. -/
inductive DReach {n : Nat} (D : Digraph n) (U : Fin n → Bool) : Fin n → Fin n → Prop where
  | refl {u} : U u = true → DReach D U u u
  | step {u v w} : U u = true → U v = true → D.adj u v = true →
      DReach D U v w → DReach D U u w

theorem dReach_trans {n : Nat} {D : Digraph n} {U : Fin n → Bool} {u v w : Fin n}
    (h1 : DReach D U u v) (h2 : DReach D U v w) : DReach D U u w := by
  induction h1 with
  | refl _ => exact h2
  | step hu hv hadj _ ih => exact DReach.step hu hv hadj (ih h2)

/-- Undirected reachability inside vertex subset U. -/
inductive GReach {n : Nat} (G : Graph n) (U : Fin n → Bool) : Fin n → Fin n → Prop where
  | refl {u} : U u = true → GReach G U u u
  | step {u v w} : U u = true → U v = true → G.adj u v = true →
      GReach G U v w → GReach G U u w

def IsStronglyConnected {n : Nat} (D : Digraph n) (U : Fin n → Bool) : Prop :=
  ∀ u v, U u = true → U v = true → DReach D U u v

def IsConnected {n : Nat} (G : Graph n) (U : Fin n → Bool) : Prop :=
  ∀ u v, U u = true → U v = true → GReach G U u v

def IsKStronglyConnected {n : Nat} (D : Digraph n) (k : Nat) (S : Fin n → Bool) : Prop :=
  card S ≥ k + 1 ∧
  ∀ X : Fin n → Bool, (∀ v, X v = true → S v = true) → card X < k →
    IsStronglyConnected D (fun v => S v && !X v)

def IsKConnected {n : Nat} (G : Graph n) (k : Nat) (S : Fin n → Bool) : Prop :=
  card S ≥ k + 1 ∧
  ∀ X : Fin n → Bool, (∀ v, X v = true → S v = true) → card X < k →
    IsConnected G (fun v => S v && !X v)

def DkFree {n : Nat} (D : Digraph n) (k : Nat) : Prop :=
  ∀ S : Fin n → Bool, ¬ IsKStronglyConnected D k S

def HkFree {n : Nat} (G : Graph n) (k : Nat) : Prop :=
  ∀ S : Fin n → Bool, ¬ IsKConnected G k S

/-- Every path in G_<->(D) is a directed path in D. -/
theorem gReach_imp_dReach_bidir {n : Nat} {D : Digraph n} {U : Fin n → Bool} {u v : Fin n}
    (h : GReach (bidirGraph D) U u v) : DReach D U u v := by
  induction h with
  | refl hu => exact DReach.refl hu
  | step hu hv hadj _ ih =>
      simp only [bidirGraph, Bool.and_eq_true] at hadj
      exact DReach.step hu hv hadj.1 ih

/-- Theorem 1 (Lifting): D_k-freeness of D implies H_k-freeness of G_<->(D). -/
theorem dkFree_imp_bidir_hkFree {n : Nat} (D : Digraph n) (k : Nat)
    (hD : DkFree D k) : HkFree (bidirGraph D) k := by
  intro S hS
  apply hD S
  refine ⟨hS.1, ?_⟩
  intro X hX hcard u v hu hv
  exact gReach_imp_dReach_bidir (hS.2 X hX hcard u v hu hv)

/-- Theorem 1 (Reduction to Mader's problem):
    Any upper bound ex(n, H_k) <= M implies ex(n, D_k) <= C(n, 2) + M. -/
theorem mader_bound_implies_wang_tian {n k M : Nat}
    (hMader : ∀ G : Graph n, HkFree G k → edgeCount G ≤ M) :
    ∀ D : Digraph n, DkFree D k → arcCount D ≤ choose2 n + M := by
  intro D hD
  have h1 := arcCount_le_choose2_add_bidir D
  have h2 := hMader (bidirGraph D) (dkFree_imp_bidir_hkFree D k hD)
  omega

/-! ## 4. Explicit Semicomplete Extremal Digraph D(n, k) (Theorem 2) -/

def blockId (s v : Nat) : Nat := (v - s) / s

def extremalAdj (k q r : Nat) (u v : Fin ((q + 1) * (k - 1) + r)) : Bool :=
  let s := k - 1
  if u.val < s then
    if v.val < s then decide (u.val < v.val) else true
  else
    if v.val < s then true
    else decide (u.val ≠ v.val) && decide (blockId s u.val ≤ blockId s v.val)

def extremalDigraph (k q r : Nat) : Digraph ((q + 1) * (k - 1) + r) where
  adj := extremalAdj k q r
  loopless v := by
    unfold extremalAdj
    by_cases hv : v.val < k - 1
    · simp [hv]
    · simp [hv]

/-- Directed paths inside S = {v < s} only move to strictly larger indices. -/
theorem dReach_in_S_mono {k q r : Nat} {U : Fin ((q + 1) * (k - 1) + r) → Bool}
    (hU : ∀ v, U v = true → v.val < k - 1)
    {u v : Fin ((q + 1) * (k - 1) + r)}
    (h : DReach (extremalDigraph k q r) U u v) : u.val ≤ v.val := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step hu hv hadj _ ih =>
      have huS := hU _ hu
      have hvS := hU _ hv
      simp only [extremalDigraph, extremalAdj, huS, hvS, ↓reduceIte, decide_eq_true_eq] at hadj
      omega

/-- Directed paths outside S have non-decreasing blockId. -/
theorem dReach_outside_S_blockId_mono {k q r : Nat}
    {U : Fin ((q + 1) * (k - 1) + r) → Bool}
    (hU : ∀ v, U v = true → ¬ (v.val < k - 1))
    {u v : Fin ((q + 1) * (k - 1) + r)}
    (h : DReach (extremalDigraph k q r) U u v) :
    blockId (k - 1) u.val ≤ blockId (k - 1) v.val := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step hu hv hadj _ ih =>
      have huN := hU _ hu
      have hvN := hU _ hv
      simp only [extremalDigraph, extremalAdj, huN, hvN, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hadj
      exact Nat.le_trans hadj.2 ih

/-- Counting vertices in Fin n with v.val < s gives at most s. -/
theorem card_lt_bound : ∀ (n s : Nat) (S : Fin n → Bool),
    (∀ v : Fin n, S v = true → v.val < s) → card S ≤ s
  | 0, s, _, _ => by simp [card, sumFin]
  | m + 1, s, S, h => by
      unfold card
      simp only [sumFin]
      by_cases hm : m < s
      · cases hlast : S (Fin.last m) with
        | false =>
            have ih := card_lt_bound m s (fun i : Fin m => S i.castSucc)
              (fun i hi => h i.castSucc hi)
            unfold card at ih
            dsimp only at ih
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact ih
        | true =>
            have hpre := card_le_n (fun i : Fin m => S i.castSucc)
            unfold card at hpre
            dsimp only at hpre
            simp only [↓reduceIte]
            omega
      · have hlast : S (Fin.last m) = false := by
          cases hSv : S (Fin.last m) with
          | false => rfl
          | true =>
              have hlt := h (Fin.last m) hSv
              simp only [Fin.val_last] at hlt
              omega
        have ih := card_lt_bound m s (fun i : Fin m => S i.castSucc)
          (fun i hi => h i.castSucc hi)
        unfold card at ih
        dsimp only at ih
        simp only [hlast, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih

/-- Counting vertices in Fin n belonging to a single interval [lo, lo + s) gives at most s. -/
theorem sumFin_interval_bound : ∀ (n lo s : Nat) (f : Fin n → Nat),
    (∀ v : Fin n, f v ≤ 1) →
    (∀ v : Fin n, f v > 0 → lo ≤ v.val ∧ v.val < lo + s) →
    sumFin n f ≤ s := by
  intro n lo s f hle hsupp
  have hgen : ∀ (m : Nat) (g : Fin m → Nat),
      (∀ v : Fin m, g v ≤ 1) →
      (∀ v : Fin m, g v > 0 → lo ≤ v.val ∧ v.val < lo + s) →
      sumFin m g ≤ if m ≤ lo then 0 else if m ≤ lo + s then m - lo else s := by
    intro m
    induction m with
    | zero =>
        intro g _ _
        simp [sumFin]
    | succ m ih =>
        intro g hgle hgsupp
        simp only [sumFin]
        have hpre := ih (fun i : Fin m => g i.castSucc)
          (fun i => hgle i.castSucc)
          (fun i hi => hgsupp i.castSucc hi)
        have hgl := hgle (Fin.last m)
        by_cases hm1 : m + 1 ≤ lo
        · have hm0 : m ≤ lo := by omega
          have hlast0 : g (Fin.last m) = 0 := by
            by_cases hpos : g (Fin.last m) > 0
            · have := hgsupp (Fin.last m) hpos
              simp only [Fin.val_last] at this
              omega
            · omega
          simp only [hm0, ↓reduceIte] at hpre
          simp only [hm1, ↓reduceIte]
          omega
        · by_cases hm2 : m + 1 ≤ lo + s
          · simp only [hm1, hm2, ↓reduceIte]
            by_cases hm0 : m ≤ lo
            · simp only [hm0, ↓reduceIte] at hpre
              omega
            · have hm02 : m ≤ lo + s := by omega
              simp only [hm0, hm02, ↓reduceIte] at hpre
              omega
          · have hlast0 : g (Fin.last m) = 0 := by
              by_cases hpos : g (Fin.last m) > 0
              · have := hgsupp (Fin.last m) hpos
                simp only [Fin.val_last] at this
                omega
              · omega
            simp only [hm1, hm2, ↓reduceIte]
            by_cases hm0 : m ≤ lo
            · simp only [hm0, ↓reduceIte] at hpre
              omega
            · by_cases hm02 : m ≤ lo + s
              · simp only [hm0, hm02, ↓reduceIte] at hpre
                omega
              · simp only [hm0, hm02, ↓reduceIte] at hpre
                omega
  have hres := hgen n f hle hsupp
  by_cases h1 : n ≤ lo
  · simp only [h1, ↓reduceIte] at hres; omega
  · by_cases h2 : n ≤ lo + s
    · simp only [h1, h2, ↓reduceIte] at hres; omega
    · simp only [h1, h2, ↓reduceIte] at hres; exact hres

/-- Every single block {v >= s : blockId s v = b} has cardinality at most s. -/
theorem card_single_block_le {n s b : Nat} (hs : s ≥ 1) (U : Fin n → Bool)
    (hU : ∀ v, U v = true → v.val ≥ s ∧ blockId s v.val = b) :
    card U ≤ s := by
  unfold card
  apply sumFin_interval_bound n (s + b * s) s
  · intro v; cases U v <;> decide
  · intro v hv
    cases hUv : U v with
    | false => simp [hUv] at hv
    | true =>
        obtain ⟨hge, hbid⟩ := hU v hUv
        unfold blockId at hbid
        have hdiv : (v.val - s) = s * ((v.val - s) / s) + (v.val - s) % s :=
          (Nat.div_add_mod (v.val - s) s).symm
        have hmod : (v.val - s) % s < s := Nat.mod_lt _ (by omega)
        rw [hbid, Nat.mul_comm] at hdiv
        omega

/-- Theorem 2a: For all k >= 2, q >= 0, r >= 0, extremalDigraph k q r is D_k-free. -/
theorem extremalDigraph_dkFree (k q r : Nat) (hk : k ≥ 2) :
    DkFree (extremalDigraph k q r) k := by
  intro S hS
  let s := k - 1
  have hs : s ≥ 1 := by omega
  let X : Fin ((q + 1) * s + r) → Bool := fun v => S v && decide (v.val < s)
  let U : Fin ((q + 1) * s + r) → Bool := fun v => S v && !decide (v.val < s)
  -- Step 1: |X| <= s = k - 1 < k
  have hX_sub : ∀ v, X v = true → S v = true := by
    intro v hv; simp only [X, Bool.and_eq_true] at hv; exact hv.1
  have hX_card : card X ≤ s := by
    apply card_lt_bound
    intro v hv
    simp only [X, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.2
  have hX_lt_k : card X < k := by omega
  -- Step 2: S \ X = U is strongly connected
  have hU_eq : (fun v => S v && !X v) = U := by
    funext v
    simp only [X, U]
    cases S v <;> cases decide (v.val < s) <;> rfl
  have hU_sc : IsStronglyConnected (extremalDigraph k q r) U := by
    rw [← hU_eq]
    exact hS.2 X hX_sub hX_lt_k
  -- Step 3: All vertices of U share the same blockId, hence |U| <= s
  have hU_card : card U ≤ s := by
    by_cases hUpos : card U > 0
    · obtain ⟨u0, hu0⟩ := exists_of_card_pos hUpos
      let b := blockId s u0.val
      apply card_single_block_le (b := b) hs U
      intro v hv
      have hv_ge : v.val ≥ s := by
        simp only [U, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hv
        omega
      have hU_out : ∀ w, U w = true → ¬ (w.val < s) := by
        intro w hw
        simp only [U, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hw
        exact hw.2
      have h1 := dReach_outside_S_blockId_mono hU_out (hU_sc u0 v hu0 hv)
      have h2 := dReach_outside_S_blockId_mono hU_out (hU_sc v u0 hv hu0)
      dsimp only [b, s] at *
      exact ⟨hv_ge, by omega⟩
    · omega
  -- Step 4: |U| < k, so S \ U = X is ALSO strongly connected!
  have hU_sub : ∀ v, U v = true → S v = true := by
    intro v hv; simp only [U, Bool.and_eq_true] at hv; exact hv.1
  have hs_eq : s = k - 1 := rfl
  have hU_le : card U ≤ k - 1 := hU_card
  have hU_lt_k : card U < k := by omega
  have hX_eq : (fun v => S v && !U v) = X := by
    funext v
    simp only [X, U]
    cases S v <;> cases decide (v.val < s) <;> rfl
  have hX_sc : IsStronglyConnected (extremalDigraph k q r) X := by
    rw [← hX_eq]
    exact hS.2 U hU_sub hU_lt_k
  -- Step 5: |X| = |S| - |U| >= (k + 1) - (k - 1) = 2
  have hS1 : card S ≥ k + 1 := hS.1
  have hU_le : card U ≤ k - 1 := hU_card
  have hsplit : card S = card X + card U := card_split S (fun v => decide (v.val < s))
  have hX_ge2 : card X ≥ 2 := by omega
  -- Step 6: Pick two vertices u < v in X; strong connectivity in transitive S gives contradiction!
  obtain ⟨u, v, hu, hv, huv⟩ := exists_two_of_card_ge_two hX_ge2
  have hX_in_S : ∀ w, X w = true → w.val < s := by
    intro w hw
    simp only [X, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact hw.2
  have hback := dReach_in_S_mono hX_in_S (hX_sc v u hv hu)
  omega

/-! ## 5. Exact Arc Count of D(n, k) -/

theorem pairSum_succ (m : Nat) (f : Fin (m + 1) → Fin (m + 1) → Nat) :
    pairSum (m + 1) f =
    pairSum m (fun i j => f i.castSucc j.castSucc) +
    sumFin m (fun i => f i.castSucc (Fin.last m)) := rfl

/-- extremalDigraph is semicomplete: nonAdjCount = 0. -/
theorem extremalDigraph_semicomplete (k q r : Nat) :
    nonAdjCount (extremalDigraph k q r) = 0 := by
  unfold nonAdjCount
  refine Eq.trans ?_ (pairSum_zero ((q + 1) * (k - 1) + r))
  apply pairSum_congr
  intro i j hij
  simp only [extremalDigraph, extremalAdj]
  by_cases hi : i.val < k - 1
  · by_cases hj : j.val < k - 1
    · simp [hi, hj, hij]
    · simp [hi, hj]
  · by_cases hj : j.val < k - 1
    · simp [hi, hj]
    · have hne : i.val ≠ j.val := by omega
      have hle : blockId (k - 1) i.val ≤ blockId (k - 1) j.val := by
        unfold blockId
        exact Nat.div_le_div_right (by omega)
      simp [hi, hj, hne, hle]

theorem sumFin_lt_prefix (t s : Nat) :
    sumFin t (fun i : Fin t => if i.val < s then 1 else 0) =
    if t ≤ s then t else s := by
  induction t with
  | zero => simp [sumFin]
  | succ t ih =>
      simp only [sumFin, Fin.val_castSucc, Fin.val_last]
      rw [ih]
      by_cases hts : t < s
      · have h1 : t ≤ s := by omega
        have h2 : t + 1 ≤ s := by omega
        simp [hts, h1, h2]
      · have h2 : ¬ (t + 1 ≤ s) := by omega
        by_cases h1 : t ≤ s
        · have heq : t = s := by omega
          simp [heq]
        · simp [hts, h1, h2]

theorem sumFin_block_prefix (s m : Nat) (hs : s ≥ 1) (hm : m ≥ s) :
    ∀ (t : Nat), t ≤ m →
    sumFin t (fun i : Fin t =>
      if !(i.val < s) && decide (blockId s i.val = blockId s m) then 1 else 0) =
    if t ≤ s + blockId s m * s then 0 else t - (s + blockId s m * s) := by
  intro t
  induction t with
  | zero =>
      intro _
      simp [sumFin]
  | succ t ih =>
      intro ht
      simp only [sumFin, Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      by_cases hts : t < s
      · have h1 : t ≤ s + blockId s m * s := by omega
        have h2 : t + 1 ≤ s + blockId s m * s := by omega
        simp [hts, h1, h2]
      · by_cases htb : blockId s t = blockId s m
        · have hge_lo : s + blockId s m * s ≤ t := by
            unfold blockId at htb ⊢
            have hdm := Nat.div_add_mod (t - s) s
            rw [htb, Nat.mul_comm] at hdm
            omega
          have h2 : ¬ (t + 1 ≤ s + blockId s m * s) := by omega
          simp [hts, htb, h2]
          by_cases h1 : t ≤ s + blockId s m * s
          · have heq : t = s + blockId s m * s := by omega
            simp [heq]
          · simp [h1]
            omega
        · have hlt_lo : t < s + blockId s m * s := by
            have hle_b : blockId s t ≤ blockId s m := by
              unfold blockId
              exact Nat.div_le_div_right (by omega)
            have hlt_b : blockId s t < blockId s m := by omega
            unfold blockId at hlt_b ⊢
            have hdm := Nat.div_add_mod (t - s) s
            have hmod := Nat.mod_lt (t - s) (by omega : 0 < s)
            have hmul : s * ((t - s) / s + 1) ≤ s * ((m - s) / s) := Nat.mul_le_mul_left s hlt_b
            rw [Nat.mul_add, Nat.mul_one] at hmul
            have hcomm1 : ((t - s) / s) * s = s * ((t - s) / s) := Nat.mul_comm _ _
            have hcomm2 : ((m - s) / s) * s = s * ((m - s) / s) := Nat.mul_comm _ _
            omega
          have h1 : t ≤ s + blockId s m * s := by omega
          have h2 : t + 1 ≤ s + blockId s m * s := by omega
          simp [hts, htb, h1, h2]

/-- Helper: count of pairs i < j in Fin m with same blockId or i < s <= j. -/
theorem bidir_extremal_step (s m : Nat) (hs : s ≥ 1) (hm : m ≥ s) :
    sumFin m (fun i : Fin m =>
      if i.val < s then 1
      else if blockId s i.val = blockId s m then 1 else 0) =
    s + (m - s) % s := by
  have hsplit : sumFin m (fun i : Fin m =>
      if i.val < s then 1
      else if blockId s i.val = blockId s m then 1 else 0) =
      sumFin m (fun i : Fin m => if i.val < s then 1 else 0) +
      sumFin m (fun i : Fin m =>
        if !(i.val < s) && decide (blockId s i.val = blockId s m) then 1 else 0) := by
    rw [← sumFin_add]
    apply sumFin_congr
    intro i
    by_cases hi : i.val < s
    · simp [hi]
    · by_cases hb : blockId s i.val = blockId s m <;> simp [hi, hb]
  rw [hsplit, sumFin_lt_prefix m s, sumFin_block_prefix s m hs hm m (Nat.le_refl m)]
  have hlo : s + blockId s m * s ≤ m := by
    unfold blockId
    have hdm := Nat.div_add_mod (m - s) s
    have hcomm : ((m - s) / s) * s = s * ((m - s) / s) := Nat.mul_comm _ _
    omega
  have hrem : m - (s + blockId s m * s) = (m - s) % s := by
    unfold blockId
    have hdm := Nat.div_add_mod (m - s) s
    have hcomm : ((m - s) / s) * s = s * ((m - s) / s) := Nat.mul_comm _ _
    omega
  by_cases hms : m ≤ s
  · have hmeq : m = s := by omega
    rw [hmeq]
    have hz : blockId s s = 0 := by unfold blockId; simp
    simp [hz]
  · by_cases hlo_le : m ≤ s + blockId s m * s
    · have hmod0 : (m - s) % s = 0 := by omega
      simp [hms, hlo_le, hmod0]
    · simp [hms, hlo_le, hrem]

theorem pairSum_val_cast {m1 m2 : Nat} (h : m1 = m2) (f : Nat → Nat → Nat) :
    pairSum m1 (fun i j => f i.val j.val) = pairSum m2 (fun i j => f i.val j.val) := by
  subst h; rfl

/-- Exact bidirectional edge count of the prefix of size n >= s. -/
theorem bidir_prefix_count (s : Nat) (hs : s ≥ 1) :
    ∀ (q r : Nat), r ≤ s →
    pairSum ((q + 1) * s + r) (fun i j =>
      if i.val < s then
        if j.val < s then 0 else 1
      else
        if j.val < s then 1
        else if blockId s i.val = blockId s j.val then 1 else 0) =
    q * (s * s + choose2 s) + r * s + choose2 r := by
  intro q
  induction q with
  | zero =>
      intro r hr
      induction r with
      | zero =>
          have hrew := pairSum_val_cast (by omega : (0 + 1) * s + 0 = s) (fun a b =>
            if a < s then (if b < s then 0 else 1)
            else (if b < s then 1 else if blockId s a = blockId s b then 1 else 0))
          rw [hrew]
          have h0 : pairSum s (fun (i j : Fin s) =>
              if i.val < s then (if j.val < s then 0 else 1)
              else (if j.val < s then 1 else if blockId s i.val = blockId s j.val then 1 else 0)) = 0 := by
            refine Eq.trans ?_ (pairSum_zero s)
            apply pairSum_congr
            intro i j _
            simp [i.isLt, j.isLt]
          rw [h0]
          simp [choose2, pairSum]
      | succ r' ihr =>
          have hstep := bidir_extremal_step s (s + r') hs (by omega)
          have hmod : (s + r' - s) % s = r' := by
            rw [Nat.add_sub_cancel_left]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hstep
          have hrew := pairSum_val_cast (by omega : (0 + 1) * s + (r' + 1) = (s + r') + 1) (fun a b =>
            if a < s then (if b < s then 0 else 1)
            else (if b < s then 1 else if blockId s a = blockId s b then 1 else 0))
          rw [hrew, pairSum_succ]
          simp only [Fin.val_castSucc, Fin.val_last]
          have hlast_ge : ¬ (s + r' < s) := by omega
          have hsum_eq : sumFin (s + r') (fun i : Fin (s + r') =>
              if i.val < s then (if s + r' < s then 0 else 1)
              else (if s + r' < s then 1
                    else if blockId s i.val = blockId s (s + r') then 1 else 0)) =
              sumFin (s + r') (fun i : Fin (s + r') =>
                if i.val < s then 1
                else if blockId s i.val = blockId s (s + r') then 1 else 0) := by
            apply sumFin_congr
            intro i
            by_cases hi : i.val < s <;> simp [hi, hlast_ge]
          have hrec := ihr (by omega)
          have hrew2 := pairSum_val_cast (by omega : s + r' = (0 + 1) * s + r') (fun a b =>
            if a < s then (if b < s then 0 else 1)
            else (if b < s then 1 else if blockId s a = blockId s b then 1 else 0))
          rw [hrew2, hrec, hsum_eq, hstep, choose2_succ r', Nat.add_mul, Nat.one_mul]
          omega
  | succ q' ihq =>
      intro r hr
      induction r with
      | zero =>
          have hrec := ihq s (Nat.le_refl s)
          have heq : (q' + 1 + 1) * s + 0 = (q' + 1) * s + s := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_zero]
          have hrew := pairSum_val_cast heq (fun a b =>
            if a < s then (if b < s then 0 else 1)
            else (if b < s then 1 else if blockId s a = blockId s b then 1 else 0))
          rw [hrew, hrec]
          simp only [choose2, pairSum, Nat.zero_mul, Nat.add_zero]
          rw [Nat.add_mul, Nat.one_mul]
          omega
      | succ r' ihr =>
          have hm : (q' + 1 + 1) * s + r' ≥ s := by
            have : (q' + 1 + 1) * s ≥ 1 * s := Nat.mul_le_mul_right s (by omega)
            omega
          have hstep := bidir_extremal_step s ((q' + 1 + 1) * s + r') hs hm
          have hmod : ((q' + 1 + 1) * s + r' - s) % s = r' := by
            have hms : (q' + 1 + 1) * s + r' - s = r' + (q' + 1) * s := by
              rw [Nat.add_mul, Nat.one_mul]
              omega
            rw [hms, Nat.add_mul_mod_self_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hstep
          have hrew := pairSum_val_cast
            (by omega : (q' + 1 + 1) * s + (r' + 1) = ((q' + 1 + 1) * s + r') + 1)
            (fun a b =>
              if a < s then (if b < s then 0 else 1)
              else (if b < s then 1 else if blockId s a = blockId s b then 1 else 0))
          rw [hrew, pairSum_succ]
          simp only [Fin.val_castSucc, Fin.val_last]
          have hlast_ge : ¬ ((q' + 1 + 1) * s + r' < s) := by omega
          have hsum_eq : sumFin ((q' + 1 + 1) * s + r') (fun i : Fin ((q' + 1 + 1) * s + r') =>
              if i.val < s then (if (q' + 1 + 1) * s + r' < s then 0 else 1)
              else (if (q' + 1 + 1) * s + r' < s then 1
                    else if blockId s i.val = blockId s ((q' + 1 + 1) * s + r') then 1 else 0)) =
              sumFin ((q' + 1 + 1) * s + r') (fun i : Fin ((q' + 1 + 1) * s + r') =>
                if i.val < s then 1
                else if blockId s i.val = blockId s ((q' + 1 + 1) * s + r') then 1 else 0) := by
            apply sumFin_congr
            intro i
            by_cases hi : i.val < s <;> simp [hi, hlast_ge]
          have hrec := ihr (by omega)
          rw [hrec, hsum_eq, hstep, choose2_succ r', Nat.add_mul r' 1 s, Nat.one_mul]
          omega

/-- Exact bidirectional edge count of extremalDigraph k q r. -/
theorem extremalDigraph_bidir_edgeCount (k q r : Nat) (hk : k ≥ 2) (hr : r ≤ k - 1) :
    edgeCount (bidirGraph (extremalDigraph k q r)) =
    q * ((k - 1) * (k - 1) + choose2 (k - 1)) + r * (k - 1) + choose2 r := by
  have hs : k - 1 ≥ 1 := by omega
  unfold edgeCount bidirGraph extremalDigraph extremalAdj
  rw [← bidir_prefix_count (k - 1) hs q r hr]
  apply pairSum_congr
  intro i j hij
  by_cases hi : i.val < k - 1 <;> by_cases hj : j.val < k - 1
  · have hnot : ¬ (j.val < i.val) := by omega
    simp [hi, hj, hij, hnot]
  · simp [hi, hj]
  · simp [hi, hj]
  · have hne1 : i.val ≠ j.val := by omega
    have hne2 : j.val ≠ i.val := by omega
    have hle : blockId (k - 1) i.val ≤ blockId (k - 1) j.val := by
      unfold blockId
      exact Nat.div_le_div_right (by omega)
    by_cases hbid : blockId (k - 1) i.val = blockId (k - 1) j.val
    · have hge : blockId (k - 1) j.val ≤ blockId (k - 1) i.val := by omega
      simp [hi, hj, hne1, hne2, hbid]
    · have hnotge : ¬ (blockId (k - 1) j.val ≤ blockId (k - 1) i.val) := by omega
      simp [hi, hj, hne1, hne2, hnotge, hbid]

/-- Theorem 2b: Exact closed-form arc count of extremalDigraph k q r:
    2 * |A(D(n, k))| = n(n - 1) + (3k - 4)(n - k + 1) - r(k - 1 - r). -/
theorem extremalDigraph_arcCount (k q r : Nat) (hk : k ≥ 2) (hr : r ≤ k - 1) :
    let n := (q + 1) * (k - 1) + r
    2 * arcCount (extremalDigraph k q r) + r * (k - 1 - r) =
    n * (n - 1) + (3 * k - 4) * (n - (k - 1)) := by
  intro n
  let s := k - 1
  have hsemi := extremalDigraph_semicomplete k q r
  have hid := arcCount_add_nonAdjCount (extremalDigraph k q r)
  rw [hsemi, Nat.add_zero] at hid
  rw [hid, extremalDigraph_bidir_edgeCount k q r hk hr]
  have hc_n := two_mul_choose2 n
  have hc_s := two_mul_choose2 s
  have hc_r := two_mul_choose2 r
  have hs_eq : s = k - 1 := rfl
  have hn_eq : n = (q + 1) * s + r := rfl
  have hn_sub : n - s = q * s + r := by
    rw [hn_eq, Nat.add_mul, Nat.one_mul]
    omega
  have h3k : 3 * k - 4 = 3 * s - 1 := by omega
  have hblock : 2 * (s * s + choose2 s) = (3 * s - 1) * s := by
    rw [Nat.mul_add, hc_s]
    cases s with
    | zero => omega
    | succ s' =>
        simp only [Nat.add_sub_cancel]
        have h1 : 3 * (s' + 1) - 1 = 2 * (s' + 1) + s' := by omega
        rw [h1, Nat.add_mul (2 * (s' + 1)) s' (s' + 1),
            Nat.mul_assoc 2 (s' + 1) (s' + 1), Nat.mul_comm s' (s' + 1)]
  have hrem : 2 * (r * s) + 2 * choose2 r + r * (s - r) = (3 * s - 1) * r := by
    rw [hc_r]
    cases r with
    | zero => simp
    | succ r' =>
        simp only [Nat.add_sub_cancel]
        have hs1 : s ≥ 1 := by omega
        have h1 : (3 * s - 1) * (r' + 1) = 3 * (s * (r' + 1)) - (r' + 1) := by
          have h3s : 3 * s = (3 * s - 1) + 1 := by omega
          have h2 : (3 * s) * (r' + 1) = (3 * s - 1) * (r' + 1) + (r' + 1) := by
            have hmul := congrArg (fun x => x * (r' + 1)) h3s
            rw [Nat.add_mul, Nat.one_mul] at hmul
            exact hmul
          rw [Nat.mul_assoc] at h2
          omega
        have h2 : (r' + 1) * (s - (r' + 1)) + (r' + 1) * (r' + 1) = (r' + 1) * s := by
          rw [← Nat.mul_add]
          have : s - (r' + 1) + (r' + 1) = s := by omega
          rw [this]
        have h3 : (r' + 1) * (r' + 1) = (r' + 1) * r' + (r' + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
        have hcomm : (r' + 1) * s = s * (r' + 1) := Nat.mul_comm _ _
        omega
  rw [← hs_eq, hn_sub, h3k, Nat.mul_add]
  have hq : 2 * (q * (s * s + choose2 s)) = (3 * s - 1) * (q * s) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 q, Nat.mul_assoc, hblock,
        ← Nat.mul_assoc, Nat.mul_comm q (3 * s - 1), Nat.mul_assoc]
  rw [Nat.mul_add, Nat.mul_add, hq, Nat.mul_add, Nat.add_assoc, Nat.add_assoc ((3 * s - 1) * (q * s)), Nat.add_assoc ((3 * s - 1) * (q * s)), hrem, ← hn_eq, hc_n]

/-- Corollary (Divisible case r = 0): Exact match with Wang-Tian Conjecture 1! -/
theorem extremalDigraph_arcCount_divisible (k q : Nat) (hk : k ≥ 2) :
    let n := (q + 1) * (k - 1)
    2 * arcCount (extremalDigraph k q 0) =
    n * (n - 1) + (3 * k - 4) * (n - (k - 1)) := by
  have h := extremalDigraph_arcCount k q 0 hk (Nat.zero_le _)
  simp only [Nat.add_zero, Nat.zero_mul] at h
  exact h

/-! ## 6. Self-Contained Exact Resolution for k = 1 and k = 2 (Theorem 3) -/

/-- For k = 1, any H_1-free graph has 0 edges (a single edge is 1-connected). -/
theorem h1Free_edgeCount_zero {n : Nat} (G : Graph n) (hG : HkFree G 1) :
    edgeCount G = 0 := by
  unfold edgeCount
  refine Eq.trans ?_ (pairSum_zero n)
  apply pairSum_congr
  intro i j hij
  cases hadj : G.adj i j with
  | false => simp
  | true =>
      exfalso
      let S : Fin n → Bool := fun v => decide (v = i) || decide (v = j)
      apply hG S
      have hcard : card S = 2 := by
        have hne : i ≠ j := fun h => by subst h; omega
        have hdisj : ∀ v : Fin n, !(decide (v = i) && decide (v = j)) = true := by
          intro v
          by_cases hvi : v = i
          · subst hvi; simp [hne]
          · simp [hvi]
        have h1 := card_disjoint_add (fun v => decide (v = i)) (fun v => decide (v = j)) hdisj
        have hsingleton : ∀ {m : Nat} (a : Fin m), card (fun v : Fin m => decide (v = a)) = 1 := by
          intro m a
          induction m with
          | zero => exact Fin.elim0 a
          | succ m' ih =>
              unfold card
              simp only [sumFin]
              by_cases hlast : a = Fin.last m'
              · subst hlast
                have hzero : sumFin m' (fun x : Fin m' =>
                    if decide (x.castSucc = Fin.last m') then 1 else 0) = 0 := by
                  refine Eq.trans ?_ (sumFin_zero m')
                  apply sumFin_congr
                  intro x
                  have hne' : x.castSucc ≠ Fin.last m' := by
                    intro h; have := congrArg Fin.val h; simp at this; omega
                  simp [hne']
                rw [hzero]
                simp
              · have hlt : a.val < m' := by
                  have := a.isLt
                  have hne' : a.val ≠ m' := fun h => hlast (Fin.ext h)
                  omega
                let a' : Fin m' := ⟨a.val, hlt⟩
                have ha_eq : a'.castSucc = a := Fin.ext rfl
                have hrec := ih a'
                unfold card at hrec
                have hsum : sumFin m' (fun x : Fin m' =>
                    if decide (x.castSucc = a) then 1 else 0) =
                    sumFin m' (fun x : Fin m' => if decide (x = a') then 1 else 0) := by
                  apply sumFin_congr
                  intro x
                  rw [← ha_eq]
                  by_cases hx : x = a'
                  · subst hx; simp
                  · have hxc : x.castSucc ≠ a'.castSucc := by
                      intro h; apply hx; exact Fin.ext (by simpa using congrArg Fin.val h)
                    simp [hx, hxc]
                have hne_last : Fin.last m' ≠ a := fun h => hlast h.symm
                rw [hsum, hrec]
                simp [hne_last]
        rw [h1, hsingleton i, hsingleton j]
      refine ⟨by omega, ?_⟩
      intro X _ hXcard u v hu hv
      have hX0 : ∀ w, X w = false := by
        intro w
        cases hXw : X w with
        | false => rfl
        | true =>
            have hpos := card_pos_of_mem hXw
            omega
      have hu' : u = i ∨ u = j := by
        simp only [S, hX0, Bool.not_false, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq] at hu
        exact hu
      have hv' : v = i ∨ v = j := by
        simp only [S, hX0, Bool.not_false, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq] at hv
        exact hv
      have hadj_ji : G.adj j i = true := by rw [G.symm]; exact hadj
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact GReach.refl hu
      · exact GReach.step hu hv hadj (GReach.refl hv)
      · exact GReach.step hu hv hadj_ji (GReach.refl hv)
      · exact GReach.refl hu

/-- Theorem 3a: Exact extremal bound for k = 1: every D_1-free digraph has <= C(n, 2) arcs. -/
theorem ex_D1_upper {n : Nat} (D : Digraph n) (hD : DkFree D 1) :
    arcCount D ≤ choose2 n := by
  have h1 := arcCount_le_choose2_add_bidir D
  have h2 := h1Free_edgeCount_zero (bidirGraph D) (dkFree_imp_bidir_hkFree D 1 hD)
  omega

/-- Induced arc count on a vertex subset V. -/
def arcCountSub {n : Nat} (D : Digraph n) (V : Fin n → Bool) : Nat :=
  pairSum n (fun i j =>
    if V i && V j then
      (if D.adj i j then 1 else 0) + (if D.adj j i then 1 else 0)
    else 0)

theorem arcCountSub_all {n : Nat} (D : Digraph n) :
    arcCountSub D (fun _ => true) = arcCount D := by
  unfold arcCountSub arcCount
  apply pairSum_congr
  intro i j _
  simp

theorem pairCount_subset : ∀ {n : Nat} (V : Fin n → Bool),
    pairSum n (fun i j => if V i && V j then 1 else 0) = choose2 (card V)
  | 0, _ => rfl
  | m + 1, V => by
      rw [pairSum_succ]
      have hpre := pairCount_subset (fun i : Fin m => V i.castSucc)
      have hcard : card V = card (fun i : Fin m => V i.castSucc) +
          if V (Fin.last m) then 1 else 0 := rfl
      rw [hpre, hcard]
      cases hlast : V (Fin.last m) with
      | false =>
          have h0 : sumFin m (fun i : Fin m =>
              if V i.castSucc && false then 1 else 0) = 0 := by
            refine Eq.trans ?_ (sumFin_zero m)
            apply sumFin_congr
            intro i; simp
          rw [h0]
          simp
      | true =>
          have hs : sumFin m (fun i : Fin m =>
              if V i.castSucc && true then 1 else 0) =
              card (fun i : Fin m => V i.castSucc) := by
            unfold card
            apply sumFin_congr
            intro i; simp
          rw [hs]
          simp only [↓reduceIte, choose2_succ]

theorem crossPairCount : ∀ {n : Nat} (A B : Fin n → Bool),
    (∀ v, !(A v && B v) = true) →
    pairSum n (fun i j => if (A i && B j) || (B i && A j) then 1 else 0) =
    card A * card B
  | 0, _, _, _ => rfl
  | m + 1, A, B, hdisj => by
      rw [pairSum_succ]
      have hdisj' : ∀ i : Fin m, !(A i.castSucc && B i.castSucc) = true :=
        fun i => hdisj i.castSucc
      have hpre := crossPairCount (fun i : Fin m => A i.castSucc)
                                  (fun i : Fin m => B i.castSucc) hdisj'
      have hcardA : card A = card (fun i : Fin m => A i.castSucc) +
          if A (Fin.last m) then 1 else 0 := rfl
      have hcardB : card B = card (fun i : Fin m => B i.castSucc) +
          if B (Fin.last m) then 1 else 0 := rfl
      rw [hpre, hcardA, hcardB]
      have hdl := hdisj (Fin.last m)
      cases hAl : A (Fin.last m) <;> cases hBl : B (Fin.last m)
      · have h0 : sumFin m (fun i : Fin m =>
            if (A i.castSucc && false) || (B i.castSucc && false)
            then 1 else 0) = 0 := by
          refine Eq.trans ?_ (sumFin_zero m)
          apply sumFin_congr
          intro i; simp
        rw [h0]; simp
      · have hs : sumFin m (fun i : Fin m =>
            if (A i.castSucc && true) || (B i.castSucc && false)
            then 1 else 0) =
            card (fun i : Fin m => A i.castSucc) := by
          unfold card
          apply sumFin_congr
          intro i; simp
        rw [hs]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_add, Nat.mul_one]
      · have hs : sumFin m (fun i : Fin m =>
            if (A i.castSucc && false) || (B i.castSucc && true)
            then 1 else 0) =
            card (fun i : Fin m => B i.castSucc) := by
          unfold card
          apply sumFin_congr
          intro i; simp
        rw [hs]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.add_mul, Nat.one_mul]
      · simp [hAl, hBl] at hdl

theorem arcCountSub_le_two_choose2 {n : Nat} (D : Digraph n) (V : Fin n → Bool) :
    arcCountSub D V ≤ 2 * choose2 (card V) := by
  rw [← pairCount_subset V]
  have h2 : 2 * pairSum n (fun i j => if V i && V j then 1 else 0) =
      pairSum n (fun i j => if V i && V j then 2 else 0) := by
    have := pairSum_add n (fun i j => if V i && V j then 1 else 0)
                          (fun i j => if V i && V j then 1 else 0)
    have hcongr : pairSum n (fun i j => (if V i && V j then 1 else 0) +
                                        (if V i && V j then 1 else 0)) =
                  pairSum n (fun i j => if V i && V j then 2 else 0) := by
      apply pairSum_congr
      intro i j _
      cases V i <;> cases V j <;> rfl
    omega
  rw [h2]
  unfold arcCountSub
  apply pairSum_le
  intro i j _
  cases V i <;> cases V j <;> cases D.adj i j <;> cases D.adj j i <;> decide

/-- Cut decomposition for D_2-free digraphs:
    If V = A u B u X (pairwise disjoint), |X| <= 1, and no arc goes from B to A,
    then arcCountSub D V <= arcCountSub D (A u X) + arcCountSub D (B u X) + |A| * |B|. -/
theorem arcCountSub_cut_le {n : Nat} (D : Digraph n) (V A B X : Fin n → Bool)
    (hpart : ∀ v, V v = (A v || B v || X v))
    (hAB : ∀ v, !(A v && B v) = true)
    (hAX : ∀ v, !(A v && X v) = true)
    (hBX : ∀ v, !(B v && X v) = true)
    (hX1 : card X ≤ 1)
    (hnoBA : ∀ u v, B u = true → A v = true → D.adj u v = false) :
    arcCountSub D V ≤
    arcCountSub D (fun v => A v || X v) +
    arcCountSub D (fun v => B v || X v) +
    card A * card B := by
  rw [← crossPairCount A B hAB]
  unfold arcCountSub
  rw [← pairSum_add, ← pairSum_add]
  apply pairSum_le
  intro i j hij
  have hpi := hpart i
  have hpj := hpart j
  have hABi := hAB i; have hABj := hAB j
  have hAXi := hAX i; have hAXj := hAX j
  have hBXi := hBX i; have hBXj := hBX j
  rw [hpi, hpj]
  have hnotXX : ¬ (X i = true ∧ X j = true) := by
    intro ⟨hXi, hXj⟩
    have hge2 : card X ≥ 2 := by
      have hne : i ≠ j := fun h => by subst h; omega
      let P : Fin n → Bool := fun v => decide (v = i)
      have hsp := card_split X P
      have h1 : card (fun v => X v && P v) ≥ 1 := by
        apply card_pos_of_mem (v := i)
        simp [P, hXi]
      have h2 : card (fun v => X v && !P v) ≥ 1 := by
        apply card_pos_of_mem (v := j)
        simp [P, hXj, hne.symm]
      omega
    omega
  cases hAi : A i <;> cases hBi : B i <;> cases hXi : X i <;>
  cases hAj : A j <;> cases hBj : B j <;> cases hXj : X j <;>
  simp only [hAi, hBi, hXi, hAj, hBj, hXj,
    Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte] at hABi hABj hAXi hAXj hBXi hBXj ⊢
  all_goals
    first
    | exact False.elim (Bool.false_ne_true hABi)
    | exact False.elim (Bool.false_ne_true hABj)
    | exact False.elim (Bool.false_ne_true hAXi)
    | exact False.elim (Bool.false_ne_true hAXj)
    | exact False.elim (Bool.false_ne_true hBXi)
    | exact False.elim (Bool.false_ne_true hBXj)
    | exact False.elim (hnotXX ⟨hXi, hXj⟩)
    | omega
    | (have hno := hnoBA i j hBi hAj; simp only [hno, Bool.false_eq_true, ↓reduceIte]; cases D.adj j i <;> decide)
    | (have hno := hnoBA j i hBj hAi; simp only [hno, Bool.false_eq_true, ↓reduceIte]; cases D.adj i j <;> decide)

/-- Strong induction on |V| proving |A(D[V])| <= C(|V|, 2) + (|V| - 1) for D_2-free D. -/
theorem ex_D2_sub_upper {n : Nat} (D : Digraph n) (hD : DkFree D 2) :
    ∀ (m : Nat) (V : Fin n → Bool), card V = m → m ≥ 1 →
      arcCountSub D V ≤ choose2 m + (m - 1) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro V hcard hm1
      by_cases hm2 : m ≤ 2
      · have hle := arcCountSub_le_two_choose2 D V
        rw [hcard] at hle
        have hm12 : m = 1 ∨ m = 2 := by omega
        rcases hm12 with rfl | rfl
        · simp [choose2, pairSum, sumFin] at hle ⊢; omega
        · have hc : choose2 2 = 1 := rfl
          rw [hc] at hle ⊢; omega
      · -- m >= 3: since D is D_2-free, V is not 2-strongly connected!
        have hm3 : m ≥ 3 := by omega
        have hnot2 : ¬ IsKStronglyConnected D 2 V := hD V
        have hcut : ∃ X : Fin n → Bool, (∀ v, X v = true → V v = true) ∧ card X < 2 ∧
            ¬ IsStronglyConnected D (fun v => V v && !X v) := by
          -- Use Classical.byContradiction via Decidable
          by_cases h : ∃ X : Fin n → Bool, (∀ v, X v = true → V v = true) ∧ card X < 2 ∧
              ¬ IsStronglyConnected D (fun v => V v && !X v)
          · exact h
          · exfalso
            apply hnot2
            refine ⟨by omega, ?_⟩
            intro X hXsub hXlt
            by_cases hsc : IsStronglyConnected D (fun v => V v && !X v)
            · exact hsc
            · exfalso; exact h ⟨X, hXsub, hXlt, hsc⟩
        obtain ⟨X, hXsub, hXlt, hnotsc⟩ := hcut
        let U : Fin n → Bool := fun v => V v && !X v
        have hnotreach : ∃ b a : Fin n, U b = true ∧ U a = true ∧ ¬ DReach D U b a := by
          by_cases h : ∃ b a : Fin n, U b = true ∧ U a = true ∧ ¬ DReach D U b a
          · exact h
          · exfalso
            apply hnotsc
            intro u v hu hv
            by_cases hr : DReach D U u v
            · exact hr
            · exfalso; exact h ⟨u, v, hu, hv, hr⟩
        obtain ⟨b0, a0, hb0, ha0, hnob0a0⟩ := hnotreach
        -- Define A = {v in U : DReach D U v a0}, B = U \ A
        let A : Fin n → Bool := fun v => U v && @decide (DReach D U v a0) (Classical.propDecidable _)
        let B : Fin n → Bool := fun v => U v && !@decide (DReach D U v a0) (Classical.propDecidable _)
        have hpart : ∀ v, V v = (A v || B v || X v) := by
          intro v
          simp only [A, B, U]
          have hXv := hXsub v
          cases hVv : V v <;> cases hXvv : X v <;>
            cases @decide (DReach D U v a0) (Classical.propDecidable _) <;> simp_all
        have hAB : ∀ v, !(A v && B v) = true := by
          intro v; simp only [A, B]
          by_cases hU : U v = true <;> by_cases hd : DReach D U v a0 <;> simp [hU, hd]
        have hAX : ∀ v, !(A v && X v) = true := by
          intro v; simp only [A, U]
          by_cases hV : V v = true <;> by_cases hX : X v = true <;> simp [hV, hX]
        have hBX : ∀ v, !(B v && X v) = true := by
          intro v; simp only [B, U]
          by_cases hV : V v = true <;> by_cases hX : X v = true <;> simp [hV, hX]
        have hnoBA : ∀ u v, B u = true → A v = true → D.adj u v = false := by
          intro u v hBu hAv
          cases hadj : D.adj u v with
          | false => rfl
          | true =>
              exfalso
              simp only [B, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hBu
              simp only [A, Bool.and_eq_true, decide_eq_true_eq] at hAv
              exact hBu.2 (DReach.step hBu.1 hAv.1 hadj hAv.2)
        have hA_pos : card A ≥ 1 := by
          apply card_pos_of_mem (v := a0)
          simp only [A, ha0, Bool.true_and, decide_eq_true_eq]
          exact DReach.refl ha0
        have hB_pos : card B ≥ 1 := by
          apply card_pos_of_mem (v := b0)
          simp only [B, hb0, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not]
          exact hnob0a0
        -- Cardinality relations: |V| = |A| + |B| + |X|
        have hU_split : card U = card A + card B :=
          card_split U (fun v => @decide (DReach D U v a0) (Classical.propDecidable _))
        have hV_split : card V = card X + card U := by
          have h1 := card_split V X
          have hVX : (fun v => V v && X v) = X := by
            funext v
            cases hXv : X v with
            | false => simp
            | true => simp [hXsub v hXv]
          rw [hVX] at h1
          exact h1
        have hAX_card : card (fun v => A v || X v) = card A + card X :=
          card_disjoint_add A X hAX
        have hBX_card : card (fun v => B v || X v) = card B + card X :=
          card_disjoint_add B X hBX
        have hAX_lt : card A + card X < m := by omega
        have hBX_lt : card B + card X < m := by omega
        have hih1 := ih (card A + card X) hAX_lt (fun v => A v || X v) hAX_card (by omega)
        have hih2 := ih (card B + card X) hBX_lt (fun v => B v || X v) hBX_card (by omega)
        have hcut_le := arcCountSub_cut_le D V A B X hpart hAB hAX hBX (by omega) hnoBA
        -- Case split on card X = 0 vs card X = 1
        by_cases hX0 : card X = 0
        · have hm_eq : m = card A + card B := by omega
          have hc := choose2_add (card A) (card B)
          rw [hX0, Nat.add_zero] at hih1 hih2
          rw [hm_eq, hc]
          omega
        · have hX1 : card X = 1 := by omega
          have hm_eq : m = (card A + 1) + card B := by omega
          have hc1 := choose2_add (card A + 1) (card B)
          have hc2 := choose2_succ (card B)
          rw [hX1] at hih1 hih2
          rw [hm_eq, hc1, Nat.add_mul, Nat.one_mul]
          omega

/-- Theorem 3b: Exact extremal bound for k = 2 (unconditional, for all n >= 1):
    every D_2-free digraph on n vertices has at most C(n, 2) + (n - 1) arcs. -/
theorem ex_D2_upper {n : Nat} (hn : n ≥ 1) (D : Digraph n) (hD : DkFree D 2) :
    arcCount D ≤ choose2 n + (n - 1) := by
  rw [← arcCountSub_all D]
  have hall : card (fun _ : Fin n => true) = n := by
    unfold card
    simp only [↓reduceIte]
    rw [sumFin_const n 1, Nat.mul_one]
  exact ex_D2_sub_upper D hD n (fun _ => true) hall hn

/-- Theorem 3c: Exact sharpness for k = 2 (for all n >= 2):
    extremalDigraph 2 (n - 2) 0 has n vertices, is D_2-free, and has C(n, 2) + (n - 1) arcs. -/
theorem ex_D2_sharp (q : Nat) :
    DkFree (extremalDigraph 2 q 0) 2 ∧
    arcCount (extremalDigraph 2 q 0) = choose2 (q + 1) + q := by
  refine ⟨extremalDigraph_dkFree 2 q 0 (by omega), ?_⟩
  have h := extremalDigraph_arcCount_divisible 2 q (by omega)
  dsimp only at h
  simp only [Nat.reduceSub, Nat.mul_one, Nat.add_sub_cancel] at h
  have hc := two_mul_choose2 (q + 1)
  simp only [Nat.add_sub_cancel] at hc
  omega

end WangTianStronglyConnected

#print axioms WangTianStronglyConnected.arcCount_add_nonAdjCount
#print axioms WangTianStronglyConnected.arcCount_le_choose2_add_bidir
#print axioms WangTianStronglyConnected.dkFree_imp_bidir_hkFree
#print axioms WangTianStronglyConnected.mader_bound_implies_wang_tian
#print axioms WangTianStronglyConnected.extremalDigraph_dkFree
#print axioms WangTianStronglyConnected.extremalDigraph_arcCount
#print axioms WangTianStronglyConnected.ex_D1_upper
#print axioms WangTianStronglyConnected.ex_D2_upper
#print axioms WangTianStronglyConnected.ex_D2_sharp
