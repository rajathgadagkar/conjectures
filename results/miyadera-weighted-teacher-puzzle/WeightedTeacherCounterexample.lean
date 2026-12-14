/-
  WeightedTeacherCounterexample.lean

  Self-contained, zero-Mathlib Lean 4 formalization disproving Conjecture 8.1
  of Ryohei Miyadera, "A habit of a teacher: an exact formula for a weighted
  version and a computer-assisted proof of the original puzzle"
  (arXiv:2612.00079v1, Nov 30, 2026).

  We prove two end-to-end refutations directly from the raw definition of
  admissible true-false sequences (no three equal consecutive entries) and
  weighted correlation sums D_i^w(n):

  1. Theorem 1 (Super-exponential weight w(d) = 2^(d^2)):
     For every m ≥ 2 (n = 3m + 2 ≥ 8), the periodic key
     ε* = (T, T, F, T, T, F, ..., T, T) is the unique admissible key of length
     3m + 2 achieving the maximum surplus d(ε*) = m + 2; every other admissible
     key has surplus ≤ m. Consequently, for every m ≥ 2:
       - D_{3k}^w(3m + 2) < 0 for every 1 ≤ k ≤ m, and
       - D_i^w(3m + 2) > 0 for every 1 ≤ i ≤ 3m + 2 with 3 ∤ i.
     For every m ≥ 3 (n = 3m + 2 ≥ 11), position 6 < n - 2 has D_6^w(n) < 0
     and the unique optimal strategy has m ≥ 3 False entries (not 2).

  2. Theorem 2 (Exponential weight w(d) = 10^d, all n ≥ 16):
     For every integer n ≥ 16 (all three residue classes modulo 3),
       D_6^w(n) < 0,
     so D_i^w(n) is not identically zero and the optimal strategy never equals
     (T, T, F, T, ..., T, F, T, T) for any n ≥ 16.
     Proved via an exact 4×4 integer transfer matrix A = 10·M(10) and an
     explicit A^3-invariant rational polyhedral cone K.
-/

namespace WeightedTeacher

-- ============================================================================
-- Section 1. Core Definitions: Admissible Sequences, Surplus, and D_i^w(n)
-- ============================================================================

/-- Sign of a Boolean answer: `true` = +1 (True), `false` = -1 (False). -/
def sign (b : Bool) : Int := if b then 1 else -1

/-- Surplus d(ε) = ∑_{j=1}^n ε_j of a True/False sequence. -/
def surplus : List Bool → Int
  | [] => 0
  | b :: rest => sign b + surplus rest

/-- Predicate: no three consecutive entries are equal. -/
def noThree : List Bool → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | a :: b :: c :: rest => ¬(a = b ∧ b = c) ∧ noThree (b :: c :: rest)

/-- Run-length automaton states after reading at least one character:
    p1 = (+, 1), p2 = (+, 2), m1 = (-, 1), m2 = (-, 2). -/
inductive State : Type
  | p1 | p2 | m1 | m2
  deriving DecidableEq, Repr

/-- Allowed next characters from a given automaton state. -/
def nextTrans : State → List (Bool × State)
  | .p1 => [(true, .p2), (false, .m1)]
  | .p2 => [(false, .m1)]
  | .m1 => [(true, .p1), (false, .m2)]
  | .m2 => [(true, .p1)]

/-- All valid continuations of length `k` starting after state `st`. -/
def validCont : Nat → State → List (List Bool)
  | 0, _ => [[]]
  | k + 1, st =>
      (nextTrans st).flatMap fun (b, nst) =>
        (validCont k nst).map (b :: ·)

/-- All admissible sequences `A_n` of length `n` (for `n ≥ 1`). -/
def admissibleList : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
      (validCont k .p1).map (true :: ·) ++ (validCont k .m1).map (false :: ·)

/-- 1-indexed entry sign ε_i (0 if out of bounds). -/
def entrySign (i : Nat) (s : List Bool) : Int :=
  match s[i - 1]? with
  | some b => sign b
  | none => 0

/-- Weighted correlation sum D_i^w(n) = ∑_{ε ∈ A_n, d(ε) > 0} ε_i · w(d(ε)). -/
def weightedD (w : Nat → Nat) (n i : Nat) : Int :=
  (admissibleList n).foldl (fun acc s =>
    let d := surplus s
    if 0 < d then acc + entrySign i s * (w d.toNat : Int) else acc) 0

-- ============================================================================
-- Section 2. Helper Lemmas on Lists, Foldl, and Counting
-- ============================================================================

private theorem foldl_add_shift {α : Type} (f : α → Int) (l : List α) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

/-- Clean recursive sum over a list, equal to `foldl (+) 0`. -/
def listSum {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + listSum f xs

private theorem foldl_eq_listSum {α : Type} (f : α → Int) (l : List α) :
    l.foldl (fun acc x => acc + f x) 0 = listSum f l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add, listSum]
    rw [foldl_add_shift, ih]

private theorem weightedD_eq_listSum (w : Nat → Nat) (n i : Nat) :
    weightedD w n i =
      listSum (fun s => if 0 < surplus s then entrySign i s * (w (surplus s).toNat : Int) else 0)
        (admissibleList n) := by
  unfold weightedD
  have hfun : (fun acc s =>
        let d := surplus s
        if 0 < d then acc + entrySign i s * (w d.toNat : Int) else acc) =
      (fun acc s =>
        acc + (if 0 < surplus s then entrySign i s * (w (surplus s).toNat : Int) else 0)) := by
    funext acc s
    dsimp only
    split <;> omega
  rw [hfun, foldl_eq_listSum]

private theorem listSum_append {α : Type} (f : α → Int) (l₁ l₂ : List α) :
    listSum f (l₁ ++ l₂) = listSum f l₁ + listSum f l₂ := by
  induction l₁ with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.cons_append, listSum, ih]
    omega

private theorem listSum_map {α β : Type} (g : α → β) (f : β → Int) (l : List α) :
    listSum f (l.map g) = listSum (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [listSum, ih]

private theorem listSum_abs_le {α : Type} (f : α → Int) (M : Int) (_hM : 0 ≤ M)
    (l : List α) (hf : ∀ x ∈ l, -M ≤ f x ∧ f x ≤ M) :
    -(l.length : Int) * M ≤ listSum f l ∧ listSum f l ≤ (l.length : Int) * M := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    have hx := hf x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    simp only [listSum, List.length_cons, Int.natCast_add, Int.natCast_one]
    have h1 : -((xs.length : Int) + 1) * M = -(xs.length : Int) * M - M := by
      rw [Int.neg_add, Int.add_mul, Int.neg_mul, Int.neg_mul, Int.one_mul]; omega
    have h2 : ((xs.length : Int) + 1) * M = (xs.length : Int) * M + M := by
      rw [Int.add_mul, Int.one_mul]
    omega

private theorem validCont_length_le (k : Nat) (st : State) :
    (validCont k st).length ≤ 2 ^ k := by
  induction k generalizing st with
  | zero => simp [validCont]
  | succ k ih =>
    cases st <;> simp [validCont, nextTrans, Nat.pow_succ]
    · have h1 := ih .p2; have h2 := ih .m1; omega
    · have h1 := ih .m1; omega
    · have h1 := ih .p1; have h2 := ih .m2; omega
    · have h1 := ih .p1; omega

theorem admissibleList_length_le (n : Nat) (hn : 1 ≤ n) :
    (admissibleList n).length ≤ 2 ^ n := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [admissibleList, List.length_append, List.length_map, Nat.pow_succ]
    have h1 := validCont_length_le k .p1
    have h2 := validCont_length_le k .m1
    omega

-- ============================================================================
-- Section 3. Theorem 1: Super-Exponential Weight w(d) = 2^(d^2)
-- ============================================================================

/-- The unique maximum-surplus admissible sequence of length 3m + 2:
    `[T, T]` followed by `m` blocks of `[F, T, T]`. -/
def blockFTT : Nat → List Bool
  | 0 => []
  | m + 1 => false :: true :: true :: blockFTT m

def epsStar (m : Nat) : List Bool :=
  true :: true :: blockFTT m

private theorem surplus_blockFTT (m : Nat) :
    surplus (blockFTT m) = (m : Int) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [blockFTT, surplus, sign, ih]
    omega

theorem surplus_epsStar (m : Nat) :
    surplus (epsStar m) = (m : Int) + 2 := by
  simp [epsStar, surplus, sign, surplus_blockFTT]
  omega

private theorem blockFTT_length (m : Nat) :
    (blockFTT m).length = 3 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [blockFTT, ih]; omega

theorem epsStar_length (m : Nat) :
    (epsStar m).length = 3 * m + 2 := by
  simp [epsStar, blockFTT_length]

/-- Exact entry sign of `epsStar m` at 1-indexed position `i` (`1 ≤ i ≤ 3m + 2`). -/
private theorem blockFTT_getElem (m : Nat) (j : Nat) (hj : j < 3 * m) :
    (blockFTT m)[j]? = some (decide (j % 3 ≠ 0)) := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | j' + 3 =>
      simp only [blockFTT, List.getElem?_cons_succ]
      rw [ih j' (by omega)]
      have : (j' + 3) % 3 = j' % 3 := by omega
      rw [this]

theorem epsStar_entrySign (m i : Nat) (hi1 : 1 ≤ i) (hi2 : i ≤ 3 * m + 2) :
    entrySign i (epsStar m) = if i % 3 = 0 then -1 else 1 := by
  unfold entrySign epsStar
  match i with
  | 0 => omega
  | 1 => simp [sign]
  | 2 => simp [sign]
  | j + 3 =>
    have hidx : j + 3 - 1 = j + 2 := by omega
    rw [hidx]
    simp only [List.getElem?_cons_succ]
    rw [blockFTT_getElem m j (by omega)]
    have hmod : (j + 3) % 3 = j % 3 := by omega
    rw [hmod]
    by_cases h0 : j % 3 = 0
    · simp [h0, sign]
    · simp [h0, sign]

/-- Membership of `blockFTT m` in `validCont (3 * m) .p2`. -/
private theorem count_validCont_mem_blockFTT (m : Nat) :
    blockFTT m ∈ validCont (3 * m) .p2 := by
  induction m with
  | zero => simp [blockFTT, validCont]
  | succ m ih =>
    have h3 : 3 * (m + 1) = (3 * m + 2) + 1 := by omega
    rw [h3]
    simp only [blockFTT, validCont, nextTrans, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_map, List.mem_append]
    exact ⟨true :: true :: blockFTT m,
      Or.inl ⟨true :: blockFTT m, Or.inl ⟨blockFTT m, ih, rfl⟩, rfl⟩, rfl⟩

/-- `epsStar m` is in `admissibleList (3 * m + 2)`. -/
theorem epsStar_mem_admissibleList (m : Nat) :
    epsStar m ∈ admissibleList (3 * m + 2) := by
  have hlen : 3 * m + 2 = (3 * m + 1) + 1 := by omega
  rw [hlen]
  simp only [epsStar, admissibleList, validCont, nextTrans, List.mem_append, List.mem_map,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact Or.inl ⟨true :: blockFTT m, Or.inl ⟨blockFTT m, count_validCont_mem_blockFTT m, rfl⟩, rfl⟩

/-- Parity lemma: every sequence `s` of length `k` has `(surplus s + k) % 2 = 0`. -/
private theorem surplus_parity (s : List Bool) :
    (surplus s + (s.length : Int)) % 2 = 0 := by
  induction s with
  | nil => simp [surplus]
  | cons b rest ih =>
    cases b <;> simp [surplus, sign] <;> omega

/-- Length of every sequence in `validCont k st` is `k`. -/
private theorem validCont_elem_length (k : Nat) (st : State) (s : List Bool)
    (hs : s ∈ validCont k st) : s.length = k := by
  induction k generalizing st s with
  | zero =>
    simp [validCont] at hs
    subst hs; rfl
  | succ k ih =>
    simp only [validCont, List.mem_flatMap, List.mem_map] at hs
    rcases hs with ⟨⟨b, nst⟩, _, t, ht, rfl⟩
    simp [ih nst t ht]

theorem admissibleList_elem_length (n : Nat) (s : List Bool)
    (hs : s ∈ admissibleList n) : s.length = n := by
  cases n with
  | zero => simp [admissibleList] at hs; subst hs; rfl
  | succ k =>
    simp only [admissibleList, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · simp [validCont_elem_length k .p1 t ht]
    · simp [validCont_elem_length k .m1 t ht]

/-- Sharp state-dependent upper bound on `surplus s` for `s ∈ validCont k st`. -/
def maxContSurplus : Nat → State → Int
  | k, .p2 =>
      if k % 3 = 1 then ((k / 3 : Nat) : Int) - 1 else ((k / 3 : Nat) : Int)
  | k, .p1 =>
      if k % 3 = 1 then ((k / 3 : Nat) : Int) + 1 else ((k / 3 : Nat) : Int)
  | k, .m1 =>
      if k % 3 = 0 then ((k / 3 : Nat) : Int)
      else if k % 3 = 1 then ((k / 3 : Nat) : Int) + 1
      else ((k / 3 : Nat) : Int) + 2
  | k, .m2 =>
      if k % 3 = 0 then ((k / 3 : Nat) : Int)
      else if k % 3 = 1 then ((k / 3 : Nat) : Int) + 1
      else ((k / 3 : Nat) : Int) + 2

private theorem validCont_surplus_le (k : Nat) (st : State) (s : List Bool)
    (hs : s ∈ validCont k st) :
    surplus s ≤ maxContSurplus k st := by
  induction k generalizing st s with
  | zero =>
    simp [validCont] at hs; subst hs
    cases st <;> simp [surplus, maxContSurplus]
  | succ k ih =>
    simp only [validCont, List.mem_flatMap, List.mem_map] at hs
    rcases hs with ⟨⟨b, nst⟩, htr, t, ht, rfl⟩
    have hsub := ih nst t ht
    cases st <;> simp [nextTrans] at htr
    · rcases htr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [surplus, sign, maxContSurplus] at hsub ⊢; split at hsub <;> split <;> omega
      · simp [surplus, sign, maxContSurplus] at hsub ⊢; split at hsub <;> split <;> omega
    · rcases htr with ⟨rfl, rfl⟩
      simp [surplus, sign, maxContSurplus] at hsub ⊢; split at hsub <;> split <;> omega
    · rcases htr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [surplus, sign, maxContSurplus] at hsub ⊢; split at hsub <;> split <;> omega
      · simp [surplus, sign, maxContSurplus] at hsub ⊢; split at hsub <;> split <;> omega
    · rcases htr with ⟨rfl, rfl⟩
      simp [surplus, sign, maxContSurplus] at hsub ⊢; split at hsub <;> split <;> omega

/-- Uniqueness of the maximizer for `validCont (3 * m) .p2`. -/
private theorem validCont_p2_unique_max (m : Nat) (s : List Bool)
    (hs : s ∈ validCont (3 * m) .p2) (hsur : (m : Int) ≤ surplus s) :
    s = blockFTT m := by
  induction m generalizing s with
  | zero =>
    simp [validCont] at hs
    exact hs
  | succ m ih =>
    have h3 : 3 * (m + 1) = (3 * m + 2) + 1 := by omega
    rw [h3] at hs
    have hsteps :
        (∃ a, a ∈ validCont (3 * m) .p2 ∧ false :: true :: true :: a = s) ∨
        (∃ a, a ∈ validCont (3 * m) .m1 ∧ false :: true :: false :: a = s) ∨
        (∃ a, a ∈ validCont (3 * m) .p1 ∧ false :: false :: true :: a = s) := by
      simpa [validCont, nextTrans] using hs
    rcases hsteps with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · have hsub : (m : Int) ≤ surplus a := by
        simp [surplus, sign] at hsur
        omega
      have heq := ih a ha hsub
      subst heq; rfl
    · have hbd := validCont_surplus_le (3 * m) .m1 a ha
      have hq : (3 * m) / 3 = m := by omega
      have hr : (3 * m) % 3 = 0 := by omega
      simp [maxContSurplus, hq, hr] at hbd
      simp [surplus, sign] at hsur
      omega
    · have hbd := validCont_surplus_le (3 * m) .p1 a ha
      have hq : (3 * m) / 3 = m := by omega
      have hr : (3 * m) % 3 = 0 := by omega
      simp [maxContSurplus, hq, hr] at hbd
      simp [surplus, sign] at hsur
      omega

/-- Uniqueness of `epsStar m` in `admissibleList (3 * m + 2)`. -/
theorem admissible_max_surplus_unique (m : Nat) (s : List Bool)
    (hs : s ∈ admissibleList (3 * m + 2)) :
    surplus s ≤ (m : Int) + 2 ∧ (surplus s = (m : Int) + 2 → s = epsStar m) := by
  have hlen : 3 * m + 2 = (3 * m + 1) + 1 := by omega
  rw [hlen] at hs
  simp only [admissibleList, List.mem_append, List.mem_map] at hs
  rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · have hstep2 : (∃ t2, t2 ∈ validCont (3 * m) .p2 ∧ true :: t2 = t) ∨
                  (∃ t2, t2 ∈ validCont (3 * m) .m1 ∧ false :: t2 = t) := by
      simpa [validCont, nextTrans] using ht
    rcases hstep2 with ⟨t2, ht2, rfl⟩ | ⟨t2, ht2, rfl⟩
    · have hbd := validCont_surplus_le (3 * m) .p2 t2 ht2
      have hq : (3 * m) / 3 = m := by omega
      have hr : (3 * m) % 3 = 0 := by omega
      simp [maxContSurplus, hq, hr] at hbd
      constructor
      · simp [surplus, sign]; omega
      · intro heq
        have hsub : (m : Int) ≤ surplus t2 := by simp [surplus, sign] at heq; omega
        have ht2eq := validCont_p2_unique_max m t2 ht2 hsub
        subst ht2eq; rfl
    · have hbd := validCont_surplus_le (3 * m) .m1 t2 ht2
      have hq : (3 * m) / 3 = m := by omega
      have hr : (3 * m) % 3 = 0 := by omega
      simp [maxContSurplus, hq, hr] at hbd
      constructor
      · simp [surplus, sign]; omega
      · intro heq; simp [surplus, sign] at heq; omega
  · have hbd := validCont_surplus_le (3 * m + 1) .m1 t ht
    have hq : (3 * m + 1) / 3 = m := by omega
    have hr : (3 * m + 1) % 3 = 1 := by omega
    simp [maxContSurplus, hq, hr] at hbd
    constructor
    · simp [surplus, sign]; omega
    · intro heq; simp [surplus, sign] at heq; omega

/-- Every non-maximizing `s ∈ admissibleList (3 * m + 2)` (`s ≠ epsStar m`) has `surplus s ≤ m`. -/
theorem admissible_nonmax_surplus_le (m : Nat) (s : List Bool)
    (hs : s ∈ admissibleList (3 * m + 2)) (hne : s ≠ epsStar m) :
    surplus s ≤ (m : Int) := by
  have ⟨hle, huniq⟩ := admissible_max_surplus_unique m s hs
  have hlt : surplus s < (m : Int) + 2 := by
    by_cases heq : surplus s = (m : Int) + 2
    · exact absurd (huniq heq) hne
    · omega
  have hpar := surplus_parity s
  have hlen := admissibleList_elem_length (3 * m + 2) s hs
  rw [hlen] at hpar
  omega

private theorem nodup_map_cons (b : Bool) (l : List (List Bool)) (hl : l.Nodup) :
    (l.map (b :: ·)).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hl.2⟩
    rintro ⟨y, hy, hyeq⟩
    cases hyeq
    exact hl.1 hy

/-- No duplicates in `validCont k st`. -/
private theorem validCont_nodup (k : Nat) (st : State) :
    (validCont k st).Nodup := by
  induction k generalizing st with
  | zero => simp [validCont]
  | succ k ih =>
    cases st <;> simp only [validCont, nextTrans, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    · rw [List.nodup_append]
      refine ⟨nodup_map_cons true _ (ih .p2), nodup_map_cons false _ (ih .m1), ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_map] at hx hy
      rcases hx with ⟨_, _, rfl⟩
      rcases hy with ⟨_, _, rfl⟩
      cases hxy
    · exact nodup_map_cons false _ (ih .m1)
    · rw [List.nodup_append]
      refine ⟨nodup_map_cons true _ (ih .p1), nodup_map_cons false _ (ih .m2), ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_map] at hx hy
      rcases hx with ⟨_, _, rfl⟩
      rcases hy with ⟨_, _, rfl⟩
      cases hxy
    · exact nodup_map_cons true _ (ih .p1)

theorem admissibleList_nodup (n : Nat) : (admissibleList n).Nodup := by
  cases n with
  | zero => simp [admissibleList]
  | succ k =>
    simp only [admissibleList]
    rw [List.nodup_append]
    refine ⟨nodup_map_cons true _ (validCont_nodup k .p1),
            nodup_map_cons false _ (validCont_nodup k .m1), ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨_, _, rfl⟩
    rcases hy with ⟨_, _, rfl⟩
    cases hxy

/-- Splitting a `listSum` over a `Nodup` list at a single member `a ∈ l`. -/
private theorem listSum_split_nodup {α : Type} [DecidableEq α] (f : α → Int)
    (l : List α) (hnodup : l.Nodup) (a : α) (ha : a ∈ l) :
    ∃ rest : List α, rest.length + 1 = l.length ∧
      (∀ x ∈ rest, x ∈ l ∧ x ≠ a) ∧
      listSum f l = f a + listSum f rest := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hx_not_in, hxs_nodup⟩
    by_cases hax : a = x
    · subst hax
      refine ⟨xs, by simp, ?_, by simp [listSum]⟩
      intro y hy
      refine ⟨List.mem_cons_of_mem _ hy, ?_⟩
      intro hyx; subst hyx; exact hx_not_in hy
    · have ha_xs : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | h
        · exact absurd rfl hax
        · exact h
      rcases ih hxs_nodup ha_xs with ⟨rest, hlen, hmem, hsum⟩
      refine ⟨x :: rest, by simp [hlen], ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hyr
        · exact ⟨List.mem_cons_self .., Ne.symm hax⟩
        · exact ⟨List.mem_cons_of_mem _ (hmem y hyr).1, (hmem y hyr).2⟩
      · simp only [listSum, hsum]
        omega

/-- The super-exponential weight function `w(d) = 2^(d^2)`. -/
def wSuperExp (d : Nat) : Nat := 2 ^ (d * d)

private theorem wSuperExp_mono {a b : Nat} (h : a ≤ b) :
    wSuperExp a ≤ wSuperExp b := by
  unfold wSuperExp
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul h h)

private theorem wSuperExp_gap (m : Nat) :
    2 ^ (3 * m + 2) * wSuperExp m < wSuperExp (m + 2) := by
  unfold wSuperExp
  rw [← Nat.pow_add]
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  have hsq : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  omega

/-- **Theorem 1 (Super-Exponential Counterexample to Conjecture 8.1):**
    For `w(d) = 2^(d^2)`, every `m ≥ 2` (`n = 3m + 2 ≥ 8`), and every `1 ≤ i ≤ 3m + 2`:
    - if `3 ∣ i`, then `D_i^w(3m + 2) < 0`;
    - if `3 ∤ i`, then `D_i^w(3m + 2) > 0`.
    In particular, for every `m ≥ 3` (`n = 3m + 2 ≥ 11`), `6 < n - 2` has `D_6^w(n) < 0`
    and the unique optimal strategy is periodic `T, T, F, T, T, F, ..., T, T` with `m ≥ 3` False entries. -/
theorem theorem1_superexp_signs (m i : Nat) (hm : 2 ≤ m) (hi1 : 1 ≤ i) (hi2 : i ≤ 3 * m + 2) :
    (i % 3 = 0 → weightedD wSuperExp (3 * m + 2) i < 0) ∧
    (i % 3 ≠ 0 → 0 < weightedD wSuperExp (3 * m + 2) i) := by
  let n := 3 * m + 2
  let f : List Bool → Int := fun s =>
    if 0 < surplus s then entrySign i s * (wSuperExp (surplus s).toNat : Int) else 0
  have hD : weightedD wSuperExp n i = listSum f (admissibleList n) :=
    weightedD_eq_listSum wSuperExp n i
  rcases listSum_split_nodup f (admissibleList n) (admissibleList_nodup n)
      (epsStar m) (epsStar_mem_admissibleList m) with ⟨rest, hlen, hmem, hsplit⟩
  have hstar_sur : surplus (epsStar m) = (m : Int) + 2 := surplus_epsStar m
  have hstar_pos : 0 < surplus (epsStar m) := by omega
  have hstar_toNat : (surplus (epsStar m)).toNat = m + 2 := by omega
  have hstar_val : f (epsStar m) =
      (if i % 3 = 0 then -1 else 1) * (wSuperExp (m + 2) : Int) := by
    simp only [f, hstar_pos, ↓reduceIte, hstar_toNat, epsStar_entrySign m i hi1 hi2]
  have hM : (0 : Int) ≤ (wSuperExp m : Int) := Int.natCast_nonneg _
  have hrest_bd := listSum_abs_le f (wSuperExp m : Int) hM rest (by
    intro s hs
    have ⟨hs_adm, hs_ne⟩ := hmem s hs
    have hsur_le := admissible_nonmax_surplus_le m s hs_adm hs_ne
    simp only [f]
    split
    · next hpos =>
      have htoNat : (surplus s).toNat ≤ m := by omega
      have hw : (wSuperExp (surplus s).toNat : Int) ≤ (wSuperExp m : Int) :=
        Int.ofNat_le.mpr (wSuperExp_mono htoNat)
      have hw0 : (0 : Int) ≤ (wSuperExp (surplus s).toNat : Int) := Int.natCast_nonneg _
      unfold entrySign
      cases s[i - 1]? with
      | none => simp
      | some b =>
        cases b <;> (simp [sign]; try omega)
    · omega)
  have hrest_len : (rest.length : Int) ≤ ((2 ^ n : Nat) : Int) := by
    have h1 : rest.length ≤ 2 ^ n := by
      have h2 := admissibleList_length_le n (by omega)
      omega
    exact Int.ofNat_le.mpr h1
  have hgap : ((2 ^ n : Nat) : Int) * (wSuperExp m : Int) < (wSuperExp (m + 2) : Int) := by
    have hg := Int.ofNat_lt.mpr (wSuperExp_gap m)
    simpa [Int.natCast_mul, n] using hg
  have hrest_lt : (rest.length : Int) * (wSuperExp m : Int) < (wSuperExp (m + 2) : Int) := by
    have h1 : (rest.length : Int) * (wSuperExp m : Int) ≤ ((2 ^ n : Nat) : Int) * (wSuperExp m : Int) :=
      Int.mul_le_mul_of_nonneg_right hrest_len hM
    omega
  have hneg_eq : -(rest.length : Int) * (wSuperExp m : Int) =
      -((rest.length : Int) * (wSuperExp m : Int)) := Int.neg_mul _ _
  rw [hneg_eq] at hrest_bd
  rw [hD, hsplit, hstar_val]
  constructor
  · intro h0
    simp only [h0, ↓reduceIte]
    omega
  · intro hne
    simp only [hne, ↓reduceIte]
    omega

/-- Corollary 1: For `w(d) = 2^(d^2)` and every `m ≥ 3` (`n = 3m + 2 ≥ 11`),
    `6 < n - 2`, `D_6^w(n) < 0`, and `D_1^w(n) > 0`, refuting Conjecture 8.1. -/
theorem corollary1_superexp_refutation (m : Nat) (hm : 3 ≤ m) :
    6 < (3 * m + 2) - 2 ∧
    weightedD wSuperExp (3 * m + 2) 6 < 0 ∧
    0 < weightedD wSuperExp (3 * m + 2) 1 := by
  refine ⟨by omega,
          (theorem1_superexp_signs m 6 (by omega) (by omega) (by omega)).1 (by omega),
          (theorem1_superexp_signs m 1 (by omega) (by omega) (by omega)).2 (by omega)⟩

-- ============================================================================
-- Section 4. Theorem 2: Exponential Weight w(d) = 10^d for EVERY n ≥ 16
-- ============================================================================

/-- Exponential weight `w(d) = 10^d`. -/
def wExp10 (d : Nat) : Nat := 10 ^ d

/-- Scaled transfer matrix `A = 10 · M(10)` acting on 4-tuples `(u0, u1, u2, u3)`. -/
structure Vec4 where
  u0 : Nat
  u1 : Nat
  u2 : Nat
  u3 : Nat
  deriving DecidableEq, Repr

def matA (v : Vec4) : Vec4 :=
  { u0 := 100 * v.u1 + v.u2
    u1 := v.u2
    u2 := 100 * v.u0 + v.u3
    u3 := 100 * v.u0 }

def matA3 (v : Vec4) : Vec4 := matA (matA (matA v))

def vecU : Nat → Vec4
  | 0 => ⟨1, 1, 1, 1⟩
  | k + 1 => matA (vecU k)

/-- Exact signed prefix vector `100 · v6_signed = (20501, 30200, -10502, -203)`. -/
def v6Dot (v : Vec4) : Int :=
  20501 * (v.u0 : Int) + 30200 * (v.u1 : Int) - 10502 * (v.u2 : Int) - 203 * (v.u3 : Int)

/-- The `A^3`-invariant rational polyhedral cone `K`. -/
def InCone (v : Vec4) : Prop :=
  v.u2 ≤ 10 * v.u0 ∧
  25 * v.u0 ≤ 9 * v.u2 ∧
  200 * v.u1 ≤ 17 * v.u2 ∧
  4 * v.u2 ≤ 5 * v.u3 ∧
  v.u3 ≤ v.u2

private theorem matA3_formula (v : Vec4) :
    matA3 v =
      { u0 := 10100 * v.u0 + 10000 * v.u1 + 100 * v.u2 + 100 * v.u3
        u1 := 100 * v.u0 + 10000 * v.u1 + 100 * v.u2
        u2 := 10000 * v.u0 + 10000 * v.u1 + 10100 * v.u2 + 100 * v.u3
        u3 := 10000 * v.u0 + 10000 * v.u2 + 100 * v.u3 } := by
  cases v
  simp only [matA3, matA, Vec4.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Key Lemma 2.1: `A^3` maps the cone `K` into itself, expands `u2` by at least
    `8000 = 20^3`, and every `v ∈ K` satisfies `v6Dot v ≤ -700 * v.u2`. -/
theorem cone_invariance_and_bounds (v : Vec4) (hv : InCone v) :
    InCone (matA3 v) ∧ 8000 * v.u2 ≤ (matA3 v).u2 ∧ v6Dot v ≤ -700 * (v.u2 : Int) := by
  rcases hv with ⟨h0l, h0u, h1u, h3l, h3u⟩
  rw [matA3_formula]
  dsimp only [InCone, v6Dot]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- Three base cases `k = 10, 11, 12` (`n = 16, 17, 18`), checked by exact kernel reduction. -/
private theorem base_k10 : InCone (vecU 10) ∧ 6400 * 20 ^ 10 < 700 * (vecU 10).u2 := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by decide⟩

private theorem base_k11 : InCone (vecU 11) ∧ 6400 * 20 ^ 11 < 700 * (vecU 11).u2 := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by decide⟩

private theorem base_k12 : InCone (vecU 12) ∧ 6400 * 20 ^ 12 < 700 * (vecU 12).u2 := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by decide⟩

private theorem vecU_step3 (m : Nat)
    (hm : InCone (vecU m) ∧ 6400 * 20 ^ m < 700 * (vecU m).u2) :
    InCone (vecU (m + 3)) ∧ 6400 * 20 ^ (m + 3) < 700 * (vecU (m + 3)).u2 := by
  rcases hm with ⟨hcone, hgrow⟩
  have hvec : vecU (m + 3) = matA3 (vecU m) := rfl
  rw [hvec]
  have ⟨hcone', h8000, _⟩ := cone_invariance_and_bounds (vecU m) hcone
  refine ⟨hcone', ?_⟩
  have hpow' : 20 ^ (m + 3) = 20 ^ m * 8000 := by rw [Nat.pow_add]
  rw [hpow']
  have hmul : 6400 * (20 ^ m * 8000) < 8000 * (700 * (vecU m).u2) := by
    have : 6400 * (20 ^ m * 8000) = 8000 * (6400 * 20 ^ m) := by omega
    rw [this]
    exact Nat.mul_lt_mul_of_pos_left hgrow (by decide)
  have hmul2 : 8000 * (700 * (vecU m).u2) ≤ 700 * (matA3 (vecU m)).u2 := by
    have : 8000 * (700 * (vecU m).u2) = 700 * (8000 * (vecU m).u2) := by omega
    rw [this]
    exact Nat.mul_le_mul_left 700 h8000
  omega

private theorem vecU_shift3 (b q : Nat)
    (hb : InCone (vecU b) ∧ 6400 * 20 ^ b < 700 * (vecU b).u2) :
    InCone (vecU (b + 3 * q)) ∧ 6400 * 20 ^ (b + 3 * q) < 700 * (vecU (b + 3 * q)).u2 := by
  induction q with
  | zero => simpa using hb
  | succ q ih =>
    have hstep : b + 3 * (q + 1) = (b + 3 * q) + 3 := by omega
    rw [hstep]
    exact vecU_step3 (b + 3 * q) ih

/-- 3-step induction: for every `k ≥ 10`, `vecU k ∈ K` and `6400 * 20^k < 700 * (vecU k).u2`. -/
theorem vecU_cone_and_growth (k : Nat) (hk : 10 ≤ k) :
    InCone (vecU k) ∧ 6400 * 20 ^ k < 700 * (vecU k).u2 := by
  have hq : (k - 10) % 3 = 0 ∨ (k - 10) % 3 = 1 ∨ (k - 10) % 3 = 2 := by omega
  rcases hq with hr0 | hr1 | hr2
  · have hk_eq : k = 10 + 3 * ((k - 10) / 3) := by omega
    rw [hk_eq]; exact vecU_shift3 10 ((k - 10) / 3) base_k10
  · have hk_eq : k = 11 + 3 * ((k - 10) / 3) := by omega
    rw [hk_eq]; exact vecU_shift3 11 ((k - 10) / 3) base_k11
  · have hk_eq : k = 12 + 3 * ((k - 10) / 3) := by omega
    rw [hk_eq]; exact vecU_shift3 12 ((k - 10) / 3) base_k12

/-- Exact integer-scaled suffix weight `10^(length s + surplus s)`. -/
def stepPow10 (b : Bool) : Nat := if b then 100 else 1

def seqPow10 : List Bool → Nat
  | [] => 1
  | b :: rest => stepPow10 b * seqPow10 rest

private theorem surplus_add_length_nonneg (s : List Bool) :
    0 ≤ (s.length : Int) + surplus s := by
  induction s with
  | nil => simp [surplus]
  | cons b rest ih =>
    cases b <;> simp [surplus, sign] <;> omega

private theorem seqPow10_eq_pow10 (s : List Bool) :
    seqPow10 s = 10 ^ ((s.length : Int) + surplus s).toNat := by
  induction s with
  | nil => simp [seqPow10, surplus]
  | cons b rest ih =>
    have hnn := surplus_add_length_nonneg rest
    cases b
    · have heq : (((rest.length + 1 : Nat) : Int) + (sign false + surplus rest)).toNat =
          ((rest.length : Int) + surplus rest).toNat := by
        have hs : sign false = -1 := rfl
        rw [hs, Int.natCast_add, Int.natCast_one]; omega
      simp only [seqPow10, List.length_cons, surplus, heq]
      have hstep : stepPow10 false = 1 := rfl
      rw [hstep, Nat.one_mul, ih]
    · have heq : (((rest.length + 1 : Nat) : Int) + (sign true + surplus rest)).toNat =
          ((rest.length : Int) + surplus rest).toNat + 2 := by
        have hs : sign true = 1 := rfl
        rw [hs, Int.natCast_add, Int.natCast_one]; omega
      simp only [seqPow10, List.length_cons, surplus, heq]
      have hstep : stepPow10 true = 100 := rfl
      rw [hstep, ih, Nat.pow_add]
      have : (10 : Nat) ^ 2 = 100 := rfl
      rw [this, Nat.mul_comm]

/-- Sum of `seqPow10` over `validCont k st`. -/
def contSum (k : Nat) (st : State) : Nat :=
  (validCont k st).foldl (fun acc t => acc + seqPow10 t) 0

private theorem natFoldl_add_shift {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a), Nat.add_assoc]

private theorem natFoldl_append {α : Type} (f : α → Nat) (l₁ l₂ : List α) :
    (l₁ ++ l₂).foldl (fun acc x => acc + f x) 0 =
      l₁.foldl (fun acc x => acc + f x) 0 + l₂.foldl (fun acc x => acc + f x) 0 := by
  rw [List.foldl_append, natFoldl_add_shift]

private theorem natFoldl_map_mul {α : Type} (c : Nat) (f : α → Nat) (l : List α) :
    l.foldl (fun acc x => acc + c * f x) 0 = c * l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [natFoldl_add_shift (fun y => c * f y) xs (c * f x), ih,
        natFoldl_add_shift f xs (f x), Nat.mul_add]

/-- Exact bridge: `(contSum k .p1, contSum k .p2, contSum k .m1, contSum k .m2) = vecU k`. -/
theorem contSum_eq_vecU (k : Nat) :
    contSum k .p1 = (vecU k).u0 ∧
    contSum k .p2 = (vecU k).u1 ∧
    contSum k .m1 = (vecU k).u2 ∧
    contSum k .m2 = (vecU k).u3 := by
  induction k with
  | zero =>
    refine ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨h0, h1, h2, h3⟩
    have step_map : ∀ (b : Bool) (st : State),
        ((validCont k st).map (b :: ·)).foldl (fun acc t => acc + seqPow10 t) 0 =
          stepPow10 b * contSum k st := by
      intro b st
      rw [List.foldl_map]
      simp only [seqPow10]
      exact natFoldl_map_mul (stepPow10 b) seqPow10 (validCont k st)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [contSum, validCont, nextTrans, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, vecU, matA]
      rw [natFoldl_append, step_map true .p2, step_map false .m1, h1, h2]
      simp [stepPow10]
    · simp only [contSum, validCont, nextTrans, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, vecU, matA]
      rw [step_map false .m1, h2]
      simp [stepPow10]
    · simp only [contSum, validCont, nextTrans, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, vecU, matA]
      rw [natFoldl_append, step_map true .p1, step_map false .m2, h0, h3]
      simp [stepPow10]
    · simp only [contSum, validCont, nextTrans, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, vecU, matA]
      rw [step_map true .p1, h0]
      simp [stepPow10]

/-- Helper: sum of `c * seqPow10` over `validCont k st` equals `c * contSum k st`. -/
private theorem listSum_validCont_mul (c : Int) (k : Nat) (st : State) :
    listSum (fun t => c * (seqPow10 t : Int)) (validCont k st) = c * (contSum k st : Int) := by
  have h1 : listSum (fun t => c * (seqPow10 t : Int)) (validCont k st) =
      c * listSum (fun t => (seqPow10 t : Int)) (validCont k st) := by
    induction (validCont k st) with
    | nil => simp [listSum]
    | cons x xs ih => simp only [listSum, ih, Int.mul_add]
  rw [h1]
  congr 1
  unfold contSum
  induction (validCont k st) with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add, listSum]
    rw [natFoldl_add_shift seqPow10 xs (seqPow10 x), Int.natCast_add, ih]

/-- Helper for unfolding one step of `validCont` inside a `listSum`. -/
private theorem listSum_validCont_succ (k : Nat) (st : State) (f : List Bool → Int) :
    listSum f (validCont (k + 1) st) =
      match st with
      | .p1 => listSum (fun t => f (true :: t)) (validCont k .p2) +
               listSum (fun t => f (false :: t)) (validCont k .m1)
      | .p2 => listSum (fun t => f (false :: t)) (validCont k .m1)
      | .m1 => listSum (fun t => f (true :: t)) (validCont k .p1) +
               listSum (fun t => f (false :: t)) (validCont k .m2)
      | .m2 => listSum (fun t => f (true :: t)) (validCont k .p1) := by
  cases st <;>
    simp only [validCont, nextTrans, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      listSum_append, listSum_map]

/-- Exact 6-step prefix collapse:
    `∑_{ε ∈ A_{k+6}} ε_6 · 10^(k + 6 + d(ε)) = 10000 · v6Dot (vecU k)`. -/
theorem totalSum6_eq_v6Dot (k : Nat) :
    listSum (fun s => entrySign 6 s * (seqPow10 s : Int)) (admissibleList (k + 6)) =
      10000 * v6Dot (vecU k) := by
  have h6 : k + 6 = (k + 5) + 1 := by omega
  rw [h6]
  simp only [admissibleList, listSum_append, listSum_map]
  simp only [listSum_validCont_succ]
  simp only [entrySign, List.getElem?_cons_succ, List.getElem?_cons_zero, sign,
    seqPow10, stepPow10, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul]
  have hmul : ∀ (a : Int) (st : State),
      listSum (fun t => a * (seqPow10 t : Int)) (validCont k st) = a * (contSum k st : Int) :=
    fun a st => listSum_validCont_mul a k st
  simp only [← Int.mul_assoc, hmul]
  have ⟨h0, h1, h2, h3⟩ := contSum_eq_vecU k
  rw [h0, h1, h2, h3]
  unfold v6Dot
  omega

/-- Auxiliary: `10^n * wExp10 d.toNat = seqPow10 s` when `s.length = n` and `0 < surplus s`. -/
private theorem seqPow10_pos_surplus (n : Nat) (s : List Bool)
    (hlen : s.length = n) (hpos : 0 < surplus s) :
    (seqPow10 s : Int) = (10 ^ n : Int) * (wExp10 (surplus s).toNat : Int) := by
  rw [seqPow10_eq_pow10, hlen]
  unfold wExp10
  have hadd : ((n : Int) + surplus s).toNat = n + (surplus s).toNat := by omega
  rw [hadd, Nat.pow_add]
  simp

/-- Auxiliary: `seqPow10 s ≤ 10^n` when `s.length = n` and `surplus s ≤ 0`. -/
private theorem seqPow10_nonpos_surplus_le (n : Nat) (s : List Bool)
    (hlen : s.length = n) (hnp : surplus s ≤ 0) :
    (seqPow10 s : Int) ≤ (10 ^ n : Int) := by
  rw [seqPow10_eq_pow10, hlen]
  have hle : ((n : Int) + surplus s).toNat ≤ n := by omega
  exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 10) hle)

/-- **Theorem 2 (Exponential Counterexample to Conjecture 8.1 for EVERY `n ≥ 16`):**
    For the smooth, strictly increasing exponential weight `w(d) = 10^d` and
    **every** integer `n ≥ 16` (all three residue classes modulo 3),
      `D_6^w(n) < 0`. -/
theorem theorem2_exp10_neg (n : Nat) (hn : 16 ≤ n) :
    weightedD wExp10 n 6 < 0 := by
  let k := n - 6
  have hn_eq : n = k + 6 := by omega
  have hk10 : 10 ≤ k := by omega
  rw [hn_eq]
  let fTotal : List Bool → Int := fun s => entrySign 6 s * (seqPow10 s : Int)
  let fPos : List Bool → Int := fun s =>
    let d := surplus s
    if 0 < d then entrySign 6 s * ((10 ^ (k + 6) : Int) * (wExp10 d.toNat : Int)) else 0
  let fRem : List Bool → Int := fun s =>
    if 0 < surplus s then 0 else entrySign 6 s * (seqPow10 s : Int)
  have hsplit_sum : ∀ l : List (List Bool),
      (∀ s ∈ l, s.length = k + 6) →
      listSum fTotal l = listSum fPos l + listSum fRem l := by
    intro l hl
    induction l with
    | nil => simp [listSum]
    | cons s xs ih =>
      have hs := hl s (List.mem_cons_self ..)
      have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      simp only [listSum, hxs, fTotal, fPos, fRem]
      by_cases hpos : 0 < surplus s
      · simp only [hpos, ↓reduceIte]
        rw [seqPow10_pos_surplus (k + 6) s hs hpos]
        omega
      · simp only [hpos, ↓reduceIte]
        omega
  have hsplit := hsplit_sum (admissibleList (k + 6)) (admissibleList_elem_length (k + 6))
  have hpos_eq : listSum fPos (admissibleList (k + 6)) =
      (10 ^ (k + 6) : Int) * weightedD wExp10 (k + 6) 6 := by
    rw [weightedD_eq_listSum]
    induction (admissibleList (k + 6)) with
    | nil => simp [listSum]
    | cons s xs ih =>
      simp only [listSum, ih, fPos]
      by_cases hpos : 0 < surplus s
      · simp only [hpos, ↓reduceIte]
        rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (entrySign 6 s), Int.mul_assoc]
      · simp only [hpos, ↓reduceIte, Int.zero_add]
  have hpow10_nn : (0 : Int) ≤ (10 ^ (k + 6) : Int) := Int.pow_nonneg (by omega)
  have hrem_bd := listSum_abs_le fRem (10 ^ (k + 6) : Int) hpow10_nn (admissibleList (k + 6)) (by
    intro s hs
    have hlen := admissibleList_elem_length (k + 6) s hs
    simp only [fRem]
    split
    · omega
    · next hnot =>
      have hnp : surplus s ≤ 0 := by omega
      have hseq_le := seqPow10_nonpos_surplus_le (k + 6) s hlen hnp
      have hseq_nn : (0 : Int) ≤ (seqPow10 s : Int) := Int.natCast_nonneg _
      unfold entrySign
      cases s[5]? with
      | none => simp; omega
      | some b => cases b <;> simp [sign] <;> omega)
  have hlen_le : ((admissibleList (k + 6)).length : Int) ≤ (2 ^ (k + 6) : Int) := by
    have h := Int.ofNat_le.mpr (admissibleList_length_le (k + 6) (by omega))
    simpa [Int.natCast_pow] using h
  have hrem_lower : -((2 ^ (k + 6) : Int) * (10 ^ (k + 6) : Int)) ≤
      listSum fRem (admissibleList (k + 6)) := by
    have hmul : ((admissibleList (k + 6)).length : Int) * (10 ^ (k + 6) : Int) ≤
        (2 ^ (k + 6) : Int) * (10 ^ (k + 6) : Int) :=
      Int.mul_le_mul_of_nonneg_right hlen_le hpow10_nn
    have hneg_eq : -((admissibleList (k + 6)).length : Int) * (10 ^ (k + 6) : Int) =
        -(((admissibleList (k + 6)).length : Int) * (10 ^ (k + 6) : Int)) := Int.neg_mul _ _
    rw [hneg_eq] at hrem_bd
    omega
  have htot := totalSum6_eq_v6Dot k
  have ⟨hcone, hgrow⟩ := vecU_cone_and_growth k hk10
  have ⟨_, _, hv6⟩ := cone_invariance_and_bounds (vecU k) hcone
  have h20 : (2 ^ (k + 6) : Int) * (10 ^ (k + 6) : Int) = 10000 * (6400 * (20 ^ k : Int)) := by
    have hnat : 2 ^ (k + 6) * 10 ^ (k + 6) = 10000 * (6400 * 20 ^ k) := by
      rw [← Nat.mul_pow]
      have h210 : 2 * 10 = 20 := rfl
      rw [h210, Nat.pow_add]
      have h20_6 : 20 ^ 6 = 64000000 := rfl
      rw [h20_6]
      omega
    have hcast : ((2 ^ (k + 6) * 10 ^ (k + 6) : Nat) : Int) =
        ((10000 * (6400 * 20 ^ k) : Nat) : Int) := congrArg Int.ofNat hnat
    simpa [Int.natCast_mul, Int.natCast_pow] using hcast
  have hgrow_int : 6400 * (20 ^ k : Int) < 700 * ((vecU k).u2 : Int) := by
    have h := Int.ofNat_lt.mpr hgrow
    simpa [Int.natCast_mul, Int.natCast_pow] using h
  have hscaled_neg : (10 ^ (k + 6) : Int) * weightedD wExp10 (k + 6) 6 < 0 := by
    rw [← hpos_eq]
    have htot_neg : listSum fTotal (admissibleList (k + 6)) <
        -(10000 * (6400 * (20 ^ k : Int))) := by
      rw [htot]
      omega
    omega
  have hpow10_pos : (0 : Int) < (10 ^ (k + 6) : Int) := by
    have h : 0 < 10 ^ (k + 6) := Nat.pow_pos (by decide : 0 < 10)
    exact Int.ofNat_lt.mpr h
  by_cases hlt : weightedD wExp10 (k + 6) 6 < 0
  · exact hlt
  · have hnonneg : 0 ≤ weightedD wExp10 (k + 6) 6 := by omega
    have hprod_nn : 0 ≤ (10 ^ (k + 6) : Int) * weightedD wExp10 (k + 6) 6 :=
      Int.mul_nonneg (by omega) hnonneg
    omega

/-- Non-degeneracy: `D_6^w(n) < 0` already implies `D_i^w(n)` is not identically zero in `i`. -/
theorem theorem2_not_identically_zero (n : Nat) (hn : 16 ≤ n) :
    ∃ i : Nat, 1 ≤ i ∧ i ≤ n ∧ weightedD wExp10 n i ≠ 0 :=
  ⟨6, by omega, by omega, Int.ne_of_lt (theorem2_exp10_neg n hn)⟩

end WeightedTeacher

#print axioms WeightedTeacher.theorem1_superexp_signs
#print axioms WeightedTeacher.corollary1_superexp_refutation
#print axioms WeightedTeacher.theorem2_exp10_neg
#print axioms WeightedTeacher.theorem2_not_identically_zero
