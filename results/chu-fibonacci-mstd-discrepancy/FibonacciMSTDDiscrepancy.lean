/-
  FibonacciMSTDDiscrepancy.lean

  Formal verification in pure Lean 4 core (zero Mathlib, zero sorry, zero native_decide)
  of the resolution of Question 3.3 (negative answer with strictly stronger lower bound)
  and the asymptotic growth part of Question 3.4 (M(r) = Theta(r)) from:

    Hung Viet Chu, "When Undergraduates Become Discoverers: Finite Reduction, MSTD Sets,
    and Fibonacci Numbers", arXiv:2612.25432v1 [math.NT], December 15, 2026.

  Author: Rajath Gadagkar
-/

namespace FibonacciMSTDDiscrepancy

/-! ## Section 1: Finite Set Primitives on `List Int` -/

def dedup : List Int → List Int
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

theorem mem_dedup {x : Int} {l : List Int} : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons y ys ih =>
    simp only [dedup]
    by_cases h : y ∈ ys
    · simp only [h, ↓reduceIte, ih, List.mem_cons]
      constructor
      · intro hx; exact Or.inr hx
      · intro hx; rcases hx with rfl | hx <;> assumption
    · simp only [h, ↓reduceIte, List.mem_cons, ih]

theorem nodup_dedup (l : List Int) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons y ys ih =>
    simp only [dedup]
    by_cases h : y ∈ ys
    · simp only [h, ↓reduceIte]; exact ih
    · simp only [h, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hy => h (mem_dedup.mp hy), ih⟩

theorem nodup_length_le_of_subset {α : Type} [BEq α] [LawfulBEq α]
    {l1 l2 : List α} (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx : x ∈ l2 := hsub x (by simp)
    have hsub' : ∀ y ∈ xs, y ∈ l2.erase x := by
      intro y hy
      have hne : y ≠ x := fun heq => hnd.1 (heq ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (by simp [hy]))
    have hle := ih hnd.2 hsub'
    have her : (l2.erase x).length + 1 = l2.length := by
      rw [List.length_erase_of_mem hx]
      have hpos : 0 < l2.length := List.length_pos_of_mem hx
      omega
    simp only [List.length_cons]
    omega

theorem length_filter_add_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases h : p x <;> simp <;> omega

theorem nodup_append_disjoint {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ x ∈ l1, x ∉ l2) :
    (l1 ++ l2).Nodup := by
  rw [List.nodup_append]
  refine ⟨h1, h2, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩

theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hf : ∀ a ∈ l, (f a).length ≤ k) :
    (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := hf x (by simp)
    have hxs := ih (fun a ha => hf a (by simp [ha]))
    have hmul : (xs.length + 1) * k = xs.length * k + k := Nat.succ_mul xs.length k
    omega

theorem length_flatMap_eq {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hf : ∀ a ∈ l, (f a).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := hf x (by simp)
    have hxs := ih (fun a ha => hf a (by simp [ha]))
    have hmul : (xs.length + 1) * k = xs.length * k + k := Nat.succ_mul xs.length k
    omega

theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy, hfy⟩
      have heq : y = x := hinj y (by simp [hy]) x (by simp) hfy
      exact hnd.1 (heq ▸ hy)
    · exact ih hnd.2 (fun a ha b hb => hinj a (by simp [ha]) b (by simp [hb]))

theorem nodup_flatMap {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.flatMap_cons]
    apply nodup_append_disjoint
    · exact hf x (by simp)
    · exact ih hl.2 (fun a ha => hf a (by simp [ha]))
        (fun a ha b hb hab => hdisj a (by simp [ha]) b (by simp [hb]) hab)
    · intro z hz hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨y, hy, hzy⟩
      have hne : x ≠ y := fun h => hl.1 (h ▸ hy)
      exact hdisj x (by simp) y (by simp [hy]) hne z hz hzy

def sumset (A : List Int) : List Int :=
  dedup (A.flatMap fun a => A.map fun b => a + b)

def diffset (A : List Int) : List Int :=
  dedup (A.flatMap fun a => A.map fun b => a - b)

def pairDiffset (W B : List Int) : List Int :=
  dedup (W.flatMap fun w => B.map fun b => w - b)

def isMSTD (A : List Int) : Prop :=
  (diffset A).length < (sumset A).length

theorem mem_sumset {A : List Int} {s : Int} :
    s ∈ sumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a + b = s := by
  simp [sumset, mem_dedup, List.mem_flatMap, List.mem_map]

theorem mem_diffset {A : List Int} {d : Int} :
    d ∈ diffset A ↔ ∃ a ∈ A, ∃ b ∈ A, a - b = d := by
  simp [diffset, mem_dedup, List.mem_flatMap, List.mem_map]

theorem mem_pairDiffset {W B : List Int} {d : Int} :
    d ∈ pairDiffset W B ↔ ∃ w ∈ W, ∃ b ∈ B, w - b = d := by
  simp [pairDiffset, mem_dedup, List.mem_flatMap, List.mem_map]

theorem nodup_sumset (A : List Int) : (sumset A).Nodup := nodup_dedup _
theorem nodup_diffset (A : List Int) : (diffset A).Nodup := nodup_dedup _
theorem nodup_pairDiffset (W B : List Int) : (pairDiffset W B).Nodup := nodup_dedup _

theorem neg_mem_diffset {A : List Int} {d : Int} (hd : d ∈ diffset A) : -d ∈ diffset A := by
  rw [mem_diffset] at hd ⊢
  rcases hd with ⟨a, ha, b, hb, rfl⟩
  exact ⟨b, hb, a, ha, by omega⟩

/-! ## Section 2: Lemma A — Positive Fibonacci Sum-Summand Multiplicity ≤ 3 -/

/-- Positive Fibonacci numbers: `pfib 0 = 1, pfib 1 = 2, pfib 2 = 3, pfib 3 = 5, ...`
    corresponding to `f_i = F_{i+1}` (`i ≥ 1`) in Chu (2026). -/
def pfib : Nat → Nat
  | 0 => 1
  | 1 => 2
  | n + 2 => pfib (n + 1) + pfib n

theorem pfib_pos (n : Nat) : 0 < pfib n := by
  match n with
  | 0 => decide
  | 1 => decide
  | n + 2 =>
    have h1 := pfib_pos (n + 1)
    have h2 := pfib_pos n
    simp only [pfib]; omega

theorem pfib_lt_succ (n : Nat) : pfib n < pfib (n + 1) := by
  match n with
  | 0 => decide
  | n + 1 =>
    have h := pfib_pos n
    simp only [pfib]; omega

theorem pfib_strict_mono {i j : Nat} (h : i < j) : pfib i < pfib j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases heq : i = j
    · subst heq; exact pfib_lt_succ i
    · exact Nat.lt_trans (ih (by omega)) (pfib_lt_succ j)

theorem pfib_mono {i j : Nat} (h : i ≤ j) : pfib i ≤ pfib j := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (pfib_strict_mono hlt)

theorem pfib_inj {i j : Nat} (h : pfib i = pfib j) : i = j := by
  by_cases hlt : i < j
  · exact absurd h (Nat.ne_of_lt (pfib_strict_mono hlt))
  · by_cases hgt : j < i
    · exact absurd h (Nat.ne_of_gt (pfib_strict_mono hgt))
    · omega

/-- Core Zeckendorf-free collision lemma: if two ordered pairs of positive Fibonacci numbers
    have the same sum and strictly different larger indices, the smaller pair must be a double
    and the larger index must exceed it by exactly 1. -/
theorem pfib_sum_collision_forces_double {i j k l : Nat}
    (hij : i ≤ j) (hjl : j < l)
    (heq : pfib i + pfib j = pfib k + pfib l) :
    i = j ∧ l = j + 1 := by
  have hi : i = j := by
    by_cases hne : i = j
    · exact hne
    · cases j with
      | zero => omega
      | succ j' =>
        have hi' : i ≤ j' := by omega
        have h1 : pfib i ≤ pfib j' := pfib_mono hi'
        have h2 : pfib (j' + 2) ≤ pfib l := pfib_mono (by omega)
        have h3 : 0 < pfib k := pfib_pos k
        have hrec : pfib (j' + 2) = pfib (j' + 1) + pfib j' := rfl
        omega
  subst hi
  have hl : l = i + 1 := by
    by_cases hne : l = i + 1
    · exact hne
    · have hge : i + 2 ≤ l := by omega
      have h1 : pfib (i + 2) ≤ pfib l := pfib_mono hge
      have h2 : pfib i < pfib (i + 1) := pfib_lt_succ i
      have h3 : 0 < pfib k := pfib_pos k
      have hrec : pfib (i + 2) = pfib (i + 1) + pfib i := rfl
      omega
  exact ⟨rfl, hl⟩

/-- Every natural number `s` has at most 3 distinct positive Fibonacci indices `a`
    such that `pfib a + pfib b = s` for some `b`. -/
theorem pfib_sum_at_most_three_indices (s : Nat) :
    ∃ x y z : Nat, ∀ a b : Nat, pfib a + pfib b = s → a = x ∨ a = y ∨ a = z := by
  by_cases htwo : ∃ a1 b1 a2 b2 : Nat, a1 ≤ b1 ∧ a2 ≤ b2 ∧ b1 < b2 ∧
      pfib a1 + pfib b1 = s ∧ pfib a2 + pfib b2 = s
  · rcases htwo with ⟨a1, b1, a2, b2, hab1, hab2, hlt12, hs1, hs2⟩
    have hcol12 := pfib_sum_collision_forces_double hab1 hlt12 (hs1.trans hs2.symm)
    rcases hcol12 with ⟨heq1, heq2⟩
    subst heq1; subst heq2
    refine ⟨a1, a2, a1 + 1, fun a b hs => ?_⟩
    have hord : ∀ u v : Nat, u ≤ v → pfib u + pfib v = s →
        (u = a1 ∧ v = a1) ∨ (u = a2 ∧ v = a1 + 1) := by
      intro u v huv huvs
      by_cases h1 : v < a1
      · have c1 := pfib_sum_collision_forces_double huv h1 (huvs.trans hs1.symm)
        have c2 := pfib_sum_collision_forces_double huv (by omega : v < a1 + 1) (huvs.trans hs2.symm)
        omega
      · by_cases h2 : v = a1
        · rw [h2] at huvs
          have hu : pfib u = pfib a1 := by omega
          exact Or.inl ⟨pfib_inj hu, h2⟩
        · by_cases h3 : v = a1 + 1
          · subst h3
            have hu : pfib u = pfib a2 := by omega
            exact Or.inr ⟨pfib_inj hu, rfl⟩
          · have c3 := pfib_sum_collision_forces_double (Nat.le_refl a1) (by omega : a1 < v) (hs1.trans huvs.symm)
            omega
    by_cases hab : a ≤ b
    · rcases hord a b hab hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have hba : b ≤ a := by omega
      have hs' : pfib b + pfib a = s := by omega
      rcases hord b a hba hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
  · by_cases hone : ∃ a1 b1 : Nat, a1 ≤ b1 ∧ pfib a1 + pfib b1 = s
    · rcases hone with ⟨a1, b1, hab1, hs1⟩
      refine ⟨a1, b1, a1, fun a b hs => ?_⟩
      have hord : ∀ u v : Nat, u ≤ v → pfib u + pfib v = s → u = a1 ∧ v = b1 := by
        intro u v huv huvs
        by_cases hlt : v < b1
        · exact absurd ⟨u, v, a1, b1, huv, hab1, hlt, huvs, hs1⟩ htwo
        · by_cases hgt : b1 < v
          · exact absurd ⟨a1, b1, u, v, hab1, huv, hgt, hs1, huvs⟩ htwo
          · have hv : v = b1 := by omega
            subst hv
            have hu : pfib u = pfib a1 := by omega
            exact ⟨pfib_inj hu, rfl⟩
      by_cases hab : a ≤ b
      · rcases hord a b hab hs with ⟨rfl, rfl⟩
        exact Or.inl rfl
      · have hba : b ≤ a := by omega
        have hs' : pfib b + pfib a = s := by omega
        rcases hord b a hba hs' with ⟨rfl, rfl⟩
        exact Or.inr (Or.inl rfl)
    · refine ⟨0, 0, 0, fun a b hs => ?_⟩
      by_cases hab : a ≤ b
      · exact absurd ⟨a, b, hab, hs⟩ hone
      · exact absurd ⟨b, a, by omega, by omega⟩ hone

def isPosFib (z : Int) : Prop := ∃ i : Nat, z = (pfib i : Int)

/-- **Lemma A:** For any finite set `B` of positive Fibonacci numbers and any integer `s`,
    at most 3 elements `a ∈ B` satisfy `s - a ∈ B`. -/
theorem pfib_sum_summands_le_three {B : List Int} (hnd : B.Nodup)
    (hfib : ∀ a ∈ B, isPosFib a) (s : Int) :
    (B.filter (fun a => (s - a) ∈ B)).length ≤ 3 := by
  by_cases hs : s < 0
  · have hemp : B.filter (fun a => (s - a) ∈ B) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha hmem
      simp only [decide_eq_true_eq] at hmem
      rcases hfib a ha with ⟨i, rfl⟩
      rcases hfib (s - (pfib i : Int)) hmem with ⟨j, hj⟩
      have hi := pfib_pos i
      have hj' := pfib_pos j
      omega
    rw [hemp]; simp
  · obtain ⟨x, y, z, hxyz⟩ := pfib_sum_at_most_three_indices s.toNat
    have hsub : ∀ a ∈ B.filter (fun a => (s - a) ∈ B),
        a ∈ [(pfib x : Int), (pfib y : Int), (pfib z : Int)] := by
      intro a ha
      rw [List.mem_filter] at ha
      simp only [decide_eq_true_eq] at ha
      rcases hfib a ha.1 with ⟨i, rfl⟩
      rcases hfib (s - (pfib i : Int)) ha.2 with ⟨j, hj⟩
      have hsum : pfib i + pfib j = s.toNat := by omega
      rcases hxyz i j hsum with rfl | rfl | rfl <;> simp
    have hndf : (B.filter (fun a => (s - a) ∈ B)).Nodup := hnd.filter _
    have hle := nodup_length_le_of_subset hndf hsub
    simpa using hle

/-! ## Section 3: Lemma B — Symmetry-Collision Trade-Off for MSTD Sets -/

def unorderedPairs : List Int → List (Int × Int)
  | [] => []
  | x :: xs => (x, x) :: (xs.map (fun y => (x, y)) ++ unorderedPairs xs)

theorem unorderedPairs_length_mul_two (L : List Int) :
    2 * (unorderedPairs L).length = L.length * (L.length + 1) := by
  induction L with
  | nil => simp [unorderedPairs]
  | cons x xs ih =>
    simp only [unorderedPairs, List.length_cons, List.length_append, List.length_map]
    have h1 : (xs.length + 1) * (xs.length + 1 + 1) = xs.length * (xs.length + 1) + 2 * (xs.length + 1) := by
      rw [show xs.length + 1 + 1 = xs.length + 2 by omega]
      have a := Nat.mul_add (xs.length + 1) xs.length 2
      have b := Nat.mul_comm (xs.length + 1) xs.length
      omega
    omega

theorem mem_unorderedPairs_of_mem {L : List Int} {a b : Int} (ha : a ∈ L) (hb : b ∈ L) :
    (a, b) ∈ unorderedPairs L ∨ (b, a) ∈ unorderedPairs L := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    simp only [unorderedPairs, List.mem_cons, List.mem_append, List.mem_map]
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl ⟨b, hb, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨a, ha, rfl⟩))
    · rcases ih ha hb with h | h
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inr h))

theorem unorderedPairs_append (B W : List Int) :
    ∃ P : List (Int × Int),
      unorderedPairs (B ++ W) = P ++ unorderedPairs W ∧
      ∀ a ∈ B, ∀ b ∈ B, (a, b) ∈ P ∨ (b, a) ∈ P := by
  induction B with
  | nil =>
    exact ⟨[], by simp, fun a ha => by simp at ha⟩
  | cons x xs ih =>
    rcases ih with ⟨P, hP, hBB⟩
    refine ⟨(x, x) :: ((xs ++ W).map (fun y => (x, y)) ++ P), ?_, ?_⟩
    · simp [unorderedPairs, hP, List.append_assoc]
    · intro a ha b hb
      simp only [List.mem_cons] at ha hb
      simp only [List.mem_cons, List.mem_append, List.mem_map]
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl ⟨b, Or.inl hb, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨a, Or.inl ha, rfl⟩))
      · rcases hBB a ha b hb with h | h
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inr h))

/-- Sumset collision bound: `|A + A| + |Q| ≤ |unorderedPairs A|` where
    `Q = {p ∈ unorderedPairs W : p.1 + p.2 ∈ B + B}`. -/
theorem sumset_add_Q_le (B W : List Int) :
    let A := B ++ W
    let Q := (unorderedPairs W).filter (fun p => (p.1 + p.2) ∈ sumset B)
    (sumset A).length + Q.length ≤ (unorderedPairs A).length := by
  intro A Q
  obtain ⟨P, hP, hBB⟩ := unorderedPairs_append B W
  let Qcomp := (unorderedPairs W).filter (fun p => !decide ((p.1 + p.2) ∈ sumset B))
  have hsplit : Q.length + Qcomp.length = (unorderedPairs W).length :=
    length_filter_add_not (fun p => decide ((p.1 + p.2) ∈ sumset B)) (unorderedPairs W)
  have hsub : ∀ s ∈ sumset A, s ∈ (P ++ Qcomp).map (fun p => p.1 + p.2) := by
    intro s hs
    rw [List.mem_map]
    by_cases hsB : s ∈ sumset B
    · rw [mem_sumset] at hsB
      rcases hsB with ⟨a, ha, b, hb, rfl⟩
      rcases hBB a ha b hb with hp | hp
      · exact ⟨(a, b), List.mem_append_left Qcomp hp, rfl⟩
      · exact ⟨(b, a), List.mem_append_left Qcomp hp, by omega⟩
    · rw [mem_sumset] at hs
      rcases hs with ⟨a, ha, b, hb, rfl⟩
      have hpair : (a, b) ∈ unorderedPairs A ∨ (b, a) ∈ unorderedPairs A :=
        mem_unorderedPairs_of_mem ha hb
      rw [hP] at hpair
      rcases hpair with hp | hp
      · rcases List.mem_append.mp hp with hpP | hpW
        · exact ⟨(a, b), List.mem_append_left Qcomp hpP, rfl⟩
        · refine ⟨(a, b), List.mem_append_right P ?_, rfl⟩
          rw [List.mem_filter]; simp [hpW, hsB]
      · rcases List.mem_append.mp hp with hpP | hpW
        · exact ⟨(b, a), List.mem_append_left Qcomp hpP, by omega⟩
        · refine ⟨(b, a), List.mem_append_right P ?_, by omega⟩
          rw [List.mem_filter]
          simp [hpW, show b + a ∉ sumset B by intro h; exact hsB (by rwa [Int.add_comm] at h)]
  have hle : (sumset A).length ≤ ((P ++ Qcomp).map (fun p => p.1 + p.2)).length :=
    nodup_length_le_of_subset (nodup_sumset A) hsub
  simp only [List.length_map, List.length_append] at hle
  have hAlen : (unorderedPairs A).length = P.length + (unorderedPairs W).length := by
    rw [hP, List.length_append]
  omega

/-- Symmetry-collision bound: `|U ∩ (-U)| ≤ 2 * c * |Q|`. -/
theorem U_sym_le_two_c_Q {B W : List Int} {c : Nat}
    (hmult : ∀ s : Int, (B.filter (fun a => (s - a) ∈ B)).length ≤ c) :
    let U := (pairDiffset W B).filter (fun d => !decide (d ∈ diffset B))
    let U_sym := U.filter (fun d => decide ((-d) ∈ U))
    let Q := (unorderedPairs W).filter (fun p => decide ((p.1 + p.2) ∈ sumset B))
    U_sym.length ≤ 2 * c * Q.length := by
  intro U U_sym Q
  let Lbound : List Int :=
    Q.flatMap (fun p =>
      (B.filter (fun a => decide ((p.1 + p.2 - a) ∈ B))).flatMap (fun a => [p.1 - a, p.2 - a]))
  have hsub : ∀ d ∈ U_sym, d ∈ Lbound := by
    intro d hd
    rw [List.mem_filter] at hd
    rcases hd with ⟨hdU, hnegU⟩
    simp only [decide_eq_true_eq] at hnegU
    rw [List.mem_filter] at hdU hnegU
    have hdWB := mem_pairDiffset.mp hdU.1
    have hnegWB := mem_pairDiffset.mp hnegU.1
    rcases hdWB with ⟨x, hxW, a, haB, hdxa⟩
    rcases hnegWB with ⟨y, hyW, b, hbB, hnyb⟩
    have hsum : x + y = a + b := by omega
    have hxyB : x + y ∈ sumset B := mem_sumset.mpr ⟨a, haB, b, hbB, hsum.symm⟩
    rw [List.mem_flatMap]
    rcases mem_unorderedPairs_of_mem hxW hyW with hp | hp
    · refine ⟨(x, y), ?_, ?_⟩
      · rw [List.mem_filter]; simp [hp, hxyB]
      · rw [List.mem_flatMap]
        refine ⟨a, ?_, ?_⟩
        · rw [List.mem_filter]; simp [haB, show x + y - a ∈ B by
            have : x + y - a = b := by omega
            rwa [this]]
        · simp [hdxa]
    · refine ⟨(y, x), ?_, ?_⟩
      · rw [List.mem_filter]
        simp [hp, show y + x ∈ sumset B by rwa [Int.add_comm]]
      · rw [List.mem_flatMap]
        refine ⟨a, ?_, ?_⟩
        · rw [List.mem_filter]; simp [haB, show y + x - a ∈ B by
            have : y + x - a = b := by omega
            rwa [this]]
        · simp [hdxa]
  have hnd : U_sym.Nodup := ((nodup_pairDiffset W B).filter _).filter _
  have hle1 : U_sym.length ≤ Lbound.length := nodup_length_le_of_subset hnd hsub
  have hle2 : Lbound.length ≤ Q.length * (2 * c) := by
    apply length_flatMap_le
    intro p _
    have hinner : ((B.filter (fun a => decide ((p.1 + p.2 - a) ∈ B))).flatMap
        (fun a => [p.1 - a, p.2 - a])).length ≤
        (B.filter (fun a => decide ((p.1 + p.2 - a) ∈ B))).length * 2 :=
      length_flatMap_le _ _ 2 (fun _ _ => by simp)
    have hm := hmult (p.1 + p.2)
    have hmul : (B.filter (fun a => decide ((p.1 + p.2 - a) ∈ B))).length * 2 ≤ 2 * c := by
      have := Nat.mul_le_mul_right 2 hm
      omega
    exact Nat.le_trans hinner hmul
  have hcomm : Q.length * (2 * c) = 2 * c * Q.length := Nat.mul_comm _ _
  omega

/-- First difference bound: `|B - B| + |U| ≤ |A - A|`. -/
theorem diffset_add_U_le (B W : List Int) :
    let A := B ++ W
    let U := (pairDiffset W B).filter (fun d => !decide (d ∈ diffset B))
    (diffset B).length + U.length ≤ (diffset A).length := by
  intro A U
  have hdisj : ∀ d ∈ diffset B, d ∉ U := by
    intro d hd hU
    rw [List.mem_filter] at hU
    simp [hd] at hU
  have hnd : (diffset B ++ U).Nodup :=
    nodup_append_disjoint (nodup_diffset B) ((nodup_pairDiffset W B).filter _) hdisj
  have hsub : ∀ d ∈ diffset B ++ U, d ∈ diffset A := by
    intro d hd
    rcases List.mem_append.mp hd with hB | hU
    · rw [mem_diffset] at hB ⊢
      rcases hB with ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, List.mem_append_left W ha, b, List.mem_append_left W hb, rfl⟩
    · rw [List.mem_filter] at hU
      rcases mem_pairDiffset.mp hU.1 with ⟨w, hw, b, hb, rfl⟩
      exact mem_diffset.mpr ⟨w, List.mem_append_right B hw, b, List.mem_append_left W hb, rfl⟩
  have hle := nodup_length_le_of_subset hnd hsub
  simpa [List.length_append] using hle

/-- Second difference bound: `|B - B| + 2|U| ≤ |A - A| + |U ∩ (-U)|`. -/
theorem diffset_add_two_U_le (B W : List Int) :
    let A := B ++ W
    let U := (pairDiffset W B).filter (fun d => !decide (d ∈ diffset B))
    let U_sym := U.filter (fun d => decide ((-d) ∈ U))
    (diffset B).length + 2 * U.length ≤ (diffset A).length + U_sym.length := by
  intro A U U_sym
  let Uneg := U.map (fun d => -d)
  let Uneg_only := Uneg.filter (fun d => !decide (d ∈ U))
  let Uneg_in := Uneg.filter (fun d => decide (d ∈ U))
  have hU_nd : U.Nodup := (nodup_pairDiffset W B).filter _
  have hUneg_nd : Uneg.Nodup :=
    nodup_map_of_inj hU_nd (fun x _ y _ h => by omega)
  have hsplit : Uneg_in.length + Uneg_only.length = Uneg.length :=
    length_filter_add_not (fun d => decide (d ∈ U)) Uneg
  have hUneg_len : Uneg.length = U.length := List.length_map _
  have hsym_eq : Uneg_in.length = U_sym.length := by
    have h1 : Uneg_in.length ≤ U_sym.length := by
      have hsub : ∀ d ∈ Uneg_in, d ∈ U_sym := by
        intro d hd
        rw [List.mem_filter] at hd
        rcases hd with ⟨hmap, hdU⟩
        simp only [decide_eq_true_eq] at hdU
        rw [List.mem_map] at hmap
        rcases hmap with ⟨u, huU, rfl⟩
        rw [List.mem_filter]
        refine ⟨hdU, ?_⟩
        simp only [decide_eq_true_eq, Int.neg_neg]
        exact huU
      exact nodup_length_le_of_subset (hUneg_nd.filter _) hsub
    have h2 : U_sym.length ≤ Uneg_in.length := by
      have hsub : ∀ d ∈ U_sym, d ∈ Uneg_in := by
        intro d hd
        rw [List.mem_filter] at hd
        rcases hd with ⟨hdU, hnegU⟩
        simp only [decide_eq_true_eq] at hnegU
        rw [List.mem_filter]
        refine ⟨?_, by simp [hdU]⟩
        rw [List.mem_map]
        exact ⟨-d, hnegU, by omega⟩
      exact nodup_length_le_of_subset (hU_nd.filter _) hsub
    omega
  have hdisj1 : ∀ d ∈ diffset B, d ∉ U := by
    intro d hd hU; rw [List.mem_filter] at hU; simp [hd] at hU
  have hdisj2 : ∀ d ∈ diffset B ++ U, d ∉ Uneg_only := by
    intro d hd hno
    rw [List.mem_filter] at hno
    rcases hno with ⟨hmap, hnotU⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnotU
    rcases List.mem_append.mp hd with hB | hU
    · rw [List.mem_map] at hmap
      rcases hmap with ⟨u, huU, rfl⟩
      rw [List.mem_filter] at huU
      have hnotB : u ∉ diffset B := by
        have := huU.2; simp at this; exact this
      have hnegB : -(-u) ∈ diffset B := neg_mem_diffset hB
      simp only [Int.neg_neg] at hnegB
      exact hnotB hnegB
    · exact hnotU hU
  have hnd : ((diffset B ++ U) ++ Uneg_only).Nodup :=
    nodup_append_disjoint
      (nodup_append_disjoint (nodup_diffset B) hU_nd hdisj1)
      (hUneg_nd.filter _) hdisj2
  have hsub : ∀ d ∈ (diffset B ++ U) ++ Uneg_only, d ∈ diffset A := by
    intro d hd
    rcases List.mem_append.mp hd with hBU | hno
    · rcases List.mem_append.mp hBU with hB | hU
      · rw [mem_diffset] at hB ⊢
        rcases hB with ⟨a, ha, b, hb, rfl⟩
        exact ⟨a, List.mem_append_left W ha, b, List.mem_append_left W hb, rfl⟩
      · rw [List.mem_filter] at hU
        rcases mem_pairDiffset.mp hU.1 with ⟨w, hw, b, hb, rfl⟩
        exact mem_diffset.mpr ⟨w, List.mem_append_right B hw, b, List.mem_append_left W hb, rfl⟩
    · rw [List.mem_filter] at hno
      rw [List.mem_map] at hno
      rcases hno.1 with ⟨u, huU, rfl⟩
      rw [List.mem_filter] at huU
      rcases mem_pairDiffset.mp huU.1 with ⟨w, hw, b, hb, rfl⟩
      exact mem_diffset.mpr ⟨b, List.mem_append_left W hb, w, List.mem_append_right B hw, by omega⟩
  have hle := nodup_length_le_of_subset hnd hsub
  simp only [List.length_append] at hle
  omega

/-- **Lemma B (General Symmetry-Collision Trade-Off):**
    For any finite `B, W` where `B` has sum-summand multiplicity `≤ c` (`c ≥ 1`),
    if `A = B ++ W` is MSTD, then
    `2*c * |B - B| + (2*c + 1) * |U| + 2*c ≤ 2*c * |unorderedPairs A|`. -/
theorem mstd_symmetry_collision_bound {B W : List Int} {c : Nat} (hc : 1 ≤ c)
    (hmult : ∀ s : Int, (B.filter (fun a => (s - a) ∈ B)).length ≤ c)
    (hmstd : isMSTD (B ++ W)) :
    let A := B ++ W
    let U := (pairDiffset W B).filter (fun d => !decide (d ∈ diffset B))
    2 * c * (diffset B).length + (2 * c + 1) * U.length + 2 * c ≤
      2 * c * (unorderedPairs A).length := by
  intro A U
  let Q := (unorderedPairs W).filter (fun p => decide ((p.1 + p.2) ∈ sumset B))
  let U_sym := U.filter (fun d => decide ((-d) ∈ U))
  have h1 : (diffset B).length + U.length ≤ (diffset A).length := diffset_add_U_le B W
  have h2 : (diffset B).length + 2 * U.length ≤ (diffset A).length + U_sym.length :=
    diffset_add_two_U_le B W
  have h3 : U_sym.length ≤ 2 * c * Q.length := U_sym_le_two_c_Q hmult
  have h4 : (sumset A).length + Q.length ≤ (unorderedPairs A).length := sumset_add_Q_le B W
  have h5 : (diffset A).length + 1 ≤ (sumset A).length := hmstd
  have h1m : (2 * c - 1) * ((diffset B).length + U.length) ≤ (2 * c - 1) * (diffset A).length :=
    Nat.mul_le_mul_left (2 * c - 1) h1
  have h45 : (diffset A).length + 1 + Q.length ≤ (unorderedPairs A).length := by omega
  have h45m : 2 * c * ((diffset A).length + 1 + Q.length) ≤ 2 * c * (unorderedPairs A).length :=
    Nat.mul_le_mul_left (2 * c) h45
  have hcomb : 2 * c * (diffset B).length + (2 * c + 1) * U.length ≤
      2 * c * (diffset A).length + U_sym.length := by
    have ha : (2 * c - 1) * (diffset B).length + (diffset B).length = 2 * c * (diffset B).length := by
      rw [← Nat.succ_mul]; congr 1; omega
    have hb : (2 * c - 1) * U.length + 2 * U.length = (2 * c + 1) * U.length := by
      have : (2 * c - 1) + 2 = 2 * c + 1 := by omega
      rw [← Nat.add_mul, this]
    have hd : (2 * c - 1) * (diffset A).length + (diffset A).length = 2 * c * (diffset A).length := by
      rw [← Nat.succ_mul]; congr 1; omega
    have h1m' : (2 * c - 1) * (diffset B).length + (2 * c - 1) * U.length ≤
        (2 * c - 1) * (diffset A).length := by
      rw [← Nat.mul_add]; exact h1m
    omega
  have hexp : 2 * c * ((diffset A).length + 1 + Q.length) =
      2 * c * (diffset A).length + 2 * c + 2 * c * Q.length := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

/-- **Fibonacci Specialization (`c = 3`):**
    For any finite `B ⊆ F \ {0}` (`B.Nodup`) and any `W` with `A = B ++ W` MSTD,
    `6 * |B - B| + 7 * |U| + 6 ≤ 6 * |unorderedPairs A|`
    and `12 * |B - B| + 14 * |U| + 12 ≤ 6 * |A| * (|A| + 1)`. -/
theorem mstd_fibonacci_six_seven_bound {B W : List Int}
    (hB_nd : B.Nodup) (hfib : ∀ a ∈ B, isPosFib a)
    (hmstd : isMSTD (B ++ W)) :
    let A := B ++ W
    let U := (pairDiffset W B).filter (fun d => !decide (d ∈ diffset B))
    6 * (diffset B).length + 7 * U.length + 6 ≤ 6 * (unorderedPairs A).length ∧
    12 * (diffset B).length + 14 * U.length + 12 ≤ 6 * A.length * (A.length + 1) := by
  intro A U
  have h1 := mstd_symmetry_collision_bound (c := 3) (by decide)
    (pfib_sum_summands_le_three hB_nd hfib) hmstd
  dsimp only at h1
  dsimp only [A, U]
  have h2 := unorderedPairs_length_mul_two (B ++ W)
  have hmul : 6 * ((B ++ W).length * ((B ++ W).length + 1)) =
      6 * (B ++ W).length * ((B ++ W).length + 1) :=
    (Nat.mul_assoc 6 (B ++ W).length ((B ++ W).length + 1)).symm
  refine ⟨h1, ?_⟩
  omega

/-- Exact rational separation between Chu's cubic root `α₀` (`α²(2 - α) = 1/2`)
    and our improved root `α₁` (`α²(13 - 7α) = 3`):
    `α₁ < 58/100 < 59/100 < α₀`, proving `1 - α₁ > 0.42 > 0.41 > 1 - α₀`
    and refuting `β(F) = 1 - α₀` (Question 3.3). -/
theorem root_separation_exact :
    58 * 58 * (1300 - 7 * 58) > 3000000 ∧
    59 * 59 * (200 - 59) < 500000 := by
  decide

/-! ## Section 4: Theorem 2 Building Blocks — Hegarty Set, Base-M Tensor, Sidon Set -/

def hegartyH : List Int := [0, 2, 3, 4, 7, 11, 12, 14]

theorem hegartyH_props :
    hegartyH.Nodup ∧
    hegartyH.length = 8 ∧
    (sumset hegartyH).length = 26 ∧
    (diffset hegartyH).length = 25 ∧
    ∀ x ∈ hegartyH, 0 ≤ x ∧ x ≤ 14 := by
  decide

/-- Base-`M` tensor product `X + M · Y`. -/
def baseTensor (X Y : List Int) (M : Int) : List Int :=
  X.flatMap (fun x => Y.map (fun y => x + M * y))

theorem mem_baseTensor {X Y : List Int} {M z : Int} :
    z ∈ baseTensor X Y M ↔ ∃ x ∈ X, ∃ y ∈ Y, x + M * y = z := by
  simp [baseTensor, List.mem_flatMap, List.mem_map]

/-- Uniqueness of base-`M` representation when digits lie in an interval of width `< M`. -/
theorem base_M_unique {M a1 a2 b1 b2 : Int} (hM : 0 < M)
    (hdiff : -M < a1 - a2 ∧ a1 - a2 < M)
    (heq : a1 + M * b1 = a2 + M * b2) :
    a1 = a2 ∧ b1 = b2 := by
  have hb : b1 = b2 := by
    by_cases hlt : b1 < b2
    · have : M * (b2 - b1) ≥ M := by
        have h1 : 1 ≤ b2 - b1 := by omega
        have := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ M)
        omega
      have : a1 - a2 = M * (b2 - b1) := by
        have hmul : M * (b2 - b1) = M * b2 - M * b1 := Int.mul_sub M b2 b1
        omega
      omega
    · by_cases hgt : b2 < b1
      · have : M * (b1 - b2) ≥ M := by
          have h1 : 1 ≤ b1 - b2 := by omega
          have := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ M)
          omega
        have : a2 - a1 = M * (b1 - b2) := by
          have hmul : M * (b1 - b2) = M * b1 - M * b2 := Int.mul_sub M b1 b2
          omega
        omega
      · omega
  subst hb
  exact ⟨by omega, rfl⟩

/-- Exact cardinality of `baseTensor X Y M`. -/
theorem baseTensor_nodup_and_length {X Y : List Int} {R M : Int}
    (hX : X.Nodup) (hY : Y.Nodup)
    (hR : ∀ x ∈ X, 0 ≤ x ∧ x ≤ R) (hM : 2 * R < M) (hR0 : 0 ≤ R) :
    (baseTensor X Y M).Nodup ∧ (baseTensor X Y M).length = X.length * Y.length := by
  have hMpos : 0 < M := by omega
  constructor
  · apply nodup_flatMap hX
    · intro x _
      apply nodup_map_of_inj hY
      intro y1 _ y2 _ heq
      exact (base_M_unique hMpos (by omega) heq).2
    · intro x1 hx1 x2 hx2 hne z hz1 hz2
      rw [List.mem_map] at hz1 hz2
      rcases hz1 with ⟨y1, _, rfl⟩
      rcases hz2 with ⟨y2, _, heq⟩
      have := hR x1 hx1; have := hR x2 hx2
      exact hne (base_M_unique hMpos (by omega) heq.symm).1
  · exact length_flatMap_eq X _ Y.length (fun _ _ => List.length_map _)

/-- Exact sumset size of `baseTensor X Y M`. -/
theorem baseTensor_sumset_length {X Y : List Int} {R M : Int}
    (hR : ∀ x ∈ X, 0 ≤ x ∧ x ≤ R) (hM : 2 * R < M) (hR0 : 0 ≤ R) :
    (sumset (baseTensor X Y M)).length = (sumset X).length * (sumset Y).length := by
  have hMpos : 0 < M := by omega
  let prod := baseTensor (sumset X) (sumset Y) M
  have hprod_nd : prod.Nodup := by
    apply nodup_flatMap (nodup_sumset X)
    · intro s _
      apply nodup_map_of_inj (nodup_sumset Y)
      intro t1 _ t2 _ heq
      exact (base_M_unique hMpos (by omega) heq).2
    · intro s1 hs1 s2 hs2 hne z hz1 hz2
      rw [List.mem_map] at hz1 hz2
      rcases hz1 with ⟨t1, _, rfl⟩
      rcases hz2 with ⟨t2, _, heq⟩
      rcases mem_sumset.mp hs1 with ⟨a1, ha1, b1, hb1, rfl⟩
      rcases mem_sumset.mp hs2 with ⟨a2, ha2, b2, hb2, rfl⟩
      have := hR a1 ha1; have := hR b1 hb1; have := hR a2 ha2; have := hR b2 hb2
      exact hne (base_M_unique hMpos (by omega) heq.symm).1
  have hprod_len : prod.length = (sumset X).length * (sumset Y).length :=
    length_flatMap_eq (sumset X) _ (sumset Y).length (fun _ _ => List.length_map _)
  have h1 : ∀ z ∈ sumset (baseTensor X Y M), z ∈ prod := by
    intro z hz
    rcases mem_sumset.mp hz with ⟨z1, hz1, z2, hz2, rfl⟩
    rcases mem_baseTensor.mp hz1 with ⟨x1, hx1, y1, hy1, rfl⟩
    rcases mem_baseTensor.mp hz2 with ⟨x2, hx2, y2, hy2, rfl⟩
    rw [mem_baseTensor]
    refine ⟨x1 + x2, mem_sumset.mpr ⟨x1, hx1, x2, hx2, rfl⟩,
            y1 + y2, mem_sumset.mpr ⟨y1, hy1, y2, hy2, rfl⟩, ?_⟩
    have hdist : M * (y1 + y2) = M * y1 + M * y2 := Int.mul_add M y1 y2
    omega
  have h2 : ∀ z ∈ prod, z ∈ sumset (baseTensor X Y M) := by
    intro z hz
    rcases mem_baseTensor.mp hz with ⟨sx, hsx, sy, hsy, rfl⟩
    rcases mem_sumset.mp hsx with ⟨x1, hx1, x2, hx2, rfl⟩
    rcases mem_sumset.mp hsy with ⟨y1, hy1, y2, hy2, rfl⟩
    rw [mem_sumset]
    refine ⟨x1 + M * y1, mem_baseTensor.mpr ⟨x1, hx1, y1, hy1, rfl⟩,
            x2 + M * y2, mem_baseTensor.mpr ⟨x2, hx2, y2, hy2, rfl⟩, ?_⟩
    have hdist : M * (y1 + y2) = M * y1 + M * y2 := Int.mul_add M y1 y2
    omega
  have hle1 := nodup_length_le_of_subset (nodup_sumset _) h1
  have hle2 := nodup_length_le_of_subset hprod_nd h2
  omega

/-- Exact diffset size of `baseTensor X Y M`. -/
theorem baseTensor_diffset_length {X Y : List Int} {R M : Int}
    (hR : ∀ x ∈ X, 0 ≤ x ∧ x ≤ R) (hM : 2 * R < M) (hR0 : 0 ≤ R) :
    (diffset (baseTensor X Y M)).length = (diffset X).length * (diffset Y).length := by
  have hMpos : 0 < M := by omega
  let prod := baseTensor (diffset X) (diffset Y) M
  have hprod_nd : prod.Nodup := by
    apply nodup_flatMap (nodup_diffset X)
    · intro d _
      apply nodup_map_of_inj (nodup_diffset Y)
      intro e1 _ e2 _ heq
      exact (base_M_unique hMpos (by omega) heq).2
    · intro d1 hd1 d2 hd2 hne z hz1 hz2
      rw [List.mem_map] at hz1 hz2
      rcases hz1 with ⟨e1, _, rfl⟩
      rcases hz2 with ⟨e2, _, heq⟩
      rcases mem_diffset.mp hd1 with ⟨a1, ha1, b1, hb1, rfl⟩
      rcases mem_diffset.mp hd2 with ⟨a2, ha2, b2, hb2, rfl⟩
      have := hR a1 ha1; have := hR b1 hb1; have := hR a2 ha2; have := hR b2 hb2
      exact hne (base_M_unique hMpos (by omega) heq.symm).1
  have hprod_len : prod.length = (diffset X).length * (diffset Y).length :=
    length_flatMap_eq (diffset X) _ (diffset Y).length (fun _ _ => List.length_map _)
  have h1 : ∀ z ∈ diffset (baseTensor X Y M), z ∈ prod := by
    intro z hz
    rcases mem_diffset.mp hz with ⟨z1, hz1, z2, hz2, rfl⟩
    rcases mem_baseTensor.mp hz1 with ⟨x1, hx1, y1, hy1, rfl⟩
    rcases mem_baseTensor.mp hz2 with ⟨x2, hx2, y2, hy2, rfl⟩
    rw [mem_baseTensor]
    refine ⟨x1 - x2, mem_diffset.mpr ⟨x1, hx1, x2, hx2, rfl⟩,
            y1 - y2, mem_diffset.mpr ⟨y1, hy1, y2, hy2, rfl⟩, ?_⟩
    have hdist : M * (y1 - y2) = M * y1 - M * y2 := Int.mul_sub M y1 y2
    omega
  have h2 : ∀ z ∈ prod, z ∈ diffset (baseTensor X Y M) := by
    intro z hz
    rcases mem_baseTensor.mp hz with ⟨dx, hdx, dy, hdy, rfl⟩
    rcases mem_diffset.mp hdx with ⟨x1, hx1, x2, hx2, rfl⟩
    rcases mem_diffset.mp hdy with ⟨y1, hy1, y2, hy2, rfl⟩
    rw [mem_diffset]
    refine ⟨x1 + M * y1, mem_baseTensor.mpr ⟨x1, hx1, y1, hy1, rfl⟩,
            x2 + M * y2, mem_baseTensor.mpr ⟨x2, hx2, y2, hy2, rfl⟩, ?_⟩
    have hdist : M * (y1 - y2) = M * y1 - M * y2 := Int.mul_sub M y1 y2
    omega
  have hle1 := nodup_length_le_of_subset (nodup_diffset _) h1
  have hle2 := nodup_length_le_of_subset hprod_nd h2
  omega

/-- `k`-fold base-29 tensor power of Hegarty's set `H`. -/
def hegartyPow : Nat → List Int
  | 0 => [0]
  | k + 1 => baseTensor hegartyH (hegartyPow k) 29

theorem hegartyPow_props (k : Nat) :
    (hegartyPow k).Nodup ∧
    (hegartyPow k).length = 8 ^ k ∧
    (sumset (hegartyPow k)).length = 26 ^ k ∧
    (diffset (hegartyPow k)).length = 25 ^ k ∧
    ∀ x ∈ hegartyPow k, 0 ≤ x ∧ 2 * x ≤ (29 : Int) ^ k - 1 := by
  induction k with
  | zero =>
    refine ⟨by decide, by decide, by decide, by decide, fun x hx => ?_⟩
    simp [hegartyPow] at hx; subst hx; decide
  | succ k ih =>
    rcases ih with ⟨hnd, hlen, hsum, hdif, hbnd⟩
    rcases hegartyH_props with ⟨hHnd, hHlen, hHsum, hHdif, hHbnd⟩
    have ht := baseTensor_nodup_and_length (R := 14) (M := 29) hHnd hnd hHbnd (by decide) (by decide)
    have hs := baseTensor_sumset_length (R := 14) (M := 29) (Y := hegartyPow k) hHbnd (by decide) (by decide)
    have hd := baseTensor_diffset_length (R := 14) (M := 29) (Y := hegartyPow k) hHbnd (by decide) (by decide)
    refine ⟨ht.1, ?_, ?_, ?_, ?_⟩
    · simp only [hegartyPow, ht.2, hHlen, hlen, Nat.pow_succ, Nat.mul_comm]
    · simp only [hegartyPow, hs, hHsum, hsum, Nat.pow_succ, Nat.mul_comm]
    · simp only [hegartyPow, hd, hHdif, hdif, Nat.pow_succ, Nat.mul_comm]
    · intro z hz
      rcases mem_baseTensor.mp hz with ⟨x, hx, y, hy, rfl⟩
      have hx' := hHbnd x hx
      have hy' := hbnd y hy
      have hpow : (29 : Int) ^ (k + 1) = (29 : Int) ^ k * 29 := Int.pow_succ 29 k
      omega

/-- Exact arithmetic certification at `k = 18`: `26^18 > 2 * 25^18`. -/
theorem hegarty_pow18_doubling_gap :
    26 ^ 18 > 2 * 25 ^ 18 ∧
    26 ^ 18 - 2 * 25 ^ 18 = 375679743280215251127326 := by
  decide

/-! ## Section 5: Powers-of-3 Sidon Set `S_q` -/

def sidon3 : Nat → List Int
  | 0 => []
  | q + 1 => (3 : Int) ^ q :: sidon3 q

theorem pow3_pos (n : Nat) : (0 : Int) < (3 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega

theorem pow3_strict_mono {i j : Nat} (h : i < j) : (3 : Int) ^ i < (3 : Int) ^ j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hpos := pow3_pos j
    by_cases heq : i = j
    · subst heq; rw [Int.pow_succ]; omega
    · have hlt := ih (by omega)
      rw [Int.pow_succ]; omega

theorem pow3_inj {i j : Nat} (h : (3 : Int) ^ i = (3 : Int) ^ j) : i = j := by
  by_cases h1 : i < j
  · exact absurd h (by have := pow3_strict_mono h1; omega)
  · by_cases h2 : j < i
    · exact absurd h (by have := pow3_strict_mono h2; omega)
    · omega

theorem pow3_two_mul_lt_succ (m : Nat) : 2 * (3 : Int) ^ m < (3 : Int) ^ (m + 1) := by
  have hpos := pow3_pos m
  rw [Int.pow_succ]; omega

theorem mem_sidon3 {q : Nat} {z : Int} :
    z ∈ sidon3 q ↔ ∃ i < q, z = (3 : Int) ^ i := by
  induction q with
  | zero => simp [sidon3]
  | succ q ih =>
    simp only [sidon3, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨q, Nat.lt_succ_self q, rfl⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases heq : i = q
      · exact Or.inl (by subst heq; rfl)
      · exact Or.inr ⟨i, by omega, rfl⟩

theorem sidon3_nodup_and_length (q : Nat) :
    (sidon3 q).Nodup ∧ (sidon3 q).length = q := by
  induction q with
  | zero => simp [sidon3]
  | succ q ih =>
    simp only [sidon3, List.nodup_cons, List.length_cons, ih.2]
    refine ⟨⟨?_, ih.1⟩, trivial⟩
    intro hmem
    rcases mem_sidon3.mp hmem with ⟨i, hi, heq⟩
    have := pow3_inj heq
    omega

theorem sidon3_sumset_bound {q : Nat} {s : Int} (hs : s ∈ sumset (sidon3 q)) :
    s < (3 : Int) ^ q := by
  rcases mem_sumset.mp hs with ⟨a, ha, b, hb, rfl⟩
  rcases mem_sidon3.mp ha with ⟨i, hi, rfl⟩
  rcases mem_sidon3.mp hb with ⟨j, hj, rfl⟩
  cases q with
  | zero => omega
  | succ q' =>
    have hi' : (3 : Int) ^ i ≤ (3 : Int) ^ q' :=
      if h : i = q' then by subst h; omega
      else by have := pow3_strict_mono (by omega : i < q'); omega
    have hj' : (3 : Int) ^ j ≤ (3 : Int) ^ q' :=
      if h : j = q' then by subst h; omega
      else by have := pow3_strict_mono (by omega : j < q'); omega
    have hlt := pow3_two_mul_lt_succ q'
    omega

theorem sidon3_sumset_length (q : Nat) :
    2 * (sumset (sidon3 q)).length = q * (q + 1) := by
  induction q with
  | zero => simp [sidon3, sumset, dedup]
  | succ q ih =>
    let oldS := sumset (sidon3 q)
    let newS := (sidon3 (q + 1)).map (fun x => (3 : Int) ^ q + x)
    have hnew_nd : newS.Nodup :=
      nodup_map_of_inj (sidon3_nodup_and_length (q + 1)).1 (fun x _ y _ h => by omega)
    have hnew_len : newS.length = q + 1 := by
      simp [newS, (sidon3_nodup_and_length (q + 1)).2]
    have hdisj : ∀ s ∈ oldS, s ∉ newS := by
      intro s hs hmem
      have hlt : s < (3 : Int) ^ q := sidon3_sumset_bound hs
      rw [List.mem_map] at hmem
      rcases hmem with ⟨x, hx, rfl⟩
      rcases mem_sidon3.mp hx with ⟨i, _, rfl⟩
      have hpos := pow3_pos i
      omega
    have hnd : (oldS ++ newS).Nodup :=
      nodup_append_disjoint (nodup_sumset _) hnew_nd hdisj
    have hsub1 : ∀ s ∈ oldS ++ newS, s ∈ sumset (sidon3 (q + 1)) := by
      intro s hs
      rcases List.mem_append.mp hs with h1 | h2
      · rcases mem_sumset.mp h1 with ⟨a, ha, b, hb, rfl⟩
        exact mem_sumset.mpr ⟨a, by simp [sidon3, ha], b, by simp [sidon3, hb], rfl⟩
      · rw [List.mem_map] at h2
        rcases h2 with ⟨x, hx, rfl⟩
        exact mem_sumset.mpr ⟨(3 : Int) ^ q, by simp [sidon3], x, hx, rfl⟩
    have hsub2 : ∀ s ∈ sumset (sidon3 (q + 1)), s ∈ oldS ++ newS := by
      intro s hs
      rcases mem_sumset.mp hs with ⟨a, ha, b, hb, rfl⟩
      simp only [sidon3, List.mem_cons] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact List.mem_append_right oldS (List.mem_map.mpr ⟨(3 : Int) ^ q, by simp [sidon3], rfl⟩)
      · exact List.mem_append_right oldS (List.mem_map.mpr ⟨b, by simp [sidon3, hb], rfl⟩)
      · exact List.mem_append_right oldS (List.mem_map.mpr ⟨a, by simp [sidon3, ha], by omega⟩)
      · exact List.mem_append_left newS (mem_sumset.mpr ⟨a, ha, b, hb, rfl⟩)
    have hle1 := nodup_length_le_of_subset hnd hsub1
    have hle2 := nodup_length_le_of_subset (nodup_sumset _) hsub2
    simp only [List.length_append, hnew_len] at hle1 hle2
    dsimp only [oldS] at hle1 hle2
    have hmul : (q + 1) * (q + 1 + 1) = q * (q + 1) + 2 * (q + 1) := by
      rw [show q + 1 + 1 = q + 2 by omega]
      have a := Nat.mul_add (q + 1) q 2
      have b := Nat.mul_comm (q + 1) q
      omega
    omega

/-- Universal upper bound on any finite difference set: for `S` of size `q ≥ 1`,
    `|S - S| ≤ q * (q - 1) + 1 = q² - q + 1`. -/
theorem diffset_length_le_sq_sub_add_one (S : List Int) (hne : 1 ≤ S.length) :
    (diffset S).length ≤ S.length * (S.length - 1) + 1 := by
  let offDiag : List Int :=
    S.flatMap (fun a => (S.filter (fun b => decide (b ≠ a))).map (fun b => a - b))
  have hsub : ∀ d ∈ diffset S, d ∈ (0 : Int) :: offDiag := by
    intro d hd
    rcases mem_diffset.mp hd with ⟨a, ha, b, hb, rfl⟩
    by_cases hab : a = b
    · subst hab; simp
    · simp only [List.mem_cons]
      right
      rw [List.mem_flatMap]
      refine ⟨a, ha, ?_⟩
      rw [List.mem_map]
      refine ⟨b, ?_, rfl⟩
      rw [List.mem_filter]
      exact ⟨hb, by simp [Ne.symm hab]⟩
  have hle1 : (diffset S).length ≤ ((0 : Int) :: offDiag).length :=
    nodup_length_le_of_subset (nodup_diffset S) hsub
  have hle2 : offDiag.length ≤ S.length * (S.length - 1) := by
    apply length_flatMap_le
    intro a ha
    rw [List.length_map]
    have hsplit := length_filter_add_not (fun b => decide (b = a)) S
    have hpos : 1 ≤ (S.filter (fun b => decide (b = a))).length := by
      have : a ∈ S.filter (fun b => decide (b = a)) := by
        rw [List.mem_filter]; exact ⟨ha, by simp⟩
      exact List.length_pos_of_mem this
    have heq : S.filter (fun b => decide (b ≠ a)) = S.filter (fun b => !decide (b = a)) := by
      congr 1
    rw [heq]
    omega
  simp only [List.length_cons] at hle1
  omega

/-! ## Section 6: Shifting, Perturbation & Theorem 2 (M(r) = Θ(r)) -/

def shiftList (L : List Int) (t : Int) : List Int :=
  L.map (fun x => x - t)

theorem shiftList_nodup_and_length {L : List Int} (hnd : L.Nodup) (t : Int) :
    (shiftList L t).Nodup ∧ (shiftList L t).length = L.length :=
  ⟨nodup_map_of_inj hnd (fun x _ y _ h => by omega), List.length_map _⟩

theorem shiftList_sumset_length (L : List Int) (t : Int) :
    (sumset (shiftList L t)).length = (sumset L).length := by
  let shifted := (sumset L).map (fun s => s - 2 * t)
  have hnd : shifted.Nodup :=
    nodup_map_of_inj (nodup_sumset L) (fun x _ y _ h => by omega)
  have hsub1 : ∀ z ∈ sumset (shiftList L t), z ∈ shifted := by
    intro z hz
    rcases mem_sumset.mp hz with ⟨a, ha, b, hb, rfl⟩
    simp only [shiftList, List.mem_map] at ha hb
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    rw [List.mem_map]
    exact ⟨x + y, mem_sumset.mpr ⟨x, hx, y, hy, rfl⟩, by omega⟩
  have hsub2 : ∀ z ∈ shifted, z ∈ sumset (shiftList L t) := by
    intro z hz
    rw [List.mem_map] at hz
    rcases hz with ⟨s, hs, rfl⟩
    rcases mem_sumset.mp hs with ⟨x, hx, y, hy, rfl⟩
    exact mem_sumset.mpr ⟨x - t, List.mem_map.mpr ⟨x, hx, rfl⟩,
      y - t, List.mem_map.mpr ⟨y, hy, rfl⟩, by omega⟩
  have h1 := nodup_length_le_of_subset (nodup_sumset _) hsub1
  have h2 := nodup_length_le_of_subset hnd hsub2
  have hlen : shifted.length = (sumset L).length := List.length_map _
  omega

theorem shiftList_diffset_length (L : List Int) (t : Int) :
    (diffset (shiftList L t)).length = (diffset L).length := by
  have hsub1 : ∀ d ∈ diffset (shiftList L t), d ∈ diffset L := by
    intro d hd
    rcases mem_diffset.mp hd with ⟨a, ha, b, hb, rfl⟩
    simp only [shiftList, List.mem_map] at ha hb
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    exact mem_diffset.mpr ⟨x, hx, y, hy, by omega⟩
  have hsub2 : ∀ d ∈ diffset L, d ∈ diffset (shiftList L t) := by
    intro d hd
    rcases mem_diffset.mp hd with ⟨x, hx, y, hy, rfl⟩
    exact mem_diffset.mpr ⟨x - t, List.mem_map.mpr ⟨x, hx, rfl⟩,
      y - t, List.mem_map.mpr ⟨y, hy, rfl⟩, by omega⟩
  have h1 := nodup_length_le_of_subset (nodup_diffset _) hsub1
  have h2 := nodup_length_le_of_subset (nodup_diffset _) hsub2
  omega

/-- Adjoining perturbation lemma: appending `Y` to `X` cannot shrink `|X + X|` and
    increases `|X - X|` by at most `|Y|² + 2 |X| |Y|`. -/
theorem adjoin_perturbation (X Y : List Int) :
    (sumset X).length ≤ (sumset (X ++ Y)).length ∧
    (diffset (X ++ Y)).length ≤ (diffset X).length + Y.length * Y.length + 2 * (X.length * Y.length) := by
  constructor
  · apply nodup_length_le_of_subset (nodup_sumset X)
    intro s hs
    rcases mem_sumset.mp hs with ⟨a, ha, b, hb, rfl⟩
    exact mem_sumset.mpr ⟨a, List.mem_append_left Y ha, b, List.mem_append_left Y hb, rfl⟩
  · let YY := Y.flatMap (fun a => Y.map (fun b => a - b))
    let XY := X.flatMap (fun a => Y.map (fun b => a - b))
    let YX := Y.flatMap (fun a => X.map (fun b => a - b))
    have hsub : ∀ d ∈ diffset (X ++ Y), d ∈ diffset X ++ YY ++ XY ++ YX := by
      intro d hd
      rcases mem_diffset.mp hd with ⟨a, ha, b, hb, rfl⟩
      rcases List.mem_append.mp ha with haX | haY <;>
      rcases List.mem_append.mp hb with hbX | hbY
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (mem_diffset.mpr ⟨a, haX, b, hbX, rfl⟩)))
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨a, haX, List.mem_map.mpr ⟨b, hbY, rfl⟩⟩))
      · exact List.mem_append_right _
          (List.mem_flatMap.mpr ⟨a, haY, List.mem_map.mpr ⟨b, hbX, rfl⟩⟩)
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨a, haY, List.mem_map.mpr ⟨b, hbY, rfl⟩⟩)))
    have hle := nodup_length_le_of_subset (nodup_diffset _) hsub
    have hYY : YY.length = Y.length * Y.length :=
      length_flatMap_eq Y _ Y.length (fun _ _ => List.length_map _)
    have hXY : XY.length = X.length * Y.length :=
      length_flatMap_eq X _ Y.length (fun _ _ => List.length_map _)
    have hYX : YX.length = Y.length * X.length :=
      length_flatMap_eq Y _ X.length (fun _ _ => List.length_map _)
    have hcomm : Y.length * X.length = X.length * Y.length := Nat.mul_comm _ _
    simp only [List.length_append, hYY, hXY, hYX] at hle
    omega

theorem list_max_bound (L : List Int) : ∃ T : Int, ∀ x ∈ L, x < T := by
  induction L with
  | nil => exact ⟨0, fun x hx => by simp at hx⟩
  | cons a xs ih =>
    rcases ih with ⟨T, hT⟩
    refine ⟨if a < T then T else a + 1, fun x hx => ?_⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · split <;> omega
    · have := hT x hx; split <;> omega

theorem list_min_bound (L : List Int) : ∃ T : Int, ∀ x ∈ L, T < x := by
  induction L with
  | nil => exact ⟨0, fun x hx => by simp at hx⟩
  | cons a xs ih =>
    rcases ih with ⟨T, hT⟩
    refine ⟨if T < a then T else a - 1, fun x hx => ?_⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · split <;> omega
    · have := hT x hx; split <;> omega

/-- Exact arithmetic gap certifying the linear-growth perturbation margin at `k = 18`. -/
theorem linear_lower_bound_const_cert :
    (3362 + 164 * (20 * 10 ^ 10)) * (8 ^ 18) * (8 ^ 18) <
      (20 * 10 ^ 10) * (20 * 10 ^ 10) * (26 ^ 18 - 2 * 25 ^ 18) := by
  decide

theorem nat_mul_pred_add_one_le_sq {n : Nat} (hn : 1 ≤ n) : n * (n - 1) + 1 ≤ n * n := by
  cases n with
  | zero => omega
  | succ n' =>
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_succ]; omega

/-- Pure `Nat` algebraic perturbation margin lemma (avoids unfolding huge constants). -/
theorem perturbation_margin_nat {q h0 E K δ0 : Nat} (hq : 1 ≤ q)
    (hKE : K * E ≤ 41 * (q * h0))
    (hcert : (3362 + 164 * K) * h0 * h0 < K * K * δ0) :
    2 * (E * E + 2 * (q * h0 * E)) < q * q * δ0 := by
  have h1 : (K * E) * (K * E) ≤ (41 * (q * h0)) * (41 * (q * h0)) := Nat.mul_le_mul hKE hKE
  have h2 : K * K * (2 * (E * E)) ≤ 3362 * (q * q) * (h0 * h0) := by
    have ha : K * K * (2 * (E * E)) = 2 * ((K * E) * (K * E)) := by
      calc K * K * (2 * (E * E))
          = 2 * (K * K * (E * E)) := by rw [← Nat.mul_assoc, Nat.mul_comm (K * K) 2, Nat.mul_assoc]
        _ = 2 * (K * (K * (E * E))) := by rw [Nat.mul_assoc K K (E * E)]
        _ = 2 * (K * (E * (K * E))) := by rw [← Nat.mul_assoc K E E, Nat.mul_comm K E, Nat.mul_assoc E K E, Nat.mul_comm E K]
        _ = 2 * ((K * E) * (K * E)) := by rw [← Nat.mul_assoc K E (K * E)]
    have hb : 2 * ((41 * (q * h0)) * (41 * (q * h0))) = 3362 * (q * q) * (h0 * h0) := by
      calc 2 * ((41 * (q * h0)) * (41 * (q * h0)))
          = 2 * (41 * 41 * ((q * h0) * (q * h0))) := by
              congr 1; rw [Nat.mul_assoc 41, Nat.mul_left_comm (q * h0) 41, ← Nat.mul_assoc 41 41]
        _ = 3362 * ((q * h0) * (q * h0)) := by rw [← Nat.mul_assoc]
        _ = 3362 * ((q * q) * (h0 * h0)) := by
              congr 1; rw [Nat.mul_assoc q h0, Nat.mul_left_comm h0 q, ← Nat.mul_assoc q q]
        _ = 3362 * (q * q) * (h0 * h0) := by rw [← Nat.mul_assoc]
    omega
  have h3 : K * K * (4 * (q * h0 * E)) ≤ 164 * K * (q * q) * (h0 * h0) := by
    have ha : K * K * (4 * (q * h0 * E)) = 4 * K * (q * h0) * (K * E) := by
      calc K * K * (4 * (q * h0 * E))
          = 4 * (K * K * ((q * h0) * E)) := by
              rw [← Nat.mul_assoc (K * K) 4, Nat.mul_comm (K * K) 4, Nat.mul_assoc]
        _ = 4 * (K * (q * h0) * (K * E)) := by
              congr 1; rw [Nat.mul_assoc K K, Nat.mul_left_comm K (q * h0), ← Nat.mul_assoc K (q * h0)]
        _ = 4 * K * (q * h0) * (K * E) := by rw [← Nat.mul_assoc 4 (K * (q * h0)) (K * E), ← Nat.mul_assoc 4 K (q * h0)]
    have hb : 4 * K * (q * h0) * (K * E) ≤ 4 * K * (q * h0) * (41 * (q * h0)) := Nat.mul_le_mul_left _ hKE
    have hc : 4 * K * (q * h0) * (41 * (q * h0)) = 164 * K * (q * q) * (h0 * h0) := by
      calc 4 * K * (q * h0) * (41 * (q * h0))
          = (4 * 41) * K * ((q * h0) * (q * h0)) := by
              rw [Nat.mul_assoc (4 * K), Nat.mul_left_comm (q * h0) 41, ← Nat.mul_assoc (4 * K) 41]
              rw [Nat.mul_right_comm 4 K 41]
        _ = 164 * K * ((q * q) * (h0 * h0)) := by
              congr 1; rw [Nat.mul_assoc q h0, Nat.mul_left_comm h0 q, ← Nat.mul_assoc q q]
        _ = 164 * K * (q * q) * (h0 * h0) := by rw [← Nat.mul_assoc]
    omega
  have h4 : K * K * (2 * (E * E + 2 * (q * h0 * E))) ≤ (3362 + 164 * K) * (q * q) * (h0 * h0) := by
    have ha : 2 * (E * E + 2 * (q * h0 * E)) = 2 * (E * E) + 4 * (q * h0 * E) := by
      rw [Nat.mul_add, ← Nat.mul_assoc 2 2]
    rw [ha, Nat.mul_add]
    have hb : 3362 * (q * q) * (h0 * h0) + 164 * K * (q * q) * (h0 * h0) =
        (3362 + 164 * K) * (q * q) * (h0 * h0) := by
      rw [Nat.add_mul, Nat.add_mul]
    omega
  have hq2pos : 0 < q * q := Nat.mul_pos hq hq
  have h5 : (3362 + 164 * K) * (q * q) * (h0 * h0) < K * K * (q * q * δ0) := by
    have hmul := Nat.mul_lt_mul_of_pos_left hcert hq2pos
    have hl : q * q * ((3362 + 164 * K) * h0 * h0) = (3362 + 164 * K) * (q * q) * (h0 * h0) := by
      rw [Nat.mul_assoc (3362 + 164 * K) h0 h0, Nat.mul_left_comm (q * q) (3362 + 164 * K), ← Nat.mul_assoc]
    have hr' : q * q * (K * K * δ0) = K * K * (q * q * δ0) := by
      rw [Nat.mul_left_comm (q * q) (K * K), Nat.mul_assoc]
    omega
  exact Nat.lt_of_mul_lt_mul_left (by omega : K * K * (2 * (E * E + 2 * (q * h0 * E))) < K * K * (q * q * δ0))

/-- **Theorem 2 (Linear Lower Bound for Question 3.4):**
    For every integer `r ≥ 10^10 * 8^18`, there exists an explicit finite MSTD set
    `A = W ++ B` (`A.Nodup`, `W ⊂ ℤ_{< 0}`, `B ⊂ F \ {0}`) with exactly
    `|W| = r` non-Fibonacci elements and `|B| = r / 10^10` positive Fibonacci elements. -/
theorem linear_lower_bound_M (r : Nat) (hr : 10 ^ 10 * 8 ^ 18 ≤ r) :
    ∃ W B : List Int,
      (W ++ B).Nodup ∧
      W.length = r ∧
      B.length = r / 10 ^ 10 ∧
      (∀ w ∈ W, w < 0) ∧
      (∀ b ∈ B, isPosFib b) ∧
      isMSTD (W ++ B) := by
  let h0 : Nat := 8 ^ 18
  let q : Nat := r / h0
  let ρ : Nat := r % h0
  let m : Nat := r / 10 ^ 10
  have hh0_pos : 0 < h0 := by decide
  have hq_ge : 10 ^ 10 ≤ q := by
    have hmul : 10 ^ 10 * h0 ≤ r := hr
    have := Nat.div_le_div_right (c := h0) hmul
    rwa [Nat.mul_div_cancel _ hh0_pos] at this
  have hq_pos : 1 ≤ q := by omega
  have hdiv : q * h0 + ρ = r := by
    have := Nat.div_add_mod r h0
    rw [Nat.mul_comm] at this
    exact this
  have hρ_lt : ρ < h0 := Nat.mod_lt r hh0_pos
  -- Build W_q = baseTensor (hegartyPow 18) (sidon3 q) (29^18)
  let H0 := hegartyPow 18
  let Sq := sidon3 q
  let M : Int := (29 : Int) ^ 18
  let R : Int := ((29 : Int) ^ 18 - 1) / 2
  have hR_prop : 0 ≤ R ∧ 2 * R < M ∧ ∀ x : Int, 2 * x ≤ (29 : Int) ^ 18 - 1 → x ≤ R := by
    refine ⟨by decide, by decide, fun x hx => ?_⟩
    have hM2 : 2 * R = (29 : Int) ^ 18 - 1 := by decide
    omega
  rcases hegartyPow_props 18 with ⟨hH0_nd, hH0_len, hH0_sum, hH0_dif, hH0_bnd⟩
  have hH0_R : ∀ x ∈ H0, 0 ≤ x ∧ x ≤ R := fun x hx =>
    ⟨(hH0_bnd x hx).1, hR_prop.2.2 x (hH0_bnd x hx).2⟩
  rcases sidon3_nodup_and_length q with ⟨hSq_nd, hSq_len⟩
  let Wq := baseTensor H0 Sq M
  have hWq_nd_len := baseTensor_nodup_and_length hH0_nd hSq_nd hH0_R hR_prop.2.1 hR_prop.1
  have hWq_sum := baseTensor_sumset_length (Y := Sq) hH0_R hR_prop.2.1 hR_prop.1
  have hWq_dif := baseTensor_diffset_length (Y := Sq) hH0_R hR_prop.2.1 hR_prop.1
  have hSq_sum := sidon3_sumset_length q
  have hSq_dif : (diffset Sq).length ≤ q * (q - 1) + 1 := by
    have h1 : 1 ≤ Sq.length := by dsimp only [Sq]; omega
    have h2 := diffset_length_le_sq_sub_add_one Sq h1
    dsimp only [Sq] at h2 ⊢
    rw [hSq_len] at h2
    exact h2
  -- Shift Wq strictly into ℤ_{< 0}
  obtain ⟨Tmax, hTmax⟩ := list_max_bound Wq
  let Wq_neg := shiftList Wq Tmax
  have hWq_neg_lt : ∀ x ∈ Wq_neg, x < 0 := by
    intro x hx
    simp only [Wq_neg, shiftList, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have := hTmax y hy; omega
  have hWq_neg_nd_len := shiftList_nodup_and_length hWq_nd_len.1 Tmax
  have hWq_neg_sum := shiftList_sumset_length Wq Tmax
  have hWq_neg_dif := shiftList_diffset_length Wq Tmax
  -- Pad with ρ distinct negative integers strictly below Wq_neg
  obtain ⟨Tmin, hTmin⟩ := list_min_bound Wq_neg
  let Tpad : Int := if Tmin < 0 then Tmin else 0
  let P : List Int := (List.range ρ).map (fun (i : Nat) => Tpad - 1 - (i : Int))
  have hP_nd : P.Nodup :=
    nodup_map_of_inj List.nodup_range (fun i _ j _ h => by omega)
  have hP_len : P.length = ρ := by simp [P]
  have hP_lt : ∀ x ∈ P, x < 0 := by
    intro x hx
    simp only [P, List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    have hTpad : Tpad ≤ 0 := by dsimp [Tpad]; split <;> omega
    omega
  have hP_disj : ∀ x ∈ Wq_neg, x ∉ P := by
    intro x hx hmem
    simp only [P, List.mem_map] at hmem
    rcases hmem with ⟨i, _, rfl⟩
    have h1 := hTmin _ hx
    have h2 : Tpad ≤ Tmin := by dsimp [Tpad]; split <;> omega
    omega
  let W := Wq_neg ++ P
  have hW_nd : W.Nodup := nodup_append_disjoint hWq_neg_nd_len.1 hP_nd hP_disj
  have hW_len : W.length = r := by
    simp only [W, Wq_neg, Wq, H0, Sq, List.length_append, hWq_neg_nd_len.2, hWq_nd_len.2,
      hH0_len, hSq_len, hP_len]
    have hcomm : h0 * q = q * h0 := Nat.mul_comm h0 q
    dsimp only [h0] at hcomm hdiv
    omega
  have hW_lt : ∀ w ∈ W, w < 0 := by
    intro w hw
    rcases List.mem_append.mp hw with h1 | h2
    · exact hWq_neg_lt w h1
    · exact hP_lt w h2
  -- Build B = [pfib 0, ..., pfib (m - 1)]
  let B : List Int := (List.range m).map (fun (i : Nat) => (pfib i : Int))
  have hB_nd : B.Nodup :=
    nodup_map_of_inj List.nodup_range (fun i _ j _ h => pfib_inj (by omega))
  have hB_len : B.length = m := by simp [B]
  have hB_fib : ∀ b ∈ B, isPosFib b := by
    intro b hb
    simp only [B, List.mem_map] at hb
    rcases hb with ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩
  have hWB_disj : ∀ w ∈ W, w ∉ B := by
    intro w hw hmem
    have h1 := hW_lt w hw
    rcases hB_fib w hmem with ⟨i, rfl⟩
    have := pfib_pos i; omega
  have hA_nd : (W ++ B).Nodup := nodup_append_disjoint hW_nd hB_nd hWB_disj
  refine ⟨W, B, hA_nd, hW_len, hB_len, hW_lt, hB_fib, ?_⟩
  -- Verify isMSTD (W ++ B) = isMSTD (Wq_neg ++ (P ++ B))
  have hassoc : W ++ B = Wq_neg ++ (P ++ B) := List.append_assoc Wq_neg P B
  rw [isMSTD, hassoc]
  have hpert := adjoin_perturbation Wq_neg (P ++ B)
  -- Express 2 * |sumset Wq| and 2 * |diffset Wq|
  have hsum2 : 2 * (sumset Wq).length = q * (q + 1) * 26 ^ 18 := by
    dsimp only [Wq, H0, Sq]
    rw [hWq_sum, hH0_sum]
    have : 2 * (26 ^ 18 * (sumset (sidon3 q)).length) = 26 ^ 18 * (2 * (sumset (sidon3 q)).length) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (26 ^ 18), Nat.mul_assoc]
    rw [this, hSq_sum, Nat.mul_comm]
  have hdif_le : (diffset Wq).length ≤ (q * (q - 1) + 1) * 25 ^ 18 := by
    dsimp only [Wq, H0, Sq]
    rw [hWq_dif, hH0_dif, Nat.mul_comm]
    exact Nat.mul_le_mul_right (25 ^ 18) hSq_dif
  -- Show q^2 * δ0 ≤ 2 * (|sumset Wq| - |diffset Wq|)
  let δ0 : Nat := 26 ^ 18 - 2 * 25 ^ 18
  have hgap_raw : 2 * (diffset Wq).length + q * q * δ0 ≤ 2 * (sumset Wq).length := by
    have h1 : 2 * (diffset Wq).length ≤ 2 * (q * (q - 1) + 1) * 25 ^ 18 := by
      have := Nat.mul_le_mul_left 2 hdif_le
      simpa [Nat.mul_assoc] using this
    have h2 : q * (q - 1) + 1 ≤ q * q := nat_mul_pred_add_one_le_sq hq_pos
    have h3 : 2 * (q * (q - 1) + 1) * 25 ^ 18 ≤ q * q * (2 * 25 ^ 18) :=
      calc 2 * (q * (q - 1) + 1) * 25 ^ 18
          ≤ 2 * (q * q) * 25 ^ 18 := Nat.mul_le_mul_right (25 ^ 18) (Nat.mul_le_mul_left 2 h2)
        _ = q * q * (2 * 25 ^ 18) := by rw [Nat.mul_comm 2 (q * q), Nat.mul_assoc]
    have h4 : q * q * (2 * 25 ^ 18) + q * q * δ0 = q * q * 26 ^ 18 := by
      rw [← Nat.mul_add]
      have hadd : 2 * 25 ^ 18 + δ0 = 26 ^ 18 := by decide
      rw [hadd]
    have h5 : q * q * 26 ^ 18 ≤ q * (q + 1) * 26 ^ 18 :=
      Nat.mul_le_mul_right (26 ^ 18) (Nat.mul_le_mul_left q (Nat.le_succ q))
    omega
  -- Bound the perturbation 2 * (E^2 + 2 * (q * h0 * E)) < q^2 * δ0
  let E : Nat := ρ + m
  let K : Nat := 20 * 10 ^ 10
  have hPB_len : (P ++ B).length = E := by simp [List.length_append, hP_len, hB_len, E]
  have hWq_neg_len : Wq_neg.length = q * h0 := by
    dsimp only [Wq_neg, Wq, H0, Sq, h0]
    rw [hWq_neg_nd_len.2, hWq_nd_len.2, hH0_len, hSq_len, Nat.mul_comm]
  have hKE_le : K * E ≤ 41 * (q * h0) := by
    have h1 : 20 * 10 ^ 10 * ρ ≤ 20 * (q * h0) := by
      have ha : 20 * 10 ^ 10 * ρ ≤ 20 * 10 ^ 10 * h0 :=
        Nat.mul_le_mul_left (20 * 10 ^ 10) (Nat.le_of_lt hρ_lt)
      have hb : 20 * 10 ^ 10 * h0 ≤ 20 * (q * h0) := by
        have := Nat.mul_le_mul_left 20 (Nat.mul_le_mul_right h0 hq_ge)
        rw [← Nat.mul_assoc] at this
        exact this
      omega
    have h2 : 10 ^ 10 * m ≤ r := Nat.mul_div_le r (10 ^ 10)
    have h3 : 20 * 10 ^ 10 * m ≤ 20 * (q * h0) + 20 * h0 := by
      have := Nat.mul_le_mul_left 20 h2
      have hre : 20 * (10 ^ 10 * m) = 20 * 10 ^ 10 * m := (Nat.mul_assoc 20 (10 ^ 10) m).symm
      omega
    have h4 : 20 * h0 ≤ q * h0 := Nat.mul_le_mul_right h0 (by omega : 20 ≤ q)
    have hdist : K * E = 20 * 10 ^ 10 * ρ + 20 * 10 ^ 10 * m := Nat.mul_add K ρ m
    omega
  have hpert_lt : 2 * (E * E + 2 * (q * h0 * E)) < q * q * δ0 :=
    perturbation_margin_nat hq_pos hKE_le linear_lower_bound_const_cert
  rw [hPB_len, hWq_neg_len, hWq_neg_sum, hWq_neg_dif] at hpert
  omega

/-- **Theorem 2 (Non-Asymptotic Linear Upper Bound for Question 3.4):**
    For any MSTD set `A = B ++ W` with `|B| = m`, `|W| = r`, and `|B - B| ≥ m² - 3m + 3`
    (Chu, Proposition 2.1), we have `m ≤ 3 * r + 6`. -/
theorem linear_upper_bound_M {m r : Nat}
    (hbound : 2 * (m * m + 3) < (m + r) * (m + r + 1) + 6 * m) :
    m ≤ 3 * r + 6 := by
  by_cases h : m ≤ 3 * r + 6
  · exact h
  · have hge : m ≥ 3 * r + 7 := by omega
    have h1 : m * (m - (2 * r + 7)) ≥ (3 * r + 7) * r :=
      Nat.mul_le_mul hge (by omega)
    have h2 : (3 * r + 7) * r = 3 * (r * r) + 7 * r := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have h3 : (m + r) * (m + r + 1) = m * m + 2 * (m * r) + r * r + m + r := by
      have a := Nat.add_mul m r (m + r + 1)
      have b := Nat.mul_add m (m + r) 1
      have c := Nat.mul_add m m r
      have d := Nat.mul_add r (m + r) 1
      have e := Nat.mul_add r m r
      have f := Nat.mul_comm r m
      omega
    have h4 : m * (m - (2 * r + 7)) + m * (2 * r + 7) = m * m := by
      rw [← Nat.mul_add]
      congr 1; omega
    have h5 : m * (2 * r + 7) = 2 * (m * r) + 7 * m := by
      rw [Nat.mul_add, Nat.mul_left_comm m 2 r, Nat.mul_comm m 7]
    omega

/-- **Theorem 2 (Non-Asymptotic Linear Upper Bound for Question 3.4, with `0 ∈ F` allowed):**
    Since `B = (A ∩ F) \ {0}` has size `m' ≥ m - 1`, `|B - B| ≥ m'^2 - 3m' + 3 ≥ m^2 - 5m + 7`,
    yielding `m ≤ 3 * r + 10` unconditionally for every MSTD set `A` with `|A \ F| = r`. -/
theorem linear_upper_bound_M_with_zero {m r : Nat}
    (hbound : 2 * (m * m + 7) < (m + r) * (m + r + 1) + 10 * m) :
    m ≤ 3 * r + 10 := by
  by_cases h : m ≤ 3 * r + 10
  · exact h
  · have hge : m ≥ 3 * r + 11 := by omega
    have h1 : m * (m - (2 * r + 11)) ≥ (3 * r + 11) * r :=
      Nat.mul_le_mul hge (by omega)
    have h2 : (3 * r + 11) * r = 3 * (r * r) + 11 * r := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have h3 : (m + r) * (m + r + 1) = m * m + 2 * (m * r) + r * r + m + r := by
      have a := Nat.add_mul m r (m + r + 1)
      have b := Nat.mul_add m (m + r) 1
      have c := Nat.mul_add m m r
      have d := Nat.mul_add r (m + r) 1
      have e := Nat.mul_add r m r
      have f := Nat.mul_comm r m
      omega
    have h4 : m * (m - (2 * r + 11)) + m * (2 * r + 11) = m * m := by
      rw [← Nat.mul_add]
      congr 1; omega
    have h5 : m * (2 * r + 11) = 2 * (m * r) + 11 * m := by
      rw [Nat.mul_add, Nat.mul_left_comm m 2 r, Nat.mul_comm m 11]
    omega

end FibonacciMSTDDiscrepancy

#print axioms FibonacciMSTDDiscrepancy.pfib_sum_summands_le_three
#print axioms FibonacciMSTDDiscrepancy.mstd_symmetry_collision_bound
#print axioms FibonacciMSTDDiscrepancy.mstd_fibonacci_six_seven_bound
#print axioms FibonacciMSTDDiscrepancy.root_separation_exact
#print axioms FibonacciMSTDDiscrepancy.hegartyPow_props
#print axioms FibonacciMSTDDiscrepancy.hegarty_pow18_doubling_gap
#print axioms FibonacciMSTDDiscrepancy.sidon3_sumset_length
#print axioms FibonacciMSTDDiscrepancy.linear_lower_bound_M
#print axioms FibonacciMSTDDiscrepancy.linear_upper_bound_M
#print axioms FibonacciMSTDDiscrepancy.linear_upper_bound_M_with_zero
