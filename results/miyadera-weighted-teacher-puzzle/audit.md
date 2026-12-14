# Verification & Audit Report — Result #30

**Problem:** Conjecture 8.1 of Ryohei Miyadera, *A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle*, `arXiv:2612.00079v1` (`math.CO`, November 30, 2026).

**Outcome:** **Disproved unconditionally** via two explicit, strictly increasing nonnegative weights:
- **Theorem 1:** $w(d) = 2^{d^2}$ fails Conjecture 8.1 for every $n = 3m + 2 \ge 11$ ($D_{3k}^w(n) < 0$ for all $1 \le k \le m$ and $D_i^w(n) > 0$ for all $3 \nmid i$).
- **Theorem 2:** $w(d) = 10^d$ satisfies $D_6^w(n) < 0$ for **every** integer $n \ge 16$ (all three residue classes modulo $3$, zero gaps).

---

## 1. Statement Fidelity Audit

Checked verbatim against `https://arxiv.org/html/2612.00079v1`:
- **Section 2.1 (Weighted teachers):** *"Let $w$ be a nonnegative function on the positive integers. A $w$-teacher chooses $\varepsilon \in A_n$ with $d(\varepsilon) > 0$ with probability proportional to $w(d(\varepsilon))$. The original teacher is the $w$-teacher with $w \equiv 1$, and the proportional teacher is the one with $w(d) = d$."*
- **Conjecture 8.1 (verbatim):** *"For every weight $w \ge 0$ which is not identically zero there is $n_0(w)$ such that the optimal strategy against the $w$-teacher is (1) for every $n \ge n_0(w)$ for which $D_i^w(n)$ is not identically zero in $i$."*
- **Strategy (1):** $\mathrm{T}, \mathrm{T}, \mathrm{F}, \mathrm{T}, \dots, \mathrm{T}, \mathrm{F}, \mathrm{T}, \mathrm{T}$ (False exclusively at positions $3$ and $n - 2$).
- **Non-degeneracy check:** Both counterexamples explicitly establish that $D_i^w(n)$ is not identically zero in $i$ (for Theorem 1, $D_6^w(n) < 0$ and $D_1^w(n) > 0$; for Theorem 2, $D_6^w(n) < 0$ directly implies $D_i^w(n) \not\equiv 0$).
- **No prior resolution:** Checked `aixiv.online` and web search prior to authoring; zero prior resolutions found.

---

## 2. Lean 4 Kernel & Axiom Audit

**File:** `results/miyadera-weighted-teacher-puzzle/WeightedTeacherCounterexample.lean`
**Toolchain:** `leanprover/lean4:v4.36.0` (pure core, zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`).

Command run:
```bash
lean results/miyadera-weighted-teacher-puzzle/WeightedTeacherCounterexample.lean
```

Exact `#print axioms` output:
```text
'WeightedTeacher.theorem1_superexp_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeightedTeacher.corollary1_superexp_refutation' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeightedTeacher.theorem2_exp10_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeightedTeacher.theorem2_not_identically_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Scope of formalization (exact match with paper.tex):**
- `admissibleList n` enumerates $A_n$ via the 4-state run-length automaton (`p1`, `p2`, `m1`, `m2`), proved duplicate-free in `admissibleList_nodup` and bounded by $2^n$ in `admissibleList_length_le`.
- `theorem1_superexp_signs` and `corollary1_superexp_refutation` prove Theorem 1 end-to-end directly on `weightedD wSuperExp`.
- `cone_invariance_and_bounds`, `vecU_cone_and_growth`, `contSum_eq_vecU`, `totalSum6_eq_v6Dot`, `theorem2_exp10_neg`, and `theorem2_not_identically_zero` prove Theorem 2 end-to-end directly on `weightedD wExp10` for every $n \ge 16$.
- Remark 5 (numerical exponential threshold $\lambda_c \approx 3.5486$) is explicitly marked as numerical and not formalized in Lean.

---

## 3. Independent Python 3 Verification Audit

**File:** `results/miyadera-weighted-teacher-puzzle/verify.py` (standalone, zero external dependencies).

Checks executed and passed (`ALL CHECKS PASSED.`, exit code 0):
1. Brute-force enumeration of $A_n$ for $n = 1, \dots, 18$ confirming $|A_n| = 2 F_{n+1}$ (Miyadera Lemma 2.2).
2. Exact brute-force verification of Theorem 1 ($w(d) = 2^{d^2}$) at $n = 8, 11, 14, 17$ (unique maximizer $\varepsilon^*$, exact sign pattern $D_i^w(n) < 0 \iff 3 \mid i$).
3. Exact brute-force verification of Theorem 2 ($w(d) = 10^d$) for $n = 7, \dots, 18$, matching $10^n S_6(10, n) = 10000 (v_6 \cdot U_{n-6})$ identically and confirming $D_6^w(n) < 0$ for $n = 16, 17, 18$ (and indeed for all $n \ge 11$).
4. Exact rational-arithmetic verification of Lemma 2.1 ($A^3(\mathcal{K}) \subseteq \mathcal{K}$, $(A^3 u)_2 \ge 11180 u_2 > 8000 u_2$, $v_6 \cdot u \le -717.04 u_2 < -700 u_2$) over all extreme rays of $\mathcal{K}$.
5. Exact base-case check of $U_{10}, U_{11}, U_{12} \in \mathcal{K}$ with growth margins $4.73\times, 7.00\times, 4.30\times$.
6. Numerical computation of the exponential phase transition $\lambda_c \approx 3.548594534914$.
