# Verification & Fidelity Audit: Result #19 (`byun-poznanovic-glasby-paseman-log-concavity`)

**Author:** Rajath Gadagkar  
**Target Preprint:** Seok Hyun Byun and Svetlana Poznanović, *Unimodality and log-concavity of generalized Glasby-Paseman sequences*, [arXiv:2604.14639v1](https://arxiv.org/abs/2604.14639) (`math.CO`, April 16, 2026), Conjecture 1.1.  
**Diagram:** [`assets/glasby_paseman_log_concavity.svg`](../../assets/glasby_paseman_log_concavity.svg)

---

## 1. Statement Fidelity

| Aspect | Source Preprint (`arXiv:2604.14639v1`, Eq. 1.4 & Conjecture 1.1) | Formalization & Proof |
| :--- | :--- | :--- |
| Generalized sequence | $g_{m, \ell, a}(r) = \sum_{i=0}^r \binom{m}{i}^\ell a^{\ell i} / \sum_{i=0}^r \binom{r}{i}^\ell a^{\ell i}$ | Exact homogenized form `Nl m l r u v / D2 r u v` with $x = a^2 = u/v > 0$ |
| Conjecture 1.1(a)–(b) for $\ell = 2$ | Unimodality for all $m \ge 1, a > 0$; log-concavity for all sufficiently large $m$ | Proved **strictly log-concave** (hence unimodal) for **all** $m \ge 1$ and **all** $a \in \mathbb{R}_+$ (zero exceptions) |
| Finite-$m$ exceptions for $\ell \ge 5$ | Conjecture 1.1(b) allows finitely many small-$m$ exceptions for general $\ell$ | Exact denominator failure proved for all $\ell \ge 5$ (`denom_l5_not_log_convex`) and $m = 3$ failure for all $\ell \ge 8$ (`finite_m_failure_l8`) |

## 2. Lean 4 Kernel & Axiom Audit

- **File:** `GlasbyPasemanLogConcavity.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0` (pure Lean 4 core, zero Mathlib)
- **Forbidden constructs:** `0` occurrences of `sorry`, `admit`, `native_decide`, or custom `axiom`
- **Axioms used:** Standard Lean axioms only (`propext`, `Quot.sound`)
- **Verified theorems:**
  - `D2_three_term_rec` — Exact homogenized Legendre 3-term recurrence for all $r \ge 1$ and all $u, v \in \mathbb{Z}$
  - `D2_strict_log_convex` — Theorem 1: $D_2(r; u, v)^2 < D_2(r-1; u, v) D_2(r+1; u, v)$ for all $r \ge 1$ and $u, v > 0$
  - `Nl_strict_log_concave` — Theorem 2: $N_\ell(m, r-1) N_\ell(m, r+1) < N_\ell(m, r)^2$ for all $m \ge 2, \ell \ge 1, 1 \le r < m, u, v > 0$
  - `glasby_paseman_l2_strict_log_concave` — Theorem 3: cleared-denominator strict log-concavity of $g_{m, 2, a}(r)$ for all $m \ge 2, 1 \le r < m, u, v > 0$
  - `denom_l5_not_log_convex` & `finite_m_failure_l8` — Theorem 4: exact failure thresholds for $\ell \ge 5$ and $\ell \ge 8$

## 3. Independent Python 3 Verification (`verify.py`)

Zero third-party dependencies (exact `int` and `fractions.Fraction` arithmetic):
- `[1/5]` Verifies the 3-term recurrence, Legendre–Turán identity, Pascal growth bound, and coefficientwise nonnegativity of $T_r(x)$ for $r = 1..25$.
- `[2/5]` Verifies strict log-concavity and unimodality of $g_{m, 2, a}(r)$ across $192$ exact rational sequences ($m = 2..25$, $8$ values of $a \in [1/10, 10]$).
- `[3/5]` Verifies strict log-concavity of $N_\ell(m, r; a)$ for $\ell = 1..6$, $a \in \{1/2, 1, 2\}$, $m = 2..15$.
- `[4/5]` Confirms $D_\ell(2; 1)^2 > D_\ell(1; 1) D_\ell(3; 1)$ iff $\ell \ge 5$, $g_{3, \ell, 1}$ fails log-concavity at $r = 2$ iff $\ell \ge 8$, and $m = 5, r = 4$ fails for $\ell \in \{6, 7\}$.
- `[5/5]` Verifies the algebraic kernel identity $(r+1)AC + AB + BC = (r-1)B^2$ across all $525$ pairs $(r, k)$ with $r \le 30$.
