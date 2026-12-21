# Verification & Audit Report: Zindulka Problem 4 (`arXiv:2612.06707v1`)

**Date:** 2026-12-21  
**Author:** Rajath Gadagkar  
**Source Preprint:** Mikuláš Zindulka, *Counting representations in a rational base with unbounded digits*, [arXiv:2612.06707v1](https://arxiv.org/abs/2612.06707) (December 4, 2026), Section 6, **Problem 4**.

---

## 1. Statement Fidelity Audit

- **Verbatim Problem Statement (Section 6, Problem 4):** *"Characterize the quadratic integers $\beta > 1$ such that $b_\beta(\mathbb{N}_0[\beta]) = \mathbb{N}$."*
- **Definitions Checked:**
  - $\mathbb{N} = \{1, 2, 3, \dots\}$ and $\mathbb{N}_0 = \{0, 1, 2, \dots\}$.
  - $b_\beta(\alpha)$ counts distinct finite representations $\alpha = \sum_{k=0}^m c_k \beta^k$ with $c_k \in \mathbb{N}_0$ (normalized without trailing zeros).
  - Quadratic integer $\beta > 1$ has minimal polynomial $x^2 - a x + b = 0$ with $a, b \in \mathbb{Z}$, $a^2 - 4b > 0$ non-square, and Galois conjugate $\beta' = a - \beta$.
  - Prior literature (Kala–Zindulka, *Ramanujan J.* 64 (2024), 537–551, Theorem 2) proved $b_\beta(\mathbb{N}_0[\beta]) = \mathbb{N}$ for $\beta, \beta' > 1$ with $\min(\beta, \beta') < 2$.
  - Our Theorem 1 resolves the entire negative-conjugate regime $-\beta \le \beta' < 0$ ($a \ge 0, b < 0$) negatively with a super-polynomial sparsity bound $o(x^\varepsilon)$, and our Theorem 2 resolves the first infinite two-parameter family ($b \ge 3, b + 2 \le a \le 2b - 1$) inside the previously open regime $0 < \beta' < 1$ affirmatively.
- **No Unintended Scope Overclaim:** We explicitly state that the remaining cases ($0 < \beta' < 1$ with $b \in \{1, 2\}$ or $a \ge 2b$, and $\beta' > 2$) remain open.

---

## 2. Lean 4 Kernel & Axiom Audit

- **Toolchain:** `leanprover/lean4:v4.36.0` (pure Lean 4 core, zero Mathlib dependencies).
- **Command:** `lean results/zindulka-quadratic-base-surjectivity/QuadraticBaseSurjectivity.lean`
- **Exit Code:** `0` (zero errors, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`).
- **Axiom Check (`#print axioms`):**
  ```text
  'ZindulkaProblem4.balanced_pair_reduction' depends on axioms: [propext, Quot.sound]
  'ZindulkaProblem4.sparsity_box_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ZindulkaProblem4.sqrt_d_box_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ZindulkaProblem4.three_omitted_sqrt2' depends on axioms: [propext, Quot.sound]
  'ZindulkaProblem4.golden_six_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ZindulkaProblem4.golden_u_le_1_subset' depends on axioms: [propext, Quot.sound]
  'ZindulkaProblem4.golden_v_le_2_subset' depends on axioms: [propext, Quot.sound]
  'ZindulkaProblem4.root_bracketing_int' depends on axioms: [propext, Quot.sound]
  'ZindulkaProblem4.unique_rep_sum_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ZindulkaProblem4.alpha_n_exact_representations' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Model Soundness Note:** In Part II, `BetaModel a b` packages the standard ordered-field properties of $(\mathbb{R}, \beta, \beta')$ together with the root-bracketing inequality $\beta'(b+1) < b$ (certified over $\mathbb{Z}$ by `root_bracketing_int`) and the fact that $b < \beta$ (certified over $\mathbb{Z}$ by $f(b) = b(b + 1 - a) \le -b < 0$, so no nonempty nonnegative sum $\sum_{k \ge 1} c_k \beta^k$ can equal $b$).

---

## 3. Independent Python 3 Computational Audit (`verify.py`)

- **Command:** `python3 results/zindulka-quadratic-base-surjectivity/verify.py`
- **Exit Code:** `0` (100% PASS, zero external dependencies).
- **Checks Executed:**
  1. **Theorem 1 (Negative Conjugate):** Verified ratio bounds $c_k \le q d_k$ and $d_k \le (a+q) c_k$, box lower bounds $\min(u, v) \ge B^{2m} \implies b_\beta(u + v\beta) \ge B^{m(m-1)}$, golden ratio exact grid confirming $5 \notin b_\phi(\mathbb{N}_0[\phi])$ (initial image $\{1, 2, 3, 4, 6, 7, 10, 11, 13, 14, \dots\}$), $12 \notin b_{1+\sqrt{2}}(\mathbb{N}_0[1+\sqrt{2}])$, and $3 \notin b_{\sqrt{2}}(\mathbb{N}_0[\sqrt{2}])$.
  2. **Theorem 2 ($0 < \beta' < 1$ Surjective Family):** Exhaustively verified all $28$ quadratic integers with $3 \le b \le 9$ and $b + 2 \le a \le 2b - 1$, confirming exact representation counts $b_\beta(\alpha_n) = n + 1$ and exact list match against `repList a b n j` for $1 \le n \le 6$.
  3. **Sharp Boundary ($a = 2b$):** Verified $b_\beta(\alpha_3) = 5 > 4$ at $a = 2b$ for $3 \le b \le 7$, with explicit fifth representation $[0, 0, 3b, 2b - 1]$.
