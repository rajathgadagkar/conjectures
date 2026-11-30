# Verification Audit: Hasanbegović, Section 4 Open Questions

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Preprint:** [arXiv:2611.14596v1](https://arxiv.org/abs/2611.14596) (November 2026)  
**Result:** Sharp Two-Block Factorization Splitting Theorem at $N^*(d_v, d_w)$, sharpness at $N^* - 1$, factor-disjoint fairness, and converse lifting  
**Lean Toolchain:** `leanprover/lean4:v4.36.0` (pure Lean 4 core, zero Mathlib)

---

## 1. Statement Fidelity

- **Definitions matched:** $0$–$1$ polynomials, nonnegative (fair / unfair) factorizations over any linearly ordered commutative semiring, two-block gap polynomials $f(x) = x^{n - d_w} w(x) + v(x)$, and both Theorem 4 and Corollary thresholds of `arXiv:2611.14596v1`.
- **Quantifiers matched:** Splitting theorem, dominance inequalities, factor-disjoint fairness, and converse lifting hold universally for all $d_v, d_w, n \in \mathbb{N}$ and all linearly ordered commutative semirings.

---

## 2. Lean 4 Kernel Audit (`HasanbegovicPolynomials.lean`, 1,153 lines)

- **Forbidden constructs:** `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, or Mathlib imports.
- **Compiler warnings:** `0`.
- **Axiom check (`#print axioms`):**

| Theorem | Axioms | Status |
| :--- | :--- | :---: |
| `HasanbegovicPolynomials.factorization_splitting` | `[propext, Classical.choice, Quot.sound]` | PASS |
| `HasanbegovicPolynomials.improved_large_gap_fairness` | `[propext, Classical.choice, Quot.sound]` | PASS |
| `HasanbegovicPolynomials.factor_disjoint_fair` | `[propext, Classical.choice, Quot.sound]` | PASS |
| `HasanbegovicPolynomials.converse_multiple` | `[propext, Classical.choice, Quot.sound]` | PASS |
| `HasanbegovicPolynomials.nStar_le_hasanbegovic_thm4` | `[propext, Quot.sound]` | PASS |
| `HasanbegovicPolynomials.nStar_le_hasanbegovic_cor` | `[propext, Quot.sound]` | PASS |
| `HasanbegovicPolynomials.sharpness_witness_product` | `[propext, Quot.sound]` | PASS |
| `HasanbegovicPolynomials.sharpness_witness_no_split` | `[propext, Quot.sound]` | PASS |

---

## 3. Independent Python Verification (`verify.py`)

Zero external dependencies (Python 3.9+ stdlib only):

- Exhaustive check ($n \le 12$): $519$ $0$–$1$ factorizations and $176$ two-block instances at $n \ge N^*(d_v, d_w)$ — $100\%$ split cleanly.
- Sharpness families up to degree $25$: $168$ (middle regime), $179$ ($d_v \ge 2 d_w$), and $323$ (reciprocal $d_w > d_v$) explicit non-splitting $0$–$1$ factorizations at $n = N^*(d_v, d_w) - 1$.
- Bound dominance verified for all $0 \le d_v, d_w \le 100$.

---

## 4. Artifacts

- [`paper.tex`](paper.tex) · [`paper.pdf`](paper.pdf)
- [`proof.md`](proof.md)
- [`HasanbegovicPolynomials.lean`](HasanbegovicPolynomials.lean)
- [`verify.py`](verify.py)
- Diagram: [`../../assets/polynomial_gap_bounds.svg`](../../assets/polynomial_gap_bounds.svg)
