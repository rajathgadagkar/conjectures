# Verification Audit: Mandal–Mohan, Conjecture 1.19

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Preprint:** [arXiv:2611.32519](https://arxiv.org/abs/2611.32519) (November 2026)  
**Result:** Complete proof of Conjecture 1.19  
**Lean Toolchain:** `leanprover/lean4:v4.36.0` (pure Lean 4 core, zero Mathlib)

---

## 1. Statement Fidelity

- **Definitions matched:** Fibonacci numbers $F_1 = 1, F_2 = 1, F_{m+2} = F_{m+1} + F_m$, Lucas numbers $L_0 = 2, L_1 = 1$, and generalized harmonic mean $S_{n,k} = n^k / \sum_{i=1}^n F_i^{-k}$.
- **Quantifiers matched:** Proves $S_{n,k} \in \mathbb{N} \iff n \in \{1, 2\}$ for all integers $k \ge 3$ and all $n \ge 1$.

---

## 2. Lean 4 Kernel Audit (`MandalMohanHarmonic.lean`, 300 lines)

- **Forbidden constructs:** `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, or Mathlib imports.
- **Compiler warnings:** `0`.
- **Axiom check (`#print axioms`):**

| Theorem | Axioms | Status |
| :--- | :--- | :---: |
| `MandalMohanHarmonic.case_n1_integral` | `[propext]` | PASS |
| `MandalMohanHarmonic.case_n2_integral` | `[propext, Quot.sound]` | PASS |
| `MandalMohanHarmonic.lucas_pow_add_one_mod3` | `[propext, Quot.sound]` | PASS |
| `MandalMohanHarmonic.pow_prod_bound_ge_six` | `[propext, Quot.sound]` | PASS |
| `MandalMohanHarmonic.case_n3_impossible` | `[propext, Classical.choice, Quot.sound]` | PASS |
| `MandalMohanHarmonic.case_n4_gt` | `[propext, Quot.sound]` | PASS |
| `MandalMohanHarmonic.case_n5_gt` | `[propext, Quot.sound]` | PASS |

---

## 3. Independent Python Verification (`verify.py`)

Zero external dependencies (Python 3.9+ stdlib only):

- Verified exact $2$-adic and $3$-adic valuations of $F_m$ for all $1 \le m \le 500$.
- Verified $L_{4 \cdot 3^h} \equiv 1 \pmod 3$ for all $4 \cdot 3^h \le 500$.
- Verified exact rational values of $S_{n,k}$ for all $1 \le n \le 80$ and $1 \le k \le 6$:
  - $k = 1 \implies n \in \{1, 2\}$; $k = 2 \implies n \in \{1, 2, 3\}$; $k \in \{3, 4, 5, 6\} \implies n \in \{1, 2\}$ only (with $U_{n,k} > n^k$ for all $n \ge 4$).

---

## 4. Artifacts

- [`paper.tex`](paper.tex) · [`paper.pdf`](paper.pdf)
- [`proof.md`](proof.md)
- [`MandalMohanHarmonic.lean`](MandalMohanHarmonic.lean)
- [`verify.py`](verify.py)
- Diagram: [`../../assets/fibonacci_valuations.svg`](../../assets/fibonacci_valuations.svg)
