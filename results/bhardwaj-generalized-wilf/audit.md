# Verification Audit: Bhardwaj–Cisto–Deshpande, Generalized Wilf's Conjecture for Graded $S_T^d$

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Preprint:** [arXiv:2611.20086v1](https://arxiv.org/abs/2611.20086) (November 15, 2026)  
**Result:** Unconditional proof of Generalized & Extended Wilf's conjectures for all symmetric-graded $S_T^d$ ($d \ge 1$)  
**Lean Toolchain:** `leanprover/lean4:v4.36.0` (pure Lean 4 core, zero Mathlib)

---

## 1. Statement Fidelity

- **Definitions matched:** Proper numerical semigroup $T \subsetneq \mathbb{N}$, symmetry ($x \in T \iff F(T) - x \notin T$), $T$-graded generalized numerical semigroup $S_T^d$, $n(S_T^d)$, $g(S_T^d)$, and $e(S_T^d)$.
- **Quantifiers matched:** Proved universally for every proper symmetric numerical semigroup $T \subsetneq \mathbb{N}$ and every dimension $d \ge 1$, removing all hypotheses of Theorems 5.5 and 5.6 of `arXiv:2611.20086v1`.

---

## 2. Lean 4 Kernel Audit (`GeneralizedWilfGraded.lean`, 509 lines)

- **Forbidden constructs:** `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, or Mathlib imports.
- **Compiler warnings:** `0`.
- **Axiom check (`#print axioms`):**

| Theorem | Axioms | Status |
| :--- | :--- | :---: |
| `GeneralizedWilfGraded.universal_shift_lemma` | `[propext, Quot.sound]` | PASS |
| `GeneralizedWilfGraded.symmetric_binomial_ratio_bound` | `[propext, Quot.sound]` | PASS |
| `GeneralizedWilfGraded.embedding_dim_lower_bound` | `[propext, Quot.sound]` | PASS |
| `GeneralizedWilfGraded.generalized_wilf_symmetric_graded` | `[propext, Quot.sound]` | PASS |

---

## 3. Independent Python Verification (`verify.py`)

Zero external dependencies (Python 3.9+ stdlib only):

- Verified the Universal Gap-Nongap Shift Lemma ($h_i \le s_i + 1$) on $494$ two-generated numerical semigroups $T = \langle a, b \rangle$.
- Exhaustively enumerated all $66$ symmetric numerical semigroups with Frobenius number $F \le 19$ and verified the Shift Lemma, $g(S_T^d) \le d \cdot n(S_T^d)$ (strict for $F > 1$), and Generalized Wilf for all $d \in \{1, \dots, 10\}$.
- Verified $547$ instances ($3 \le d \le 10$, $2 \le a < b \le 30$) strictly outside Theorem 5.6 of `arXiv:2611.20086v1`.

---

## 4. Artifacts

- [`paper.tex`](paper.tex) · [`paper.pdf`](paper.pdf)
- [`proof.md`](proof.md)
- [`GeneralizedWilfGraded.lean`](GeneralizedWilfGraded.lean)
- [`verify.py`](verify.py)
- Diagram: [`../../assets/generalized_wilf_graded.svg`](../../assets/generalized_wilf_graded.svg)
