# Verification Audit: Shu Liu, Conjecture 1 (Even-Characteristic $[q+2, 3]$ Self-Orthogonal MDS Codes)

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Preprint:** [arXiv:2611.30048v1](https://arxiv.org/abs/2611.30048) (November 23, 2026)  
**Result:** Refutation of Conjecture 1 with exact sharp threshold $q = 16$ and infinite family for all odd $m \ge 5$  
**Lean Toolchain:** `leanprover/lean4:v4.36.0` (pure Lean 4 core, zero Mathlib)

---

## 1. Statement Fidelity

- **Definitions matched:** $q$-ary $[n, k, d]$ linear code over $\mathbb{F}_q$ ($q = 2^m \ge 4$), MDS condition ($d = n - k + 1$, equivalently all $k \times k$ minors of $G$ nonzero), and Euclidean self-orthogonality ($\mathcal{C} \subseteq \mathcal{C}^\perp \iff G G^T = 0$).
- **Quantifiers matched:** Conjecture 1 asserts nonexistence for all even $q \ge 4$; we prove nonexistence for all regular hyperovals (settling $q \in \{4, 8\}$), construct a minimal counterexample at $q = 16$, and construct an infinite family for all $q = 2^m$ with odd $m \ge 5$.

---

## 2. Lean 4 Kernel Audit (`SelfOrthogonalMDS.lean`, 429 lines)

- **Forbidden constructs:** `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, or Mathlib imports.
- **Compiler warnings:** `0`.
- **Axiom check (`#print axioms`):**

| Theorem | Axioms | Status |
| :--- | :--- | :---: |
| `SelfOrthogonalMDS.regular_hyperoval_impossible` | `[propext, Classical.choice, Quot.sound]` | PASS |
| `SelfOrthogonalMDS.gf16_is_char2_field` | `[propext, Quot.sound]` | PASS |
| `SelfOrthogonalMDS.gf16_code_self_orthogonal` | `[propext]` | PASS |
| `SelfOrthogonalMDS.gf16_code_mds` | `[propext]` | PASS |
| `SelfOrthogonalMDS.translation_weight_nonzero` | `[propext]` | PASS |
| `SelfOrthogonalMDS.translation_mds_curve_det_nonzero` | `[propext, Classical.choice, Quot.sound]` | PASS |
| `SelfOrthogonalMDS.translation_gram_zero` | `[propext, Quot.sound]` | PASS |

---

## 3. Independent Python Verification (`verify.py`)

Zero external dependencies (Python 3.9+ stdlib only):

- **Theorem 1 ($q = 4, 8, 16$):** Verified $\operatorname{Row}(y^2) + \operatorname{Row}(xz) = e_1$, forcing $d_1 = 0$.
- **Theorem 2 ($q = 16$, Lunelli–Sce):** Verified $G_{16} G_{16}^T = 0$, all $\binom{18}{3} = 816$ $3 \times 3$ minors nonzero, and exhaustively checked all $16^3 - 1 = 4095$ nonzero codewords ($A_{16} = 2295, A_{17} = 0, A_{18} = 1800$).
- **Theorem 3 ($q = 32, 128, 512$):** Verified $w_t \neq 0$, $G G^T = 0$, all $5984$ $3 \times 3$ minors for $q = 32$, and $x^2 + x + 1 \neq 0$ across all elements of $\mathbb{F}_{128}$ and $\mathbb{F}_{512}$.

---

## 4. Artifacts

- [`paper.tex`](paper.tex) · [`paper.pdf`](paper.pdf)
- [`proof.md`](proof.md)
- [`SelfOrthogonalMDS.lean`](SelfOrthogonalMDS.lean)
- [`verify.py`](verify.py)
- Diagram: [`../../assets/self_orthogonal_mds.svg`](../../assets/self_orthogonal_mds.svg)
