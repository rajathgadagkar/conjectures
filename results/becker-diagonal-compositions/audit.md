# Verification Audit: Huang–Liu–Lu–Tang, Section 5 (Becker's Conjecture)

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Preprint:** [arXiv:2611.11750](https://arxiv.org/abs/2611.11750) (November 2026)  
**Result:** Improved diagonal composition bounds over $\mathbb{Q}$: $[r, s, 3]$ for $d = 3$ and $[r, s, 6]$ for $d = 5$  
**Lean Toolchain:** `leanprover/lean4:v4.36.0` (pure Lean 4 core, zero Mathlib)

---

## 1. Statement Fidelity

- **Definitions matched:** Rational and polynomial compositions of degree-$d$ diagonal forms over $\mathbb{Q}$ of size $[r, s, n]$, directly addressing Section 5 of `arXiv:2611.11750` (reducing Theorem 3.2's $2^{d-1}$ summands).
- **Non-degeneracy checked:** Verified $C_1 \neq 0$ for the degree-$5$ identity and $D(N) \not\equiv 0$ for the degree-$3$ identity.

---

## 2. Lean 4 Kernel Audit (`BeckerCompositions.lean`, 263 lines)

- **Forbidden constructs:** `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, or Mathlib imports.
- **Compiler warnings:** `0`.
- **Axiom check (`#print axioms`):**

| Theorem | Axioms | Status |
| :--- | :--- | :---: |
| `BeckerCompositions.ryley_cube_identity` | `[propext, Quot.sound]` | PASS |
| `BeckerCompositions.choudhry_fifth_power_identity` | `[propext, Quot.sound]` | PASS |
| `BeckerCompositions.C1_ne_zero` | `[]` (no axioms) | PASS |

---

## 3. Independent Python Verification (`verify.py`)

Zero external dependencies (Python 3.9+ stdlib only):

- Verified exact degree-$3$ polynomial identity in $\mathbb{Z}[N]$ (yielding $[r, s, 3]$ over $\mathbb{Q}$) and concrete $[2, 2, 3]$ rational composition over $\mathbb{Q}$.
- Verified exact 6-term degree-$5$ polynomial identity in $\mathbb{Z}[T]$ with $C_1 = -39{,}229{,}512{,}181{,}325{,}041{,}564{,}326{,}437{,}290{,}620{,}000 \neq 0$, and concrete $[3, 3, 6]$ polynomial composition over $\mathbb{Q}$.

---

## 4. Artifacts

- [`paper.tex`](paper.tex) · [`paper.pdf`](paper.pdf)
- [`proof.md`](proof.md)
- [`BeckerCompositions.lean`](BeckerCompositions.lean)
- [`verify.py`](verify.py)
- Diagram: [`../../assets/becker_bounds.svg`](../../assets/becker_bounds.svg)
