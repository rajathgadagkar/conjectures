# Formal Audit: Sumset Multiplicity Limits (Question 4)

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Target Paper:** S. A. Awan, S. J. Miller, L. Nguyen, S. Senger, and E. Wong, *Gaps in the Most Frequent Sizes of Integer Sumsets*, [`arXiv:2611.07303v2`](https://arxiv.org/abs/2611.07303) (November 9, 2026), Proposition 5.7 & Question 4.

---

## 1. Statement Fidelity

| Component | Paper Reference (`arXiv:2611.07303v2`) | Formalized Statement (`SumsetMultiplicityLimit.lean`) | Status |
| :--- | :--- | :--- | :--- |
| Positive-gap summation by parts $\mathbf{x} \cdot \vec{A} = \sum X_j(\mathbf{x}) t_j$ | Proposition 5.7 / Question 4 (explicit determination) | `dot_eq_suffix_dot`, `dvd_dot_of_all_dvd` | Exact match for all $k$ |
| Top-gcd layer $\nu_q^{(m)}(s) = \binom{q-1}{k-1}$ when $m \mid s$, $0$ otherwise | Resolves Question 4 (Part 1 & Part 2) | `vandermonde`, `topLayerCount_of_dvd`, `topLayerCount_of_not_dvd` | Proved unconditionally for all $m, k, q, s$ |
| Universal oscillation gap $\ge 1/(k-1)!$ at every $\sigma = a/b \in (0, m)$ | Refutes unconditional limit in Question 4 (Part 2) | `topLayerCount_lower`, `rational_hits_multiple_infinitely_often`, `rational_avoids_multiple_infinitely_often`, `top_layer_oscillates_universally` | Proved unconditionally for all $m \ge 3, k \ge 1, 0 < a/b < m$ |
| Piecewise-quadratic residue limits $F_1, F_3$ for $(h=2, k=3)$ | Resolves Question 4 (Part 3) | `F3_minus_F1_23`, `L1_23_continuous_at_1`, `L1_23_continuous_at_2`, `L1_23_symm_outer`, `L1_23_symm_middle` | Exact algebraic identities proved |

---

## 2. Lean 4 Verification & Axiom Audit

- **File:** [`SumsetMultiplicityLimit.lean`](SumsetMultiplicityLimit.lean)
- **Toolchain:** Pure Lean 4 core (`v4.36.0`), zero Mathlib dependencies, zero `sorry`, zero `admit`, zero `native_decide`, zero warnings.

| Theorem | Axioms |
| :--- | :--- |
| `vandermonde` | `[propext, Quot.sound]` |
| `topLayerCount_of_dvd` | `[propext, Quot.sound]` |
| `topLayerCount_of_not_dvd` | `[propext]` |
| `dot_eq_suffix_dot` | `[propext]` |
| `dvd_dot_of_all_dvd` | `[propext]` |
| `top_layer_oscillates_universally` | `[propext, Quot.sound]` |
| `F3_minus_F1_23` | `[propext]` |
| `L1_23_symm_outer` | `[propext]` |
| `L1_23_symm_middle` | `[propext]` |

---

## 3. Independent Python Verification

- **File:** [`verify.py`](verify.py) (Python 3.9+ stdlib only, zero external dependencies).
- **Checks performed (`ALL CHECKS PASSED`):**
  1. Brute-force enumeration of $\nu_q(s)$ over $\mathcal{X}_{h+1, k} \times \binom{[q]}{k}$ versus exact DP expansion of the positive-gap generating function across $(h, k) \in \{(2,3), (3,3), (2,4), (3,4)\}$, including reflection symmetry $\nu_q(s) = \nu_q(m(q+1)-s)$.
  2. Exact top-gcd layer verification $\nu_q^{(m)}(s) = \binom{q-1}{k-1} \mathbf{1}_{m \mid s}$ for all $(h, k, q)$ tested.
  3. Exact Curry–Schoenberg B-spline symbolic/rational verification of $L_1, L_3$ for $(h=2, k=3)$ and $L_1, L_2, L_4$ for $(h=3, k=3)$, confirming continuity at integer knots, reflection symmetry, and average integral $\frac{1}{k!}\binom{m+k-1}{k-1}$.
  4. Residue-class convergence of $q^{-2} \nu_q(\lfloor \sigma q \rfloor)$ to $F_1(\sigma)$ and $F_3(\sigma) = F_1(\sigma) + \frac{1}{2}$ for $(h=2, k=3)$ up to $q = 120$ at both rational ($\sigma = 1/2, 1, 3/2$) and irrational ($\sigma = \sqrt{2}$) points.
  5. Three-branch residue-class convergence for composite $m = 4$ at $(h=3, k=3)$ ($\sigma = 1$: $F_1 = 11/24$, $F_2 = 17/24$, $F_4 = 29/24$).
  6. Universal oscillation check confirming $q^{-(k-1)}\nu_q(\lfloor \sigma q \rfloor)$ oscillates by at least $1/(k-1)!$ across all tested $(h, k, \sigma)$.

---

## 4. Artifacts

- [Mathematical Proof (`proof.md`)](proof.md)
- [Typeset Paper (`paper.pdf`)](paper.pdf) · [LaTeX Source (`paper.tex`)](paper.tex)
- [Lean 4 Formalization (`SumsetMultiplicityLimit.lean`)](SumsetMultiplicityLimit.lean)
- [Python Verifier (`verify.py`)](verify.py)
