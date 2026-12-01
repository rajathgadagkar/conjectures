# Formal Audit: Sumset Multiplicity Limits (Question 4)

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Target Paper:** S. A. Awan, S. J. Miller, L. Nguyen, S. Senger, and E. Wong, *Gaps in the Most Frequent Sizes of Integer Sumsets*, [`arXiv:2611.07303v2`](https://arxiv.org/abs/2611.07303) (November 9, 2026), Proposition 5.7 & Question 4.

---

## 1. Statement Fidelity

| Component | Paper Reference (`arXiv:2611.07303v2`) | Formalized Statement (`SumsetMultiplicityLimit.lean`) | Status |
| :--- | :--- | :--- | :--- |
| Positive-gap summation by parts $\mathbf{x} \cdot \vec{A} = \sum X_j(\mathbf{x}) t_j$ | Proposition 5.7 / Question 4 (explicit determination) | `dot_eq_suffix_dot`, `dvd_dot_of_all_dvd` | Exact match for all $k$ |
| Top-gcd layer $\nu_q^{(m)}(s) = \binom{q-1}{k-1}$ when $m \mid s$, $0$ otherwise | Resolves Question 4 (Parts 1 & 2) | `vandermonde`, `topLayerCount_of_dvd`, `topLayerCount_of_not_dvd` | Proved unconditionally for all $m, k, q, s$ |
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
| `dot_eq_suffix_dot` | `[propext, Quot.sound]` |
| `dvd_dot_of_all_dvd` | `[propext]` |
| `top_layer_oscillates_universally` | `[propext, Quot.sound]` |
| `F3_minus_F1_23` | `[propext, Quot.sound]` |
| `L1_23_symm_outer` | `[propext, Quot.sound]` |
| `L1_23_symm_middle` | `[propext, Quot.sound]` |

---

## 3. Independent Python Verification

- **File:** [`verify.py`](verify.py) (Python 3.9+ stdlib only, zero external dependencies).
- **Checks performed (`ALL CHECKS PASSED`):**
  1. Brute-force enumeration of $\nu_q(s)$ over $\mathcal{X}_{h+1, k} \times \binom{[q]}{k}$ versus exact DP expansion of the positive-gap generating function across four $(h, k, q)$ instances.
  2. Exact Vandermonde top-gcd layer verification $\nu_q^{(m)}(s) = \binom{q-1}{k-1} \mathbf{1}_{m \mid s}$ across five parameter triples.
  3. Curry–Schoenberg B-spline residue-class limits $F_g(\sigma)$ versus large-$q$ empirical values for both prime $m = 3$ and composite $m = 4$ (three-branch split $F_1, F_2, F_4$).
  4. Exact piecewise-quadratic closed forms, reflection symmetry, knot continuity, and average integral $\frac{1}{k!}\binom{m+k-1}{k-1}$ for $(h, k) = (2, 3)$ and $(3, 3)$.
  5. Universal oscillation gap $\limsup - \liminf \ge 1/(k-1)!$ verified at both rational ($\sigma = 1/2, 1, 5/2$) and irrational ($\sigma = \sqrt{2}, \pi/2$) points.
  6. Exact reflection symmetry $\nu_q(s) = \nu_q((h+1)(q+1) - s)$ verified across all test cases.

---

## 4. Artifacts

- [Mathematical Proof (`proof.md`)](proof.md)
- [Typeset Paper (`paper.pdf`)](paper.pdf) · [LaTeX Source (`paper.tex`)](paper.tex)
- [Lean 4 Formalization (`SumsetMultiplicityLimit.lean`)](SumsetMultiplicityLimit.lean)
- [Python Verifier (`verify.py`)](verify.py)
- Diagram: [`../../assets/sumset_multiplicity_limit.svg`](../../assets/sumset_multiplicity_limit.svg)
