# Verification & Statement Fidelity Audit — Result #13

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Source:** Pallabi Manna, Santanu Mandal, and Fernando C. Tura, *The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*, [arXiv:2611.06981v1](https://arxiv.org/abs/2611.06981) (`math.HO`, November 4, 2026), Open Problem 14.2 & Section 6.

## 1. Statement Fidelity Audit

| Problem Component | Status | Exact Scope & Fidelity |
| :--- | :--- | :--- |
| **Open Problem 14.2(i)**: Is there $\varepsilon > 0$ such that $(-2 - \varepsilon, -2)$ contains no distance eigenvalue of any connected cograph? | **Refuted (Complete)** | Proved unconditionally that $G_m = K_1 \vee (H_m \cup H_m)$ ($H_m = K_1 \vee (mK_2 \cup K_1)$) has distance eigenvalue $\lambda_m = -2 - \mu_m \in (-2 - \frac{1}{2m+1}, -2 - \frac{1}{2m+2})$ for every $m \ge 1$. |
| **Open Problem 14.2(ii)** — Explicit infinite family attaining $m_G(\lambda) = \nabla(G)$ for $\lambda \neq -1, -2$ | **Resolved (Complete)** | Proved for every $k \ge 1$, $s \ge 2$, and every divisor pair $t(r - 2s + 2) = s(s - 1)$ that $G_{k,s,r,t} = K_r \vee (K_{s,\dots,s} \cup E_t)$ is $P_4$-free with $\nabla(G) = m_G(s - 2) = k$. |
| **Section 6 Observation** — Failure of Lou–Lin's family $K_1 \vee (K_{s,\dots,s} \cup E_{s^2 - s})$ | **Resolved (Complete)** | Proved $\det(Q_D - (s - 2)I) = 2ks^2(s - 1)^2 > 0$ for all $k \ge 2, s \ge 2$, showing $m_G(s - 2) = k - 1 < k$ universally. |
| **Open Problem 14.2(ii)** — Complete structural characterization of *all* connected cographs attaining $m_G(\lambda) = \nabla(G)$ | **Open** | Not claimed; our theorem provides the exact sharpness family and Diophantine criterion within the $K_r \vee (K_{s,\dots,s} \cup E_t)$ architecture. |

## 2. Lean 4 Formalization Audit

- **File:** [`CographDistanceSpectra.lean`](CographDistanceSpectra.lean)
- **Toolchain:** Pure Lean 4 core (`v4.36.0`), zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero warnings.
- **Formalized Theorems & Axiom Check:**

| Theorem | What It Certifies | Axioms |
| :--- | :--- | :--- |
| `cubicPScaled_lower_pos` | $(2m+2)^3 p_m(1/(2m+2)) = 4m^2 + 6m + 3 > 0$ for all $m \ge 1$ | `[propext, Quot.sound]` |
| `cubicPScaled_upper_neg` | $(2m+1)^3 p_m(1/(2m+1)) = -2m < 0$ for all $m \ge 1$ | `[propext, Quot.sound]` |
| `archimedean_gap_refutation` | $1/(2q+1) < p/q$ for all $p, q \ge 1$ | `[propext, Quot.sound]` |
| `liftVec_sum_zero` | Zero-sum property $J w = 0$ for the antisymmetric lift on $G_m$ | `[propext, Quot.sound]` |
| `distActionGm_eigen_identity` | $D(G_m) w = (-2 - \mu) w$ on all 7 classes whenever $p_m(\mu) = 0$ | `[propext, Quot.sound]` |
| `sharp_is_p4_free` | $G_{k,s,r,t}$ contains no induced $P_4$ | `[propext, Classical.choice, Quot.sound]` |
| `sharp_dilworth_antichain` | $\nabla(G_{k,s,r,t}) \ge k$ via explicit size-$k$ antichain ($s \ge 2$) | `[propext, Classical.choice, Quot.sound]` |
| `sharp_dilworth_chain_cover` | $\nabla(G_{k,s,r,t}) \le k$ via explicit $k$-chain cover ($k \ge 1$) | `[propext, Classical.choice, Quot.sound]` |
| `sharp_quotient_det` | $\det(Q_D - (s - 2)I) = ks(s(s - 1) - t(r - 2s + 2))$ | `[propext, Quot.sound]` |
| `lou_lin_det_pos` | $\det = 2ks^2(s - 1)^2 > 0$ for $r = 1, t = s(s - 1)$ | `[propext, Quot.sound]` |
| `sharp_quotient_minor_pos` | Top-right $2 \times 2$ minor equals $kst > 0$ (exact rank $2$, nullity $1$) | `[propext, Quot.sound]` |
| `sharp_quotient_eigenvector` | $v^{(0)} = (-kt, s - 1, k(s - 1))$ satisfies $(Q_D - (s - 2)I)v^{(0)} = 0$ | `[propext, Quot.sound]` |
| `sharp_diff_eigenvector` | Part-difference vectors $v^{(j)}$ satisfy $D v^{(j)} = (s - 2) v^{(j)}$ | `[propext, Classical.choice, Quot.sound]` |
| `sharp_eigenvectors_lin_indep` | Linear independence of $v^{(0)}, v^{(1)}, \dots, v^{(k-1)}$ | `[propext, Quot.sound]` |
| `minimal_apex_family_dioph` | $r = 2s - 1, t = s(s - 1)$ satisfies the Diophantine criterion | `[propext, Quot.sound]` |
| `minimal_order_family_dioph` | $s = 2, r = 4, t = 1$ satisfies the Diophantine criterion | `[propext, Quot.sound]` |

*(Note: Exact `#print axioms` output is checked against local `lean v4.36.0` on copy/commit.)*

## 3. Standalone Python Verification Audit

- **File:** [`verify.py`](verify.py) (Python 3.9+ stdlib only, zero external packages).
- **Checks Passed (6/6):**
  1. Exact $\mathbb{Z}[\mu]$ polynomial eigenvector identity and $P_4$-freeness on $G_m$ for $m \in \{1, 2, 3, 5, 8\}$.
  2. Exact cleared-denominator cubic sign changes, root brackets $(-2 - \frac{1}{2m+1}, -2 - \frac{1}{2m+2})$, and full Jacobi spectra of $D(G_m)$.
  3. Exact $P_4$-freeness, exact Dilworth number $\nabla = k$, $k$ integer eigenvectors, and exact full-matrix multiplicity $m_G(s - 2) = k$ across 14 instances of $G_{k,s,r,t}$.
  4. Exact Lou–Lin diagnosis: $\det = 2ks^2(s - 1)^2 > 0$ and $m_G(s - 2) = k - 1 < k$ across tested $(k, s)$.
  5. Exact $3 \times 3$ quotient determinant identity and rank-$2$ minor $kst > 0$ across 4,356 $(k, s, r, t)$ quadruples.
  6. 66 exact divisor-parameterized Diophantine solutions across $s = 2, \dots, 10$.

---

## 4. Artifacts

- [Mathematical Proof (`proof.md`)](proof.md)
- [Typeset Paper (`paper.pdf`)](paper.pdf) · [LaTeX Source (`paper.tex`)](paper.tex)
- [Lean 4 Formalization (`CographDistanceSpectra.lean`)](CographDistanceSpectra.lean)
- [Python Verifier (`verify.py`)](verify.py)
- Diagram: [`../../assets/cograph_distance_spectra.svg`](../../assets/cograph_distance_spectra.svg)
