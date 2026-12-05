# Independent Audit — Result #17: Refutation of Suvagiya's Signed Circulant Conjecture

**Author:** Rajath Gadagkar  
**Target paper:** Vaibhav Suvagiya, *Signed circulants at the Ramanujan bound*, [arXiv:2607.18334v1](https://arxiv.org/abs/2607.18334) (July 19, 2026)  
**Diagram:** [`signed_circulant_counterexample.svg`](../../assets/signed_circulant_counterexample.svg)

## 1. Exact Scope of Formalization

The Lean 4 file [`SignedCirculantCounterexample.lean`](SignedCirculantCounterexample.lean) is 100% self-contained in pure Lean 4 core (zero Mathlib, zero external imports). Instead of relying on floating-point eigenvalues or real spectral theory, it proves the universal quadratic-form bound $1000 \lVert A_{\sigma^{\ast}} x \rVert^2 \le 7809 \lVert x \rVert^2$ for **every** $m \ge 1$ and **every** $8m$-periodic vector $x$ via an exact integer Fejér–Riesz sum-of-squares decomposition plus a periodic block Gershgorin theorem.

| Theorem in `SignedCirculantCounterexample.lean` | Mathematical Statement |
| --- | --- |
| `sumRange_sum8_lin_sq` | Exact collapse of $\sum_{b=0}^{m-1} \lVert A X_b + B X_{b+1} \rVert_2^2$ to $(A^T A + B^T B, A^T B)$ |
| `block_gershgorin_nonneg` | Periodic block Gershgorin diagonal-dominance theorem over $\mathbb{Z}$ |
| `E0_symm`, `E0_E1_gershgorin` | Kernel `decide` verification of symmetry and strict positivity of all 8 integer margins ($\ge 1{,}508{,}000$) |
| `period8_rayleigh_bound` | $\forall m, x$ ($8m$-periodic), $1000 \lVert A_{\sigma^{\ast}} x \rVert^2 \le 7809 \lVert x \rVert^2$ |
| `rho_minus_32_sq_gt_7809` | Exact integer nested-radical bounds certifying $\rho_-(32)^2 > 7.8092 > 7.809$ |
| `period8_quadrilateral_fluxes` | Exact count of quadrilateral fluxes: $2/8$ balanced ($+1$), $6/8$ unbalanced ($-1$) |
| `suvagiya_conjecture_refuted` | Combined refutation theorem |

## 2. Verification Checks

- **Python (`verify.py`):** 6 independent exact and numerical verification suites, all passing (`ALL CHECKS PASSED`):
  1. Exact rational Faddeev–LeVerrier verification of $\det(\lambda I - H(z)) = P(\lambda^2, (z+z^{-1})/2)$ at 5 rational $z$ values and exact closed-form root $y_{\max}(1) = 4 + \sqrt{10 + 2\sqrt{5}}$.
  2. Exact integer Fejér–Riesz residual check (`D = 3000`, `alpha = 7809/1000`, min margin `1,508,000`).
  3. 300 exact integer Rayleigh quotient checks across $n = 8, 16, 24, 32, 40, 48$.
  4. Exact nested-radical integer bounds for $\rho_-(32)^2 = 7.8093296\dots > 7.8092 > 7.809$.
  5. Exact quadrilateral flux count and block 4th moment $\operatorname{tr}(A^4)/n = 24 > 20$.
  6. Numerical cross-check of both untwisted and twisted period-8 signings for $n = 32, 40, 48, 64, 80$.
- **Lean 4 (`SignedCirculantCounterexample.lean`):** Pure Lean 4 core, zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
