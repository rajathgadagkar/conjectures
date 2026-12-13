# Audit: Baldi–Kočvara Cuspidal Disk Moment–SOS Conjecture

- **Result:** `#26` — `results/baldi-kocvara-cusp-moment-sos/`
- **Source:** Lorenzo Baldi and Michal Kočvara, *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*, `arXiv:2612.07255v1` (`[math.OC]`, December 4, 2026), Section 3.1, Problem 1.
- **Status:** Complete proof (both primal Putinar SOS lower bound and dual Lasserre moment upper bound), Lean 4 core formalization compiled cleanly, Python 3 verifier passed.

## Verification Checklist

1. **Lean 4 formalization (`CuspMomentSOS.lean`):**
   - Toolchain: `/opt/homebrew/bin/lean` (`leanprover/lean4:v4.36.0`), zero Mathlib, zero `sorry`, exit code `0`, zero warnings.
   - Axioms verified via `#print axioms`: standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
   - Exact scope formalized in Lean 4:
     - Chebyshev-type integer polynomial recurrences `C_poly`, `S_poly` and Pell/cross identities (`pell_identity`, `cross_identity`).
     - Parity, divisibility by $2$ and by $x$, and exact degree bounds (`R_poly_length`: $\deg R_m \le m$, `P_poly_length`: $\deg P_m \le m - 1$).
     - Exact univariate SOS identity (`univariate_sos_identity`): $(4m^2-1)x + 1 = x^3 P_m(x)^2 + (1-x) R_m(x)^2$.
     - Exact 2D Putinar SOS certificate (`putinar_sos_certificate`) of order $\omega = m + 1$.
     - Exact sign change of $R_m$ on $(-1, 0)$: `R_eval_zero` ($R_m(0) = 1$) and `R_eval_neg_one_neg` ($R_m(-1) < 0$).
     - Weighted Lagrange–Cauchy–Schwarz inequality over `Int` (`weighted_cauchy_schwarz`).
   - Analytic steps proved on paper (not formalized in Lean 4): strict monotonicity of $\arg \Phi_m(\theta)$ on $(0, \pi/2]$, interlacing of the real roots of $R_m$ and $P_m$, real Lagrange interpolation on $\{r_1, \dots, r_m\}$, and assembling the real moment/localizing matrices.

2. **Independent Python 3 verifier (`verify.py`):**
   - Standard library only, exit code `0`.
   - Exact integer polynomial identities and 2D Putinar SOS certificates verified for $m = 1, \dots, 15$ ($\omega = 2, \dots, 16$).
   - Dual discrete probability measure $\mu_m$ on the $m+1$ roots of $(1-x)R_m(x)=0$ constructed and checked for $m = 1, \dots, 10$ ($\omega = 2, \dots, 11$):
     - All weights strictly positive, $\sum \tilde{w}_j = 1$.
     - Max objective error $|L(x) + \frac{1}{(2\omega-3)(2\omega-1)}| = 6.81 \times 10^{-15}$.
     - Full 2D moment matrix $M_\omega(L)$ and both localizing matrices $M_{\omega-2}((x^3-y^2)L)$, $M_{\omega-1}((1-x^2-y^2)L)$ verified PSD via symmetric Jacobi eigensolver (worst minimum eigenvalue $-8.67 \times 10^{-19}$).
     - Complementary slackness $P_m(x) \in \ker M_{\omega-2}((x^3-y^2)L)$ verified to relative Rayleigh quotient $< 10^{-12}$.

3. **LaTeX PDF (`paper.tex` -> `paper.pdf`):**
   - Compiles cleanly with `/Library/TeX/texbin/pdflatex` with zero undefined references or warnings.
   - Attribution, theorem statements, and Lean 4 vs. paper scope match `proof.md` and `CuspMomentSOS.lean` exactly.
