# Result #26: Exact Moment–SOS Relaxation Values for the Cuspidal Disk Problem

- **Source:** Lorenzo Baldi and Michal Kočvara, *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*, [`arXiv:2612.07255v1`](https://arxiv.org/abs/2612.07255) (`[math.OC]`, December 4, 2026), Section 3.1, Problem 1.
- **Outcome:** **Proved Unconditionally (Strong Duality & Exact Closed Form)** — for every relaxation order $\omega \ge 2$, the order-$\omega$ Putinar SOS and Lasserre moment relaxations of $\min\{x : x^3 - y^2 \ge 0,\; 1 - x^2 - y^2 \ge 0\}$ have exact optimal value
  $$f_\omega^{\mathrm{sos}} = f_\omega^{\mathrm{mom}} = -\frac{1}{(2\omega - 3)(2\omega - 1)}.$$

<p align="center">
  <img src="../../assets/baldi_kocvara_cusp_moment_sos.svg" alt="Cuspidal Disk Moment-SOS Hierarchy" width="880" />
</p>

## Proof Overview

1. **Primal Putinar SOS certificate (`CuspMomentSOS.lean`):** Setting $m = \omega - 1 \ge 1$ and defining integer Chebyshev-type polynomials $C_k, S_k \in \mathbb{Z}[x]$ representing $\cos((2k+1)\theta)/\cos\theta$ and $\sin((2k+1)\theta)/\sin\theta$ at $x = \sin^2\theta$, the Pell and cross identities $(1-x)C_k^2 + x S_k^2 = 1$ and $(1-x)C_k C_{k+1} + x S_k S_{k+1} = 1 - 2x$ yield integer polynomials $R_m, P_m \in \mathbb{Z}[x]$ ($\deg R_m \le m$, $\deg P_m \le m-1$) satisfying
   $$(4m^2 - 1)x + 1 = x^3 P_m(x)^2 + (1 - x) R_m(x)^2.$$
   Lifting to $\mathbb{R}[x, y]$ gives an explicit order-$\omega$ Putinar SOS certificate proving $f_\omega^{\mathrm{sos}} \ge -\frac{1}{(2\omega-3)(2\omega-1)}$.
2. **Dual discrete moment measure (`proof.md`, `verify.py`):** Strict argument monotonicity of $\Phi_m(\theta) = \cos\theta R_m(\sin^2\theta) + i\sin^3\theta P_m(\sin^2\theta)$ on $(0, \pi/2]$ together with $R_m(0) = 1 > 0 > R_m(-1)$ places all $m+1$ simple roots $r_0 \in (-1,0) < r_1 < \dots < r_m = 1$ of $(1-x)R_m(x)$ in $(-1, 1]$ with $\operatorname{sgn}(P_m(r_j)) = (-1)^{j-1} = \operatorname{sgn}(\phi_j(r_0))$. Setting $c_0 = 1/P_m(r_0) > 0$, $c_j = \phi_j(r_0)/P_m(r_j) > 0$, and normalizing $w_0 = c_0/(-r_0^3)$, $w_j = c_j/r_j^3$ gives a probability measure on $(-1, 1] \times \{0\}$ whose moment/localizing matrices are PSD by Cauchy–Schwarz and which attains $L(x) = -\frac{1}{4m^2 - 1}$.

## Files

- [`proof.md`](proof.md) — complete human-readable mathematical proof
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf) — LaTeX manuscript and compiled PDF
- [`CuspMomentSOS.lean`](CuspMomentSOS.lean) — pure Lean 4 core formalization (`v4.36.0`, zero Mathlib, zero `sorry`, standard axioms only)
- [`verify.py`](verify.py) — standalone zero-dependency Python 3 verifier
- [`audit.md`](audit.md) — statement fidelity, Lean axiom, and Python verification audit
