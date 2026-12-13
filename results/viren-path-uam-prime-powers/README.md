# Result #27: Uniform Average Mixing on Paths $P_{p^k - 1}$ for All Odd Prime Powers $p^k$

- **Source:** Shourya Viren, *Uniform Average Mixing on Paths: Computer-Assisted Certificates and Classification up to 63 Vertices*, [`arXiv:2612.12347`](https://arxiv.org/abs/2612.12347) (`[quant-ph]`, December 2026), Conjecture 1.5.
- **Outcome:** **Proved Unconditionally (All Odd Prime Powers $q = p^k$, $p \ge 3$ prime, $k \ge 1$)** — every path $P_{p^k - 1}$ admits uniform average mixing, realized both by an exact finite-support probability measure on $\mathbb{R}$ and by a compactly supported $C^\infty$ sampling density.

<p align="center">
  <img src="../../assets/viren_path_uam_prime_powers.svg" alt="Torus Decomposition and Strict Haar Slack Proof for Odd Prime Power Paths" width="880" />
</p>

## Proof Overview

1. **Exact Kronecker torus decomposition:** For $q = p^k$ ($p \ge 3$ prime, $k \ge 1$), the $M = (p^k-1)/2$ odd indices in $\{1, \dots, p^k - 1\}$ partition into $B_0 = (p-1)/2$ multiples of $p^{k-1}$ (free phases $\gamma_a$) and $B = (p^{k-1}-1)/2$ disjoint size-$p$ zero-sum orbits (all $+1$ signs) under $r \mapsto \operatorname{fold}((r + 2tp^{k-1}) \bmod 2p^k)$. Because $\sum_{a=1}^{B_0} 2\cos((2a-1)\pi/p) = 1$, these cosines span $\mathbb{Q}(\zeta_{2p^k})^+$ of dimension $B_0 + (p-1)B$, and disjoint all-ones support guarantees zero torsion: $G_{p^k} = \mathbb{T}^{B_0} \times (H_p)^B$.
2. **Four explicit component measures + diagonal shift:** Parity separates even-parity coherences (differences $x_i - x_j$) from odd-parity coherences (sums $x_i + x_j$). Averaging over the diagonal $p$-torsion shift $x_i \mapsto x_i + 2\pi m/p$ stays inside $G_{p^k}$, preserves all differences, and annihilates all sums since $\gcd(2, p) = 1$. Four explicit probability measures on $G_{p^k}$ independently hit the four even-parity classes with exact $0$ spillover and total weight strictly $< 1$: Haar slack $w_0 = \frac{p+3}{2(p^k-1)} > 0$ for all $(p, k) \ne (5, 2)$ ($k \ge 2$), $w_0 = \frac{1}{36}$ at $q = 25$, and $w_0 = \frac{p+1}{2(p-1)}$ for $k = 1$.
3. **Interior-point bridge to $\mathbb{R}$:** Orthogonality of distinct positive cosines places $\mathbf{0}$ in the topological interior $\operatorname{int}(K)$ of the closed convex hull of the Bohr cosine curve; strict Haar slack $w_0 > 0$ therefore places the target coherence vector $\mathbf{c}$ in $\operatorname{int}(K) = \operatorname{int}(\operatorname{conv}(\gamma(\mathbb{R})))$, yielding both an exact finite-support measure (Carathéodory) and a compactly supported $C^\infty$ density (mollification) on $\mathbb{R}$.

## Files

- [`proof.md`](proof.md) — complete human-readable mathematical proof
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf) — LaTeX manuscript and compiled PDF
- [`PathUAMPrimePowers.lean`](PathUAMPrimePowers.lean) — pure Lean 4 core formalization (`v4.36.0`, zero Mathlib, zero `sorry`, standard axioms only)
- [`verify.py`](verify.py) — standalone zero-dependency Python 3 verifier
- [`audit.md`](audit.md) — statement fidelity, Lean axiom, and Python verification audit
