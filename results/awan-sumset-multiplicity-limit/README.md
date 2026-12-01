# Resolution of Question 4 on Sumset Multiplicity Limits (`arXiv:2611.07303v2`)

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Source:** S. A. Awan, S. J. Miller, L. Nguyen, S. Senger, and E. Wong, *Gaps in the Most Frequent Sizes of Integer Sumsets*, [`arXiv:2611.07303v2`](https://arxiv.org/abs/2611.07303) (November 9, 2026), Proposition 5.7 & Question 4.

## Outcome

**All three parts of Question 4 resolved completely:**

1. **Explicit determination & $\gcd$-layer decomposition:** Setting $m := h + 1 \ge 3$ and $X_j(\mathbf{x}) = \sum_{i=j}^k x_i$, positive-gap summation by parts yields the exact generating function
   $$\sum_{q \ge k} \sum_{s \ge 0} \nu_q(s)\, z^{q+1} w^s = \sum_{\mathbf{x} \in \mathcal{X}_{m, k}} \prod_{j=1}^{k+1} \frac{z w^{X_j(\mathbf{x})}}{1 - z w^{X_j(\mathbf{x})}}.$$
   The top-$\gcd$ layer ($d = m$) evaluates identically to $\binom{q-1}{k-1}$ when $m \mid s$ ($1 \le s/m \le q$) and $0$ otherwise.
2. **Unconditional limit does NOT exist (universal oscillation):** For **every** real $\sigma \in (0, m)$, every $h \ge 2$, and every $k \ge 3$,
   $$\limsup_{q \to \infty} q^{-(k-1)} \nu_q(\lfloor \sigma q \rfloor) - \liminf_{q \to \infty} q^{-(k-1)} \nu_q(\lfloor \sigma q \rfloor) \ge \frac{1}{(k - 1)!} > 0.$$
3. **Piecewise-polynomial limit along residue classes modulo $m = h + 1$:** Along any subsequence with fixed $g = \gcd(\lfloor \sigma q \rfloor, m)$, the limit exists and equals a continuous, symmetric **piecewise polynomial** $F_g(\sigma) = \sum_{d \mid g} L_d(\sigma)$ of degree $k - 1$ with knots at $1, \dots, m - 1$, given explicitly by Curry–Schoenberg B-splines.

<p align="center">
  <img src="../../assets/sumset_multiplicity_limit.svg" alt="Universal Oscillation Gap and Piecewise-Polynomial Residue Limits for Question 4" width="880" />
</p>

## Artifacts

- [`proof.md`](proof.md) — Complete self-contained mathematical proof
- [`audit.md`](audit.md) — Statement fidelity, Lean 4 axiom audit, and Python verification summary
- [`paper.pdf`](paper.pdf) · [`paper.tex`](paper.tex) — Typeset paper and LaTeX source
- [`SumsetMultiplicityLimit.lean`](SumsetMultiplicityLimit.lean) — Pure Lean 4 core formalization (zero Mathlib, zero `sorry`, zero `native_decide`)
- [`verify.py`](verify.py) — Standalone zero-dependency Python 3 verifier
