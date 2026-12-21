# Super-Polynomial Sparsity and Surjective Families for Quadratic Base Representations (Zindulka, Problem 4)

**Source:** Mikuláš Zindulka, *Counting representations in a rational base with unbounded digits*, [arXiv:2612.06707v1](https://arxiv.org/abs/2612.06707) (December 4, 2026), Section 6, **Problem 4**.

**Author:** Rajath Gadagkar

---

## Problem Statement

For a quadratic integer $\beta > 1$ with minimal polynomial $x^2 - a x + b = 0$ ($a, b \in \mathbb{Z}$) and Galois conjugate $\beta'$, let $\mathbb{N}_0[\beta] = \{\sum_{k=0}^m c_k \beta^k : c_k \in \mathbb{N}_0\}$ and let $b_\beta(\alpha)$ denote the number of distinct representations $\alpha = \sum_{k=0}^m c_k \beta^k$ with $c_k \in \mathbb{N}_0$ (normalized without trailing zeros).

> **Problem 4 (Zindulka, `arXiv:2612.06707v1`, Section 6):** Characterize the quadratic integers $\beta > 1$ such that $b_\beta(\mathbb{N}_0[\beta]) = \mathbb{N}$.

Previously, only the case $\beta, \beta' > 1$ with $\min(\beta, \beta') < 2$ was settled affirmatively by Kala and Zindulka (*Ramanujan J.* 64 (2024), 537–551).

---

## Summary of Results

We resolve two complementary regimes of Problem 4 unconditionally:

1. **Theorem 1 (Super-Polynomial Sparsity & Non-Surjectivity for $-\beta \le \beta' < 0$, i.e., $a \ge 0, b < 0$):**
   For **every** quadratic integer $\beta > 1$ with negative conjugate $\beta' < 0$, the image $b_\beta(\mathbb{N}_0[\beta])$ is not only non-surjective—it has super-polynomial sparsity:
   $$\#\bigl(b_\beta(\mathbb{N}_0[\beta]) \cap [1, x]\bigr) \le C_\beta \exp\!\bigl(4\sqrt{\log B \cdot \log x}\bigr) = o(x^\varepsilon) \quad \text{for every } \varepsilon > 0,$$
   where $B = a - b + 1$ (for $a \ge 1$) or $B = -b$ (for $a = 0$, $\beta = \sqrt{d}$). In particular, $5 \notin b_\phi(\mathbb{N}_0[\phi])$ for the golden ratio $\phi = (1+\sqrt{5})/2$, $12 \notin b_{1+\sqrt{2}}(\mathbb{N}_0[1+\sqrt{2}])$, and $3 \notin b_{\sqrt{2}}(\mathbb{N}_0[\sqrt{2}])$.

2. **Theorem 2 (First Infinite Surjective Family in the $0 < \beta' < 1$ Regime):**
   For **every** quadratic integer $\beta > 1$ with $x^2 - a x + b = 0$ satisfying $b \ge 3$ and $b + 2 \le a \le 2b - 1$ (all of which satisfy $0 < \beta' < \frac{b}{b+1} < 1 < \beta$, strictly outside Kala–Zindulka [17]), the explicit sequence $\alpha_n = b + \sum_{k=2}^{n+1} \beta^k \in \mathbb{N}_0[\beta]$ has **exactly** $n + 1$ representations for every $n \ge 1$ (along with $b_\beta(1) = 1$), proving
   $$b_\beta(\mathbb{N}_0[\beta]) = \mathbb{N}.$$
   The upper boundary $a = 2b - 1$ is sharp for this telescoping chain: at $a = 2b$, $b_\beta(\alpha_3) = 5 > 4$ because $a - b = b$ triggers an extra rewrite $\beta^3 + b\beta = a\beta^2$.

<p align="center">
  <img src="../../assets/zindulka_quadratic_base_surjectivity.svg" alt="Phase diagram, sparsity bound, and telescoping chain for Zindulka Problem 4" width="880" />
</p>

---

## Artifacts

| File | Description |
| :--- | :--- |
| [`proof.md`](proof.md) | Complete human-readable mathematical proof of Theorems 1 and 2 |
| [`audit.md`](audit.md) | Statement fidelity audit, Lean 4 `#print axioms` output, and `verify.py` summary |
| [`QuadraticBaseSurjectivity.lean`](QuadraticBaseSurjectivity.lean) | Pure Lean 4 core (`v4.36.0`) formalization (zero Mathlib, zero `sorry`, zero `native_decide`) |
| [`verify.py`](verify.py) | Standalone zero-dependency Python 3 verifier |
| [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf) | Self-contained LaTeX manuscript and compiled PDF |
