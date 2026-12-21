# Negative Answer to Question 3.3 & Linear Growth $M(r) = \Theta(r)$ for Question 3.4 (`arXiv:2612.25432v1`)

**Author:** Rajath Gadagkar  
**aiXiv:** [aiXiv:2612.07855](https://aixiv.online/abs/2612.07855)  
**Source Preprint:** Hùng Việt Chu, *When Undergraduates Become Discoverers: Finite Reduction, MSTD Sets, and Fibonacci Numbers*, [arXiv:2612.25432v1](https://arxiv.org/abs/2612.25432) [math.NT], December 15, 2026.

## Overview

In `arXiv:2612.25432v1`, Chu proved that every sequence $(A_n)$ of finite MSTD sets ($|A_n + A_n| > |A_n - A_n|$) with $|A_n| \to \infty$ has wildcard density $\liminf_{n \to \infty} |A_n \setminus \mathcal{F}| / |A_n| \ge 1 - \alpha_0 = 0.4030317168\ldots$, where $\alpha_0$ is the root in $(0, 1)$ of $\alpha^2(2 - \alpha) = 1/2$, and asked:

- **Question 3.3:** Does the infimal wildcard density $\beta(\mathcal{F})$ equal $1 - \alpha_0$?
- **Question 3.4:** How does $M(r) = \max\{|A \cap \mathcal{F}| : A \text{ MSTD}, |A \setminus \mathcal{F}| = r\}$ grow as $r \to \infty$ (and what is $M(3)$)?

We **answer Question 3.3 in the negative** and **establish $M(r) = \Theta(r)$ for Question 3.4** (the exact finite value $M(3)$ remains open):

1. **Symmetry-Collision Trade-Off (Question 3.3):** Every integer has at most $3$ positive Fibonacci summands in a two-term sum, forcing $6|B - B| + 7|U| + 6 \le 6\binom{|A|+1}{2}$ for every MSTD set $A = B \cup W$ with $B \subseteq \mathcal{F} \setminus \{0\}$. Passing to the limit yields $\alpha^2(13 - 7\alpha) \le 3$, so $\beta(\mathcal{F}) \ge 1 - \alpha_1 = 0.4209252841\ldots > 0.4030317168\ldots = 1 - \alpha_0$ (with exact rational separation $\alpha_1 < 0.58 < 0.59 < \alpha_0$).
2. **Linear Asymptotic Growth (Question 3.4):** Combining $\limsup M(r)/r \le \alpha_1/(1 - \alpha_1) = 1.3757185364\ldots$ (and $M(r) \le 3r + 10$ for all $r \ge 3$) with the $18$-fold base-$29$ tensor power of Hegarty's $8$-element MSTD set ($26^{18} - 2 \cdot 25^{18} > 0$) tensored with a powers-of-$3$ Sidon set and shifted into $\mathbb{Z}_{< 0}$ proves $M(r) \ge \lfloor r / 10^{10} \rfloor$ for all $r \ge 10^{10} \cdot 8^{18}$, establishing $M(r) = \Theta(r)$.

<p align="center">
  <img src="../../assets/chu_fibonacci_mstd_discrepancy.svg" alt="Symmetry-Collision Trade-Off and Tensor-Sidon Linear Growth for Chu Questions 3.3 and 3.4" width="880" />
</p>

## Artifacts

- [`proof.md`](proof.md) — Complete human-readable mathematical proof
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf) — Self-contained LaTeX manuscript and compiled PDF
- [`FibonacciMSTDDiscrepancy.lean`](FibonacciMSTDDiscrepancy.lean) — Pure Lean 4 core formalization (`v4.36.0`, zero Mathlib, zero `sorry`)
- [`verify.py`](verify.py) — Standalone zero-dependency Python 3 verifier
- [`audit.md`](audit.md) — Statement fidelity, Lean 4 axiom check, and Python verification log
