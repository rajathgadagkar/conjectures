# Proof of Byun–Poznanović Conjecture 1.1(a)–(b) for $\ell = 2$ and All $a > 0$ (`arXiv:2604.14639`)

**Author:** Rajath Gadagkar  
**Outcome:** **Proved unconditionally for $\ell = 2$ and all $a \in \mathbb{R}_+$ (all $m \ge 1$, zero exceptions)** + exact failure thresholds $\ell \ge 5$ (denominator) and $\ell \ge 8$ ($m = 3$)

---

## Problem

In *Unimodality and log-concavity of generalized Glasby-Paseman sequences* ([arXiv:2604.14639v1](https://arxiv.org/abs/2604.14639), April 16, 2026), Seok Hyun Byun and Svetlana Poznanović study the two-parameter sequence

$$
g_{m, \ell, a}(r) = \frac{\sum_{i=0}^{r} \binom{m}{i}^\ell a^{\ell i}}{\sum_{i=0}^{r} \binom{r}{i}^\ell a^{\ell i}} \qquad (0 \le r \le m),
$$

conjecturing unimodality for all $m, \ell \in \mathbb{Z}_+, a \in \mathbb{R}_+$ (Conjecture 1.1(a)) and log-concavity for all sufficiently large $m$ (Conjecture 1.1(b)). They proved the conjecture only at the single point $(\ell, a) = (2, 1)$.

## Proof Summary

1. **Strict Log-Convexity of $D_2(r; x)$ for All $x > 0$ (Theorem 1):** Writing $x = a^2 > 0$, we prove the exact Legendre 3-term recurrence $(r+1) D_2(r+1; x) = (2r+1)(1+x) D_2(r; x) - r(1-x)^2 D_2(r-1; x)$ from a 2-line binomial absorption identity, deduce the exact Legendre–Turán identity for $T_r(x) = D_2(r-1; x) D_2(r+1; x) - D_2(r; x)^2$, and apply the Pascal growth bound $D_2(r; x) \ge (1+x) D_2(r-1; x)$ to prove $T_r(x) > 0$ for every $r \ge 1$ and every $x > 0$.
2. **Strict Log-Concavity of Weighted Partial Sums $N_\ell(m, r; x)$ (Theorem 2):** For every $m \ge 2, \ell \ge 1, x > 0$, $S_r^2 - S_{r-1} S_{r+1} = c_r c_0 + \sum_{i=0}^{r-1}(c_r c_{i+1} - c_{r+1} c_i) > 0$.
3. **Complete Proof for $\ell = 2$ and All $a \in \mathbb{R}_+$ (Theorem 3):** Combining Theorems 1 and 2 yields strict log-concavity (hence unimodality) of $g_{m, 2, a}(r)$ for **every** $m \ge 1$ and **every** $a > 0$ with zero exceptions.
4. **Sharp Thresholds for Higher $\ell$ (Theorem 4):** At $a = 1, r = 2$, $D_\ell(2; 1)^2 - D_\ell(1; 1) D_\ell(3; 1) = 4^\ell + 4 \cdot 2^\ell - 4 \cdot 3^\ell > 0$ for all $\ell \ge 5$, and at $m = 3, r = 2$, $g_{3, \ell, 1}(2)^2 < g_{3, \ell, 1}(1) g_{3, \ell, 1}(3)$ for all $\ell \ge 8$ (with $m = 5, r = 4$ failing at $\ell \in \{6, 7\}$).

<p align="center">
  <img src="../../assets/glasby_paseman_log_concavity.svg" alt="Proof of Byun-Poznanovic Conjecture 1.1(a)-(b) for l = 2 and all a > 0" width="880" />
</p>

## Files

- [`proof.md`](proof.md) — Complete human-readable proof (Theorems 1–4)
- [`GlasbyPasemanLogConcavity.lean`](GlasbyPasemanLogConcavity.lean) — Pure Lean 4.36 core formalization (zero Mathlib, zero `sorry`, standard axioms only)
- [`verify.py`](verify.py) — Standalone Python 3 verifier (exact polynomial identities for $r = 1..25$, 192 exact rational $\ell = 2$ sequences, and $\ell = 1..30$ thresholds)
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf) — Self-contained LaTeX manuscript
- [`audit.md`](audit.md) — Statement fidelity, Lean axiom, and Python verification audit
