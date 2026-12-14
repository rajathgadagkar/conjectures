# Disproof of Miyadera's Conjecture 8.1 on Weighted Teachers (`arXiv:2612.00079v1`)

**Domain:** Combinatorics (`math.CO`)  
**Source Preprint:** Ryohei Miyadera, *A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle*, [arXiv:2612.00079v1](https://arxiv.org/abs/2612.00079) (Nov 30, 2026)  
**Outcome:** **Disproved unconditionally** (two explicit, strictly increasing counterexamples: $w(d) = 2^{d^2}$ for all $n = 3m + 2 \ge 11$, and $w(d) = 10^d$ for **every** integer $n \ge 16$)

<p align="center">
  <img src="../../assets/miyadera_weighted_teacher.svg" alt="Disproof of Miyadera Conjecture 8.1 via Super-Exponential and Exponential Weights" width="880" />
</p>

## Summary of Results

Miyadera (Conjecture 8.1) conjectured that for *every* nonnegative weight $w$ not identically zero, there exists $n_0(w)$ such that the optimal strategy against the $w$-teacher is `(1)` $= (\mathrm{T}, \mathrm{T}, \mathrm{F}, \mathrm{T}, \dots, \mathrm{T}, \mathrm{F}, \mathrm{T}, \mathrm{T})$ for every $n \ge n_0(w)$ with $D_i^w(n) \not\equiv 0$.

We disprove Conjecture 8.1 by two complementary constructions:

1. **Theorem 1 (Super-exponential weight $w(d) = 2^{d^2}$):** For every $m \ge 2$ ($n = 3m + 2$), the periodic sequence $\varepsilon^* = (\mathrm{T}, \mathrm{T}, \mathrm{F}, \mathrm{T}, \mathrm{T}, \mathrm{F}, \dots, \mathrm{T}, \mathrm{T})$ is the **unique** admissible sequence maximizing surplus ($d(\varepsilon^*) = m + 2$), while every other admissible sequence has $d(\varepsilon) \le m$. Because $2^{(m+2)^2} > 2^{3m+2} \cdot 2^{m^2}$, we get $D_i^w(3m+2) < 0$ for all $3 \mid i$ and $D_i^w(3m+2) > 0$ for all $3 \nmid i$. For every $m \ge 3$ ($n \ge 11$), $D_6^w(n) < 0$ and the unique optimal strategy has $m \ge 3$ False entries.
2. **Theorem 2 (Exponential weight $w(d) = 10^d$, every $n \ge 16$):** Using the exact $4 \times 4$ integer transfer matrix $A = 10 M(10)$, the length-6 prefix vector $v_6 = (20501, 30200, -10502, -203)$, and an $A^3$-invariant rational polyhedral cone $\mathcal{K}$ (on which $(A^3 u)_2 \ge 8000 u_2 = 20^3 u_2$ and $v_6 \cdot u \le -700 u_2$), we prove $D_6^w(n) < 0$ for **every** integer $n \ge 16$ across all three residue classes modulo $3$.
3. **Exponential Phase Transition:** For $w(d) = \lambda^d$, the Perron–Frobenius coefficient $c_6(\lambda)$ changes sign at $\lambda_c \approx 3.5486$, so every $\lambda > \lambda_c$ already refutes Conjecture 8.1 for all sufficiently large $n$.

## Files

- [`proof.md`](proof.md) — Complete human-readable proof
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf) — Self-contained LaTeX manuscript and compiled PDF
- [`WeightedTeacherCounterexample.lean`](WeightedTeacherCounterexample.lean) — Pure Lean 4.36.0 core formalization (zero Mathlib, zero `sorry`, standard axioms only)
- [`verify.py`](verify.py) — Standalone zero-dependency Python 3 verifier
- [`audit.md`](audit.md) — Statement fidelity, Lean axiom, and Python verification audit

## Reproducing

```bash
python3 results/miyadera-weighted-teacher-puzzle/verify.py
lean results/miyadera-weighted-teacher-puzzle/WeightedTeacherCounterexample.lean
```
