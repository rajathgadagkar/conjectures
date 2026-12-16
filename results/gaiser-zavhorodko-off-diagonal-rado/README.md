# Proof of Gaiser–Zavhorodko Open Problem 5.1 (`arXiv:2612.02949v1`)

**Domain:** Combinatorics / Ramsey Theory on the Integers (`math.CO`)  
**Source:** Collier Gaiser and Mykyta Zavhorodko, *Off-diagonal Rado numbers for equations with unit fractions*, [arXiv:2612.02949v1](https://arxiv.org/html/2612.02949v1) (December 2, 2026), Section 5, Open Problem 5.1.  
**Outcome:** **Proved Unconditionally** — $f(\mathcal{L}_k, \mathcal{U}_\ell) \le (k+1)\ell$ for every $k \ge 2$ and every $\ell \ge k^3 + 12k^2 + 10$.

---

## Problem Statement

For integers $k, \ell \ge 2$, let $\mathcal{L}_k$ be the linear equation $x_1 + \dots + x_k = y$ and let $\mathcal{U}_\ell$ be the unit-fraction equation
$$\frac{1}{x_1} + \frac{1}{x_2} + \dots + \frac{1}{x_\ell} = \frac{1}{y}.$$
The off-diagonal Rado number $f(\mathcal{L}_k, \mathcal{U}_\ell)$ is the least positive integer $N$ such that every 2-coloring of $\{1, \dots, N\}$ into Red and Blue yields either a Red solution to $\mathcal{L}_k$ or a Blue solution to $\mathcal{U}_\ell$.

Gaiser and Zavhorodko proved $f(\mathcal{L}_k, \mathcal{U}_\ell) \ge k\ell + k - 1$ for $2 \le k \le \ell$ (Theorem 4.1) and $f(\mathcal{L}_k, \mathcal{U}_\ell) \le 3k\ell$ for $k \ge 4, \ell \ge k^2$ (Theorem 4.4), and asked in **Open Problem 5.1**:
> *Let $k \in \mathbb{N} \setminus \{1\}$. Is it true that $f(\mathcal{L}_k, \mathcal{U}_\ell) \le (k+1)\ell$ for all sufficiently large $\ell$?*

## Main Result

**Theorem.** For every integer $k \ge 2$ and every integer $\ell \ge k^3 + 12k^2 + 10$,
$$f(\mathcal{L}_k, \mathcal{U}_\ell) \le (k+1)\ell.$$

Combined with Theorem 4.1 of Gaiser–Zavhorodko, this pins $f(\mathcal{L}_k, \mathcal{U}_\ell)$ inside the strip $[k\ell + k - 1,\, (k+1)\ell]$ for all $k \ge 2$ and $\ell \ge k^3 + 12k^2 + 10$.

<p align="center">
  <img src="../../assets/gaiser_zavhorodko_off_diagonal_rado.svg" alt="Proof Architecture for Gaiser-Zavhorodko Open Problem 5.1" width="880" />
</p>

## Proof Overview

Every contradiction uses **only 1-term and 2-term** $\mathcal{U}_\ell$ identities (at most two distinct denominators on the left-hand side):

1. **1-Term Identity:** $\frac{\ell}{b\ell} = \frac{1}{b}$, so $b \in B \implies b\ell \in R$.
2. **Symmetric Shift Lemma:** For $m \equiv \ell \pmod 2$ with $0 \le m < \ell$, $\frac{(\ell-m)/2}{b(\ell-m)} + \frac{(\ell+m)/2}{b(\ell+m)} = \frac{1}{b}$, so $b \in B$ forces at least one of $b(\ell-m), b(\ell+m)$ to be Red.
3. **Unified 2-Term Identity:** $\frac{ua}{qv(u+v)a} + \frac{\ell - ua}{q(u+v)(\ell - ua)} = \frac{1}{qv}$ (covering $(q,v,u) \in \{(1,1,1), (1,1,2), (1,2,1), (1,3,1), (3,1,1)\}$).
4. **Doubling & Even-Straddle Lemma ($b = 2$):** $\frac{x-\ell}{x} + \frac{2\ell-x}{2x} = \frac{1}{2}$ for $\ell < x < 2\ell$. When $1 \in R$ and $2 \in B$, no Red integer $R_0 \in [2\ell + k + 1, \min(N, 4\ell-1) - (k-1)]$ with $R_0 \equiv k - 1 \pmod 2$ can exist.

Splitting on $\Delta(1)$:
- **Case 1 ($\Delta(1) = B$):** Forces $\ell \in R, k\ell \in B, k \in R, k^2 \in B$. For even $\ell$, `SymShift(b=1, m=(k-1)k)` finishes immediately; for odd $\ell$ and odd $k$, all evens $\le \ell - k^2$ are Blue, forcing Red $2\ell$ and $2(\ell - (k-1)k/2)$; for odd $\ell$ and even $k$, all odds $\le \ell - k^2$ are Blue, forcing Red $3\ell$ and $3(\ell - 2a)$, closed with $r_0 = k$ (when $6 \mid (k-1)k$) or $r_0 = 2k^2 - k \in R$ via two Symmetric Shift bounces (when $k \equiv 2 \pmod 6$).
- **Case 2 ($\Delta(1) = R$):** Forces $k \in B$; let $b = \min\{x \ge 1 : \Delta(x) = B\} \in [2, k]$.
  - If $b \ge 3$, the Red sum interval $[k-1, (k-1)(b-1)]$ hits a multiple $bm$ with $m \equiv \ell \pmod 2$ for every pair except $(k, b) = (3, 3)$ (closed by a 6-line chain $12 + 12 + 24 = 48$) and $(k, b) = (5, 3)$ (closed by a 4-line chain via $(3, 1, 1)$).
  - If $b = 2$, `SymShift(b=2)` forces $r \in B$ whenever $k - 2 + r \equiv 2\ell \pmod 4$, and $(1, 2, 1)$ links $6a \leftrightarrow 3(\ell - a)$; pairing these with the Even-Straddle Lemma closes all even $k \ge 2$ and all odd $k \ge 3$.

---

## Artifacts & Reproduction

| File | Description |
| :--- | :--- |
| [`OffDiagonalRadoUnitFractions.lean`](OffDiagonalRadoUnitFractions.lean) | Pure Lean 4 core formalization (`v4.36.0`, zero Mathlib, zero `sorry`) |
| [`verify.py`](verify.py) | Standalone zero-dependency Python 3 verifier (168 symbolic `(k, l)` pairs + 4 DPLL instances) |
| [`proof.md`](proof.md) | Complete human-readable mathematical proof |
| [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf) | Self-contained 6-page LaTeX manuscript and compiled PDF |
| [`audit.md`](audit.md) | Statement fidelity, Lean 4 kernel & axiom audit, and Python verification log |

```bash
# Run independent Python 3 verifier
python3 results/gaiser-zavhorodko-off-diagonal-rado/verify.py

# Kernel-verify Lean 4 proof and check axioms
lean results/gaiser-zavhorodko-off-diagonal-rado/OffDiagonalRadoUnitFractions.lean
```
