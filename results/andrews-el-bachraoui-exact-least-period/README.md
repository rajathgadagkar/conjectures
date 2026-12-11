# Exact Least Period of the Two-Color Partition Function $G_k(q)$

**Source Preprint:** George E. Andrews and Mohamed El Bachraoui, *Periodicity of two-color partitions and their limits*, [`arXiv:2612.08279v1`](https://arxiv.org/abs/2612.08279) (`[math.NT]`, December 2026) — **Section 6, Remark 1**.

**Author:** Rajath Gadagkar

**Outcome:** **Proved unconditionally** for every integer $k \ge 2$: the exact least period of $G_k(q) = q S_k(q^2)$ is
$$P_{\min}(G_k) = 2 \cdot \operatorname{lcm}\!\left(\{1\} \cup \left\{d \ge 3 \text{ odd} : \left\lfloor \frac{2k - 3}{d} \right\rfloor \text{ is odd}\right\}\right),$$
dividing every positive period of $G_k(q)$.

---

## Overview

Andrews and El Bachraoui proved (Theorem 2 of `arXiv:2612.08279v1`) that $G_k(q)$ is purely periodic with period $2 N_k = 2 \operatorname{lcm}(1, 3, \dots, 2k - 3)$, noted in Remark 1 that $G_5(q)$ has smaller period $70 < 210 = 2 N_5$, and left the least-period problem open.

Writing $S_k(x) = P_k(x) / Q_k(x)$ with $Q_k(x) = \prod_{j=1}^{k-1} (1 - x^{2j-1})$, periodicity with period $2M$ is equivalent to $Q_k(x) \mid (1 - x^M) P_k(x)$ in $\mathbb{Q}[x]$. At every primitive odd $d$-th root of unity $\zeta$ ($d = 2m + 1 \ge 3$), the recurrence induces an exact alternating phase cycle of length $d$:

1. **Even Phase** ($\lfloor (2k - 3)/d \rfloor = 2a$): $v_\zeta(Q_k) = a \le v_\zeta(P_k)$ — the pole at $\zeta$ is **cleared**.
2. **Odd Phase** ($\lfloor (2k - 3)/d \rfloor = 2a + 1$): $v_\zeta(Q_k) = a + 1$ and $v_\zeta(P_k) = a$ — a **simple pole** is created and preserved, with residue proportional to $u_a N_0(\zeta) \ne 0$, where $N_0(\zeta) = \omega_1(\zeta)(-\zeta^{-m})^m \ne 0$ by a specialized finite $q$-Chu-Vandermonde identity and $u_0 = 1$, $u_{a+1} = 1 + \frac{a+1}{2a+1} u_a > 0$ via $\omega_1(\zeta)\omega_2(\zeta) = 1$.

### Exact Least Periods ($k = 2, \dots, 9$)

| $k$ | $2k - 3$ | Active Odd Orders $d \ge 3$ | $P_{\min}(G_k)$ | $2 N_k$ | Ratio $P_{\min} / (2 N_k)$ |
| :-: | :-: | :--- | --: | --: | :-: |
| 2 | 1 | $\emptyset$ | **2** | 2 | $1$ |
| 3 | 3 | $\{3\}$ | **6** | 6 | $1$ |
| 4 | 5 | $\{3, 5\}$ | **30** | 30 | $1$ |
| 5 | 7 | $\{5, 7\}$ ($d = 3$ cleared) | **70** | 210 | $1/3$ |
| 6 | 9 | $\{3, 5, 7, 9\}$ | **630** | 630 | $1$ |
| 7 | 11 | $\{3, 7, 9, 11\}$ ($d = 5$ cleared) | **1,386** | 6,930 | $1/5$ |
| 8 | 13 | $\{3, 7, 9, 11, 13\}$ | **18,018** | 90,090 | $1/5$ |
| 9 | 15 | $\{3, 5, 9, 11, 13, 15\}$ ($d = 7$ cleared) | **12,870** | 90,090 | $1/7$ |

Notably, $P_{\min}(G_k)$ is **non-monotonic**: $P_{\min}(G_9) = 12{,}870 < 18{,}018 = P_{\min}(G_8)$.

<p align="center">
  <img src="../../assets/andrews_el_bachraoui_exact_least_period.svg" alt="Cyclotomic Phase-Switching Proof of the Exact Least Period of G_k(q)" width="880" />
</p>

---

## Artifacts

| Artifact | Description |
| :--- | :--- |
| [`proof.md`](proof.md) | Complete human-readable mathematical proof |
| [`audit.md`](audit.md) | Statement fidelity, Lean 4 axiom audit, and Python verification report |
| [`ExactLeastPeriod.lean`](ExactLeastPeriod.lean) | Pure Lean 4 core formalization (`v4.36.0`, 4,901 lines, zero `sorry`, standard axioms only) |
| [`verify.py`](verify.py) | Standalone zero-dependency Python 3 verifier (5 suites) |
| [`paper.tex`](paper.tex) · [`paper.pdf`](paper.pdf) | Self-contained LaTeX manuscript and compiled PDF |

---

## Reproducing Locally

```bash
python3 verify.py
lean ExactLeastPeriod.lean
```
