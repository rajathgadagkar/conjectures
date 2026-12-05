# Proof of Ashburn's Conjecture 15 on Minimal Multiplicity in the Kimberling Array

**Author:** Rajath Gadagkar  
**Target paper:** Alex Ashburn, *On three conjectures of Kimberling concerning the array $\lfloor k \varphi^n \rfloor$*, [arXiv:2610.05776v1](https://arxiv.org/abs/2610.05776) (October 5, 2026)  
**Target statement:** Conjecture 15 (Section 5)  
**Verdict:** **PROVED** (in full, for all $v \ge 2$, via a stronger Pairwise Intersection Theorem)

![Galois-norm proof of Ashburn's Conjecture 15](../../assets/kimberling_lucas_minimality.svg)

## Summary

Let $\varphi = (1+\sqrt{5})/2$ be the golden ratio and let $R_m = \{\lfloor k \varphi^m \rfloor : k \ge 1\}$ be the $m$-th row of the Kimberling array (OEIS A128440). For each positive integer $N$, let $\mathcal{M}(N) = \{m \ge 1 : N \in R_m\}$ and $a(N) = \lvert \mathcal{M}(N) \rvert$ (OEIS A358359). Ashburn proved that the odd Lucas numbers $L_{4v-5}$ satisfy $a(L_{4v-5}) = v$ for all $v \ge 2$, verified numerically up to $N \le 10^8$ that $L_{4v-5}$ is the smallest integer with $a(N) = v$ for $2 \le v \le 10$, and conjectured that this holds for all $v \ge 2$ (Conjecture 15).

We prove Conjecture 15 completely for all $v \ge 2$ by establishing a stronger structural lower bound:

1. **Pairwise Intersection Theorem:** For all integers $1 \le i < j$ and $N \ge 1$, if $N \in R_i \cap R_j$, then

$$
N \ge L_{2i+1}.
$$

Moreover, equality is attained if and only if $i$ is odd (with $j = 2i+1$, $k_i = L_{i+1}$, $k_j = 1$); for even $i$, every element of $R_i \cap R_j$ is strictly greater than $L_{2i+1}$.

2. **Resolution of Conjecture 15:** If $a(N) \ge v \ge 2$, write $\mathcal{M}(N) = \{m_1 < m_2 < \dots < m_v\}$. Because consecutive rows are disjoint ($R_m \cap R_{m+1} = \emptyset$, proved in one line from $F_{m+1}\varphi + F_m = \varphi^{m+1}$), we have $m_{r+1} \ge m_r + 2$ for each $r$, so $m_{v-1} \ge 2v - 3$. Applying the Pairwise Intersection Theorem to $i = m_{v-1} < m_v = j$ yields

$$
N \ge L_{2 m_{v-1} + 1} \ge L_{4v - 5}.
$$

Together with the exact characterization $\mathcal{M}(L_{4v-5}) = \{1, 3, \dots, 2v - 3, 4v - 5\}$ (so $a(L_{4v-5}) = v$), $L_{4v-5}$ is the unique least positive integer with $a(N) = v$ (and indeed with $a(N) \ge v$) for every $v \ge 2$.

## Files

| File | Description |
| --- | --- |
| [`proof.md`](proof.md) | Complete self-contained mathematical proof |
| [`KimberlingLucasMinimality.lean`](KimberlingLucasMinimality.lean) | Pure Lean 4 core formalization (zero Mathlib, zero `sorry`, standard axioms only) |
| [`verify.py`](verify.py) | Standalone Python 3.9+ exact integer verification script |
| [`audit.md`](audit.md) | Independent verification and axiom audit |
| [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf) | Publication-ready LaTeX manuscript and compiled PDF |

## Quick Verification

```bash
python3 verify.py
lean KimberlingLucasMinimality.lean
```
