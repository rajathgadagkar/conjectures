# Accumulation Points & Infinite Cantor–Bendixson Rank of the Group-Theoretical Gauss Function

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Target:** Open problem in Remark 3.4 of M. Tărnăuceanu, *On some problems regarding a group-theoretical generalization of the Gauss formula*, [`arXiv:2611.34371v1`](https://arxiv.org/abs/2611.34371) (November 25, 2026).  
**Status:** Discreteness **Refuted** & Infinite Cantor–Bendixson Rank ($\ge \omega$) **Proved** (Lean 4 core + Python verified).

![Group-Theoretical Gauss Function Accumulation Points](../../assets/gauss_group_accumulation.svg)

## Overview

For a finite group $G$, the group-theoretical Gauss function is defined by

$$
f(G) = \frac{1}{|G|} \sum_{H \le G} |\operatorname{Aut}(H)|.
$$

In Remark 3.4 of `arXiv:2611.34371v1`, Tărnăuceanu left open the problem of determining the accumulation points of $\operatorname{Im}(f)$ and deciding whether $\operatorname{Im}(f)$ is closed and discrete in $[1, \infty)$.

We refute discreteness unconditionally and establish an infinite hierarchy of accumulation points:

1. **Exact Closed Form for All Rank-2 Abelian $p$-Groups:** For every prime $p$ and all $a \ge b \ge 1$,

$$
f(\mathbb{Z}_{p^a} \times \mathbb{Z}_{p^b}) = L(p, b) - \frac{C(p, b)}{p^{a+b}}, \qquad L(p, b) = 1 + \frac{p(p^{2b} - 1)}{p + 1}, \quad C(p, b) = \frac{p(p^{4b} - 1)}{(p + 1)(p^2 + 1)}.
$$

2. **Non-Discreteness ($3 \in \operatorname{Im}(f)'$):** Setting $p = 2, b = 1$ gives $f(\mathbb{Z}_{2^a} \times \mathbb{Z}_2) = 3 - 2^{-a} \to 3$ strictly from below (also attained by the non-abelian modular $2$-groups $M_{2^{a+1}}$ for $a \ge 3$).
3. **Integer & Non-Integer Rational Accumulation Points:** Every $L(p, b)$ lies in $\operatorname{Im}(f)'$, and by coprime multiplicativity so does $L(p, b)\,f(H)$ for every finite group $H$ with $p \nmid |H|$ (e.g., $\frac{5}{2} L(p, b) \in \operatorname{Im}(f)'$ for odd primes $p$, starting at $\frac{35}{2}$).
4. **Infinite Cantor–Bendixson Rank ($\ge \omega$):** For every $r \ge 1$ and any $r$ distinct primes $p_1, \dots, p_r$, the product $\prod_{i=1}^r L(p_i, b_i)$ lies in the $r$-th derived set $\operatorname{Im}(f)^{(r)}$.

## Files

| File | Description |
| :--- | :--- |
| [`proof.md`](proof.md) | Complete self-contained mathematical proof |
| [`audit.md`](audit.md) | Statement fidelity, Lean 4 axiom audit, and Python verification summary |
| [`paper.pdf`](paper.pdf) | Typeset PDF paper ([`paper.tex`](paper.tex)) |
| [`GaussGroupAccumulation.lean`](GaussGroupAccumulation.lean) | Pure Lean 4 core formalization (zero Mathlib, zero `sorry`) |
| [`verify.py`](verify.py) | Standalone Python 3.9+ verifier with brute-force Cayley-table checks |

## Quick Verification

```bash
python3 results/tarnauceanu-gauss-group-accumulation/verify.py
lean results/tarnauceanu-gauss-group-accumulation/GaussGroupAccumulation.lean
```
