# Resolution of Calkin–Wilf Open Problem CW2 & Exact Maximal Order of $b_{\ell^2-2,\ell}(n)$

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Domain:** Partitions / Analytic & Additive Combinatorics  
**Target Preprint:** Michael Coons, [*The Calkin–Wilf problems on $\ell$-ary partition functions*](https://arxiv.org/abs/2611.08109) (`arXiv:2611.08109v1`, November 5, 2026)  
**Status:** **Resolved** — CW2 **Proved** (with exact finite-interval maxima and exact maximal order for all $\ell \ge 2$); Coons's Section 3 limit-inferior strict monotonicity question **Refuted** (for all $\ell \ge 2$).

<p align="center">
  <img src="../../assets/calkin_wilf_max_growth.svg" alt="Calkin-Wilf CW2 exact maximal growth exponent and alternating-digit maximizers" width="100%"/>
</p>

## Summary of Results

For integers $\ell \ge 2$ and $k \ge 0$, let $b_{k,\ell}(n)$ count the partitions of $n$ into powers of $\ell$ where each power is used at most $k$ times. In their 1998 precursor to *Recounting the rationals*, Calkin and Wilf posed nine open problems; Coons (`arXiv:2611.08109v1`) solved five of the eight remaining problems, leaving open **CW2** (*"Is $k = \ell^2 - 1$ the first time we get linear maximum growth?"*) and asking whether $\liminf_{n\to\infty} \frac{\log b_{k,\ell}(n)}{\log n}$ is strictly increasing in $k \ge \ell - 1$.

1. **Exact Finite-Interval Maximum & Affirmative Resolution of CW2 (All $\ell \ge 2$):**
   Define the generalized Fibonacci sequence $A_\ell(0) = 1$, $A_\ell(1) = \ell$, $A_\ell(m+2) = (\ell - 1)(A_\ell(m+1) + A_\ell(m))$. We prove that for every $\ell \ge 2$ and every $m \ge 0$,

$$
\max_{0 \le n < \ell^{m+1}} b_{\ell^2 - 2, \ell}(n) = A_\ell(m),
$$

   attained exactly at $n_m = \ell q_m$, where $q_m$ has alternating base-$\ell$ digits $(\ell - 1, \ell - 2, \ell - 1, \ell - 2, \dots)_\ell$. This determines the exact maximal order

$$
\limsup_{n \to \infty} \frac{\log b_{\ell^2 - 2, \ell}(n)}{\log n} = \log_\ell\!\left(\frac{\ell - 1 + \sqrt{\ell^2 + 2\ell - 3}}{2}\right) < 1,
$$

   and via the exact polynomial identity $(\ell^2 + \ell - 1)^2 - (\ell - 1)(\ell + 1)(\ell^2 + 2\ell) = 1$, establishes the elementary bound $(\ell + 1)^m b_{k,\ell}(n) \le 2(\ell^2 + \ell - 1)^m$ for all $k \le \ell^2 - 2$ and $n < \ell^{m+1}$. Since $b_{\ell^2-1,\ell}(n) = \lfloor n/\ell \rfloor + 1$, $k = \ell^2 - 1$ is indeed the exact threshold for linear maximum growth.

2. **Refutation of Limit-Inferior Strict Monotonicity (All $\ell \ge 2$):**
   For every $\ell \ge 2$, every $\ell - 1 \le k \le 2\ell - 2$, and every $m \ge 0$, we prove $b_{k,\ell}(\ell^m - 1) = 1$. Hence $\liminf_{n\to\infty} \frac{\log b_{k,\ell}(n)}{\log n} = 0$ across the entire plateau $[\ell - 1, 2\ell - 2]$, disproving strict monotonicity of the limit inferior for every base $\ell \ge 2$.

## Files

- [`proof.md`](proof.md) — Complete self-contained mathematical proof
- [`audit.md`](audit.md) — Statement fidelity, Lean 4 `#print axioms` table, and verification summary
- [`paper.pdf`](paper.pdf) ([`paper.tex`](paper.tex)) — Typeset LaTeX paper
- [`CalkinWilfMaxGrowth.lean`](CalkinWilfMaxGrowth.lean) — Pure Lean 4 core formalization (zero Mathlib, zero `sorry`, zero `native_decide`)
- [`verify.py`](verify.py) — Standalone Python 3.9+ verification script

## Quick Verification

```bash
python3 results/coons-calkin-wilf-max-growth/verify.py
lean results/coons-calkin-wilf-max-growth/CalkinWilfMaxGrowth.lean
```
