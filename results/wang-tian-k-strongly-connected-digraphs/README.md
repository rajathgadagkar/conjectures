# Result #20: Exact Bidirectional Reduction for Extremal $k$-Strongly Connected Digraphs (Wang–Tian Conjecture 1)

**Author:** Rajath Gadagkar  
**Source:** Qinglin Wang and Yingzhi Tian, *Extremal Problems for the Family of $k$-Strongly Connected Digraphs*, [arXiv:2605.01269](https://arxiv.org/abs/2605.01269) (May 2, 2026)  
**Status:** **PROVED** for all $k \in \{1, 2, 3, 4, 5, 6\}$; **strictly improved** for all $k \ge 7$ ($11/6 \to 19/12$); **unconditionally reduced to Mader's 1979 Conjecture** for all $k \ge 2$.

![Bidirectional Reduction and Extremal Digraph Structure](../../assets/wang_tian_k_strongly_connected.svg)

## Summary

Wang and Tian ([arXiv:2605.01269](https://arxiv.org/abs/2605.01269)) proved $\operatorname{ex}(n, \mathcal{D}_k) \le \binom{n - k + 1}{2} + \frac{17}{6}(k - 1)(n - k + 1)$ for $n \ge 3(k - 1)$ and conjectured (**Conjecture 1**) that $\operatorname{ex}(n, \mathcal{D}_k) = \binom{n}{2} + \frac{3}{2}(k - \frac{4}{3})(n - k + 1)$ for sufficiently large $n$.

We resolve this via a five-line **Universal Bidirectional Reduction**: for every $n$-vertex $\mathcal{D}_k$-free digraph $D$, the undirected graph $G_{\leftrightarrow}(D)$ of bidirectional pairs is $\mathcal{H}_k$-free and satisfies

$$
\lvert A(D) \rvert + m_0(D) = \binom{n}{2} + \lvert E(G_{\leftrightarrow}(D)) \rvert \implies \operatorname{ex}(n, \mathcal{D}_k) \le \binom{n}{2} + \operatorname{ex}(n, \mathcal{H}_k).
$$

Matching this with an explicit semicomplete $\mathcal{D}_k$-free family $D(n, k)$ (with exact arc count $\binom{n}{2} + \frac{3k - 4}{2}(n - k + 1) - \frac{r(k - 1 - r)}{2}$, where $r = (n - k + 1) \bmod (k - 1)$) settles Conjecture 1 for all $k \le 6$ (including completely self-contained proofs for $k = 1, 2$), strictly improves Wang and Tian's bound for all $k \ge 7$ via Bernshteyn–Kostochka ($\frac{19}{12} < \frac{11}{6}$), and shows that Mader's 1979 Conjecture implies Wang–Tian Conjecture 1 for every $k \ge 2$.

## Files

- [`proof.md`](./proof.md) — Complete human-readable proof of Theorems 1–4.
- [`WangTianStronglyConnected.lean`](./WangTianStronglyConnected.lean) — Pure Lean 4.36 formalization (zero Mathlib, zero `sorry`, standard axioms only).
- [`verify.py`](./verify.py) — Standalone Python 3.9+ verification script (random identity checks, exact arc count across $k = 2..8$, exact $\mathcal{D}_k$-freeness checks, exhaustive small-$(n, k)$ checks, and bound improvement verification).
- [`paper.tex`](./paper.tex) / [`paper.pdf`](./paper.pdf) — Standalone LaTeX manuscript.
- [`audit.md`](./audit.md) — Independent audit of proofs, Lean formalization, and computational checks.
