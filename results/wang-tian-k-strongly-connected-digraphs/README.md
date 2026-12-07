# Result #20: Exact Bidirectional Reduction for Extremal $k$-Strongly Connected Digraphs (`arXiv:2605.01269`)

**Author:** Rajath Gadagkar  
**Source:** Qinglin Wang and Yingzhi Tian, *Extremal Problems for the Family of $k$-Strongly Connected Digraphs*, [arXiv:2605.01269](https://arxiv.org/abs/2605.01269) (May 2, 2026)  
**Outcome:** **Proved** for all $`k \in \{1, 2, 3, 4, 5, 6\}`$; **strictly improved** for all $k \ge 7$ ($11/6 \to 19/12$, closing 67% of the gap to $3/2$); **unconditionally reduced to Mader's 1979 Conjecture** for all $k \ge 2$.

---

## Problem

In *Extremal Problems for the Family of $k$-Strongly Connected Digraphs* ([arXiv:2605.01269](https://arxiv.org/abs/2605.01269), May 2, 2026), Qinglin Wang and Yingzhi Tian proved for $n \ge 3(k - 1)$ that

$$
\mathrm{ex}(n, \mathcal{D}_k) \le \binom{n - k + 1}{2} + \frac{17}{6}(k - 1)(n - k + 1) = \binom{n}{2} + \frac{11}{6}(k - 1)(n - k + 1) - \binom{k - 1}{2},
$$

and conjectured (**Conjecture 1**) that for sufficiently large $n$,

$$
\mathrm{ex}(n, \mathcal{D}_k) = \binom{n}{2} + \frac{3}{2}\left(k - \frac{4}{3}\right)(n - k + 1).
$$

## Proof Summary

1. **Universal Bidirectional Reduction (Theorem 1):** For every $n$-vertex $`\mathcal{D}_k`$-free simple digraph $D$, the undirected graph $`G_{\leftrightarrow}(D)`$ of bidirectional pairs is $`\mathcal{H}_k`$-free and satisfies

$$
\lvert A(D) \rvert + m_0(D) = \binom{n}{2} + \lvert E(G_{\leftrightarrow}(D)) \rvert \implies \mathrm{ex}(n, \mathcal{D}_k) \le \binom{n}{2} + \mathrm{ex}(n, \mathcal{H}_k).
$$

2. **Explicit Semicomplete Extremal Family $D(n, k)$ (Theorem 2):** For every $k \ge 2$ and $n \ge k$ with $n - (k - 1) = q(k - 1) + r$ ($0 \le r \le k - 2$), the semicomplete digraph $D(n, k)$ (transitive separator $S$ of size $k - 1$, complete blocks $`B_0, \dots, B_{q-1}`$ of size $k - 1$ plus remainder block of size $r$, forward arcs $`B_i \to B_j`$, and all bidirectional arcs $`S \leftrightarrow V \setminus S`$) is $`\mathcal{D}_k`$-free with exact arc count $`\binom{n}{2} + \frac{3k - 4}{2}(n - k + 1) - \frac{r(k - 1 - r)}{2}`$, matching Conjecture 1 whenever $(k - 1) \mid n$.
3. **Resolution for $`k \in \{1, 2, 3, 4, 5, 6\}`$ (Theorem 3):** Completely self-contained proofs for $k = 1$ ($`\mathrm{ex}(n, \mathcal{D}_1) = \binom{n}{2}`$, all $n \ge 1$) and $k = 2$ ($`\mathrm{ex}(n, \mathcal{D}_2) = \binom{n}{2} + (n - 1)`$, all $n \ge 2$). For $`k \in \{3, 4, 5, 6\}`$, Theorem 1 + Mader (1972, 1979) + Theorem 2 proves Conjecture 1 for all sufficiently large $n$ with $(k - 1) \mid n$ (and exact floor $`\binom{n}{2} + \lfloor \frac{5}{2}(n - 2) \rfloor`$ for $k = 3$ and all $n \ge 4$).
4. **Improvement for All $k \ge 7$ & Reduction to Mader's Conjecture (Theorem 4):** Combining Theorem 1 with Bernshteyn–Kostochka (2015) gives $`\mathrm{ex}(n, \mathcal{D}_k) \le \binom{n}{2} + \frac{19}{12}(k - 1)(n - k + 1)`$ for $n \ge \frac{5}{2}(k - 1)$, strictly improving Wang–Tian's bound for all $n \ge 3k - 4$ and closing 67% of the gap to $3/2$.

<p align="center">
  <img src="../../assets/wang_tian_k_strongly_connected.svg" alt="Bidirectional Reduction and Extremal Digraph Structure for Wang-Tian Conjecture 1" width="880" />
</p>

## Files

- [`proof.md`](proof.md) — Complete human-readable proof of Theorems 1–4.
- [`WangTianStronglyConnected.lean`](WangTianStronglyConnected.lean) — Pure Lean 4.36 core formalization (zero Mathlib, zero `sorry`, standard axioms only).
- [`verify.py`](verify.py) — Standalone Python 3.9+ verifier (2,000 random digraph identity checks, 182 exact arc counts, 21 exact $`\mathcal{D}_k`$-freeness checks, exhaustive small-$(n, k)$ checks, and 460 bound-improvement checks).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf) — Self-contained LaTeX manuscript.
- [`audit.md`](audit.md) — Statement fidelity, Lean axiom, and Python verification audit.
