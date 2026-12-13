# Result #20: Exact Bidirectional Reduction for Extremal $k$-Strongly Connected Digraphs (`arXiv:2605.01269`)

**Author:** Rajath Gadagkar  
**Source:** Qinglin Wang and Yingzhi Tian, *Extremal Problems for the Family of $k$-Strongly Connected Digraphs*, [arXiv:2605.01269](https://arxiv.org/abs/2605.01269) (May 2, 2026)  
**Outcome:** **Proved** for $k = 2$ (all $n \ge 2$) and for $k \in \{3, 4, 5, 6\}$ with sufficiently large $n$ and $(k - 1) \mid n$ (plus exact floor for $k = 3$ and sufficiently large $n$, and additive window $\frac{r(k-1-r)}{2}$ for $k \in \{4, 5, 6\}$ when $(k-1) \nmid n$); **new bound** for $\frac{5}{2}(k-1) \le n < 3(k-1)$ and **strict improvement** for all $k \ge 7$ and $n \ge 3(k - 1)$ ($11/6 \to 19/12$, closing 75% of the gap to $3/2$); **unconditionally reduced to Mader's 1979 Conjecture** for all $k \ge 2$ whenever $(k - 1) \mid n$.

---

## Problem

In *Extremal Problems for the Family of $k$-Strongly Connected Digraphs* ([arXiv:2605.01269](https://arxiv.org/abs/2605.01269), May 2, 2026), Qinglin Wang and Yingzhi Tian proved for $n \ge 3(k - 1)$ that

$$
\mathrm{ex}(n, \mathcal{D}_k) \le \binom{n - k + 1}{2} + \frac{17}{6}(k - 1)(n - k + 1) = \binom{n}{2} + \frac{11}{6}(k - 1)(n - k + 1) - \binom{k - 1}{2},
$$

and conjectured (**Conjecture 1**, for $k \ge 2$) that for sufficiently large $n$,

$$
\mathrm{ex}(n, \mathcal{D}_k) = \binom{n}{2} + \frac{3}{2}\left(k - \frac{4}{3}\right)(n - k + 1).
$$

## Proof Summary

1. **Universal Bidirectional Reduction (Theorem 1):** For every $n$-vertex $`\mathcal{D}_k`$-free simple digraph $D$, the undirected graph $`G_{\leftrightarrow}(D)`$ of bidirectional pairs is $`\mathcal{H}_k`$-free and satisfies

$$
\lvert A(D) \rvert + m_0(D) = \binom{n}{2} + \lvert E(G_{\leftrightarrow}(D)) \rvert \implies \mathrm{ex}(n, \mathcal{D}_k) \le \binom{n}{2} + \mathrm{ex}(n, \mathcal{H}_k),
$$

with equality $|A(D)| = \binom{n}{2} + |E(G_{\leftrightarrow}(D))|$ iff $D$ is semicomplete ($m_0(D) = 0$).

2. **Exact Arc Count of $D(n, k) = \mathcal{D}_U(n, k)$ (Theorem 2):** For Wang and Tian's semicomplete $`\mathcal{D}_k`$-free family $D(n, k) = \mathcal{D}_U(n, k)$ (`arXiv:2605.01269`, Definition 4.1 & Theorem 4.2), writing $n - (k - 1) = q(k - 1) + r$ ($0 \le r \le k - 2$), Theorem 1(1) gives the exact arc count $`\binom{n}{2} + \frac{3k - 4}{2}(n - k + 1) - \frac{r(k - 1 - r)}{2}`$ for all $n \ge k$, matching Conjecture 1 whenever $(k - 1) \mid n$.
3. **Resolution for $k = 2$ and $`k \in \{3, 4, 5, 6\}`$ with $(k - 1) \mid n$ (Theorem 3 & Corollary 1):** Completely self-contained proofs for $k = 1$ ($`\mathrm{ex}(n, \mathcal{D}_1) = \binom{n}{2}`$, base case outside Conjecture 1's range) and $k = 2$ ($`\mathrm{ex}(n, \mathcal{D}_2) = \binom{n}{2} + (n - 1)`$, all $n \ge 2$). For $`k \in \{3, 4, 5, 6\}`$, Theorem 1 + Mader (1972, 1979) + Theorem 2 proves Conjecture 1 for all sufficiently large $n$ with $(k - 1) \mid n$ (exact floor $`\binom{n}{2} + \lfloor \frac{5}{2}(n - 2) \rfloor`$ for $k = 3$ and sufficiently large $n$; pinned within $\frac{r(k-1-r)}{2}$ for $k \in \{4, 5, 6\}$ when $(k-1) \nmid n$).
4. **Bounds for All $k \ge 7$ & Reduction to Mader's Conjecture (Corollary 1):** Combining Theorem 1 with Bernshteyn–Kostochka (2016, `arXiv:1504.03758`) gives $`\mathrm{ex}(n, \mathcal{D}_k) \le \binom{n}{2} + \frac{19}{12}(k - 1)(n - k + 1)`$ for $n \ge \frac{5}{2}(k - 1)$ — a new bound for $\frac{5}{2}(k-1) \le n < 3(k-1)$ and a strict improvement over Wang–Tian for all $n \ge 3(k - 1)$ by $\frac{k-1}{4}(n - 3k + 5)$, closing 75% of the gap to $3/2$.

<p align="center">
  <img src="../../assets/wang_tian_k_strongly_connected.svg" alt="Bidirectional Reduction and Extremal Digraph Structure for Wang-Tian Conjecture 1" width="880" />
</p>

## Files

- [`proof.md`](proof.md) — Complete human-readable proof.
- [`WangTianStronglyConnected.lean`](WangTianStronglyConnected.lean) — Pure Lean 4.36 core formalization of Theorems 1–2, `ex_D1_upper`, and `ex_D2_upper`/`ex_D2_sharp` (zero Mathlib, zero `sorry`, standard axioms only).
- [`verify.py`](verify.py) — Standalone Python 3.9+ verifier (2,000 random digraph identity checks, 182 exact arc counts, 21 exact $`\mathcal{D}_k`$-freeness checks, exhaustive small-$(n, k)$ checks, and 460 bound-improvement checks).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf) — Self-contained LaTeX manuscript.
- [`audit.md`](audit.md) — Statement fidelity, Lean axiom, and Python verification audit.
