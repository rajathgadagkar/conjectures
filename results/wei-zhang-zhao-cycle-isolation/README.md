# Result #15: Compact, Unbounded Additive, and Unbounded Multiplicative Counterexamples to the Wei–Zhang–Zhao Conjecture on $C_k$-Isolation

**Author:** Rajath Gadagkar  
**Status:** Refutation sharpened for $k \ge 9$ (building on Liang & Wu, *Discrete Appl. Math.* 378, 2026, who proved the girth-restricted form for $k \in \{5, 6\}$ and refuted $k \ge 9$; $k \in \{7, 8\}$ remain open for the girth-restricted form and $k \in \{5, 6, 7, 8\}$ for the unrestricted form)  
**Target Problem:** Conjecture 1.5 of Xiaohua Wei, Gang Zhang, and Biao Zhao, *"On the $C_4$-isolation number of a graph"*, [arXiv:2310.17337v1](https://arxiv.org/abs/2310.17337) (Oct 2023), published in *Discrete Mathematics, Algorithms and Applications* ([DOI:10.1142/S1793830926500679](https://doi.org/10.1142/S1793830926500679), July 2026); prior $k \ge 9$ refutation and $k \in \{5, 6\}$ girth-restricted proof by Y. Liang and B. Wu, *"Cycle isolation in graphs"*, *Discrete Appl. Math.* **378** (2026), 1–11 ([DOI:10.1016/j.dam.2025.06.058](https://doi.org/10.1016/j.dam.2025.06.058)).

![Refutation of Wei-Zhang-Zhao Conjecture 1.5 on C_k-Isolation](../../assets/cycle_isolation_counterexamples.svg)

## Problem Statement

For a simple graph $G = (V, E)$ and an integer $k \ge 3$, a vertex subset $D \subseteq V(G)$ is a **$C_k$-isolating set** if $G - N[D]$ contains no $k$-cycle $C_k$ as a subgraph, where $N[D] = D \cup \bigcup_{v \in D} N_G(v)$ is the closed neighborhood of $D$. The **$C_k$-isolation number** $\iota(G, C_k)$ is the minimum cardinality of a $C_k$-isolating set of $G$.

Following the sharp size bounds $\iota(G, C_3) \le (m + 1)/5$ for $G \not\cong C_3$ (Borg, Fenech, and Kaemawichanurat, 2022) and $\iota(G, C_4) \le (m + 1)/6$ for $G \not\cong C_4$ (Wei, Zhang, and Zhao, 2023/2026), Wei, Zhang, and Zhao proposed:

> **Conjecture 1.5 (Wei–Zhang–Zhao).** If $G \not\cong C_k$ is a connected graph of size $m$, then

$$
\iota(G, C_k) \le \frac{m + 1}{k + 2}.
$$

## Summary of Results

Building on Liang and Wu's refutation for every $k \ge 9$, we construct four explicit counterexample families:

1. **Compact Subdivided-$K_4$ Counterexamples for Every $k \ge 9$ (Both Forms):** For any integers $a, b, c \ge 3$ with $a + b + c = k$, let $G(a, b, c)$ be the subdivision of $K_4$ in which opposite pairs of edges have path lengths $a, b, c$. Then $G(a, b, c)$ is connected, $G(a, b, c) \not\cong C_k$, has $n = 2k - 2$ vertices and $m = 2k$ edges, has girth $k$ iff $a + b \ge c$, $a + c \ge b$, $b + c \ge a$ (e.g., balanced splits), and satisfies

$$
\iota\bigl(G(a, b, c), C_k\bigr) = 2 > \frac{2k + 1}{k + 2} = \frac{m + 1}{k + 2}.
$$

2. **Unbounded Additive Violation for Every $k \ge 9$ (Both Forms):** Chaining $q \ge 1$ copies of $G(a, b, c)$ by $q - 1$ bridge paths of length $3$ preserves girth $k$ (since every cycle lies inside a single copy) and produces a connected graph $G_q(a, b, c) \not\cong C_k$ of size $m_q = (2k + 3)q - 3$ with $\iota(G_q(a, b, c), C_k) = 2q$ and additive excess

$$
\iota\bigl(G_q(a, b, c), C_k\bigr) - \frac{m_q + 1}{k + 2} = \frac{q + 2}{k + 2} \xrightarrow{q \to \infty} +\infty.
$$

3. **Unbounded Multiplicative Violation (Unrestricted Form, Girth $12 < k_t$):** On the $r \times r$ torus $T_r = C_r \square C_r$ with $r = 4t$ ($t \ge 1$), deleting *any* $t$ vertices leaves an untouched column $j^{\ast}$ and at least $t$ untouched consecutive row pairs, yielding an explicit simple **comb cycle** of exact length $c_t = 8t^2 + 2t$. Passing to the $3$-subdivision $H_t = (T_{4t})_3$ gives a connected graph $H_t \not\cong C_{k_t}$ with $m_t = 96t^2$ edges, girth $12$, and $k_t = 24t^2 + 6t$ such that

$$
\frac{m_t + 1}{k_t + 2} = \frac{96t^2 + 1}{24t^2 + 6t + 2} < 4 \qquad \text{while} \qquad \iota(H_t, C_{k_t}) \ge t + 1,
$$

so no constant multiple $C \cdot (m + 1)/(k + 2)$ can bound $\iota(G, C_k)$ in the unrestricted form:

$$
\frac{\iota(H_t, C_{k_t})}{(m_t + 1)/(k_t + 2)} > \frac{t + 1}{4} \xrightarrow{t \to \infty} +\infty.
$$

4. **Small $3$-Regular Counterexample (Unrestricted Form, Girth $6 < 11$):** The Generalized Petersen graph $GP(8, 2)$ ($n = 16$, $m = 24$) is connected and $3$-regular with $\iota(GP(8, 2), C_{11}) \ge 2 > 25/13 \approx 1.9231$.

## Artifacts

- [proof.md](proof.md) — Complete self-contained mathematical proof
- [CycleIsolationCounterexamples.lean](CycleIsolationCounterexamples.lean) — Pure Lean 4 core formalization (zero Mathlib, zero `sorry`, zero `native_decide`)
- [verify.py](verify.py) — Standalone Python 3.9+ stdlib-only verifier (for Theorems 2 and 4, tests single-vertex deletions and 25 randomly sampled deletion sets of size $t \le 4$)
- [audit.md](audit.md) — Statement fidelity, Lean 4 axiom audit, and artifact checklist
- [paper.tex](paper.tex) / [paper.pdf](paper.pdf) — Standalone LaTeX paper and compiled PDF
- [../../assets/cycle_isolation_counterexamples.svg](../../assets/cycle_isolation_counterexamples.svg) — Overview diagram
