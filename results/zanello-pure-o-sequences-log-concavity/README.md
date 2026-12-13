# Result #14 — Log-Concavity Failure for Pure $O$-Sequences in Every Codimension $r \ge 3$

**Author:** Rajath Gadagkar  
**Source Paper:** Fabrizio Zanello, *Log-concavity of level Hilbert functions and pure $O$-sequences*, [arXiv:2210.09447v2](https://arxiv.org/abs/2210.09447) (`math.AC`, *J. Commut. Algebra* 16 (2024), no. 2, 245–256) — **Question 9(2)** and **Question 9(3)**.

![Log-Concavity of Pure O-Sequences Phase Diagram and Constructions](../../assets/pure_o_sequences_log_concavity.svg)

## Summary of Results

Zanello (2022/2024) showed that Stanley's pure $O$-sequences are always log-concave for $t = 1$ (and for $r \le 2$), proved log-concavity failure only for $(r, t) = (3, 4)$ and $r \ge 4$ with $2 \le t \le r + 1$, and asked in **Question 9(2)–(3)** whether log-concavity fails for every $r \ge 3$ and all large enough $t$, what the threshold $t_0(r)$ is, and whether any gaps occur.

1. **Question 9(2) — Proved Affirmatively & Question 9(3) — Resolved Completely for All $r \ge 4$ ($t_0(r) = 2$, Zero Gaps):**  
   For every $r \ge 4$ and every $t = d + 2 \ge 2$, setting $K = d + r + 10$ and $e = 3K$, the $t$ monomials $F = x_1^K x_2^K x_3^{e - 2K}$ and $G_j = x_1^{e - d - r - 8} x_2^{4+j} x_3^{4+d-j} x_4^4 x_5 \cdots x_r$ ($0 \le j \le d$) generate a pure $O$-sequence of codimension $r$ and type $t$ whose consecutive entries at degrees $e - K, e - K + 1, e - K + 2$ add the exact constant plateau

$$
a_4(r, d) = 5 \cdot 2^{r - 4} \left(\binom{d + 10}{2} - 20\right) > \binom{K + 1}{2}
$$

   to the maximal codimension-3 triangular entries, violating log-concavity by Zanello's Lemma 3 for **every $r \ge 4$ and every $t \ge 2$**.

2. **Codimension $r = 3$ — Zero Gaps for Every $t \ge 4$:**  
   Pairing $F = x^{d+2} y^{d+2} z^{e - 2d - 4}$ with three balanced corner simplex families $\mathcal{G}_1, \mathcal{G}_2, \mathcal{G}_3$ ($d_1 + d_2 + d_3 = t - 4$, $d = d_3$) produces pairwise disjoint divisor sets adding constant plateau

$$
a_3(t) = \binom{d_1 + 2}{2} + \binom{d_2 + 2}{2} + \binom{d_3 + 2}{2} > \binom{d_3 + 3}{2}
$$

   for all $t \ge 6$ (with explicit witnesses at $t = 4$ and $t = 5$), giving an alternative proof of log-concavity failure for **every $t \ge 4$** in codimension $3$ (complementing Zanello for $t = 4$ and AlphaProof Nexus `hilbert_functions_7.lean` for $t \ge 5$). Combined with Tsoukalas et al. (`arXiv:2605.22763`, proving log-concavity for $(3, 2)$) and `estirner` (December 2026, giving a $(3, 3)$ non-log-concave family as well as an independent $r \ge 3$ construction), the complete classification across $\mathbb{N}^2$ is $t_0(3) = 3$ and $t_0(r) = 2$ for all $r \ge 4$, with no gaps.

## Files

- [`proof.md`](proof.md) — Complete self-contained mathematical proof
- [`audit.md`](audit.md) — Statement fidelity audit, Lean 4 axiom report, and Python check log
- [`PureOSequenceLogConcavity.lean`](PureOSequenceLogConcavity.lean) — Pure Lean 4 core formalization (zero Mathlib, zero `sorry`, zero `native_decide`)
- [`verify.py`](verify.py) — Standalone Python 3.9+ stdlib-only verifier
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf) — Typeset LaTeX note and compiled PDF

## Verification

```bash
python3 results/zanello-pure-o-sequences-log-concavity/verify.py
lean results/zanello-pure-o-sequences-log-concavity/PureOSequenceLogConcavity.lean
```
