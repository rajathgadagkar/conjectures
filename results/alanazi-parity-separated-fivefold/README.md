# Proof of Alanazi–Kalita–Mahanta–Saikia Conjecture 10.3 (Fivefold Parity-Separated Partition Inequality)

**Source Preprint:** Abdulaziz M. Alanazi, Gitartha Kalita, Pankaj Jyoti Mahanta, and Manjil P. Saikia, *Inequalities and Parity Biases involving Partitions with Parts Separated by Parity*, [`arXiv:2611.38934v1`](https://arxiv.org/abs/2611.38934) (November 28, 2026), Conjecture 10.3 (first part).

**Outcome:** **Proved unconditionally for all even $n = 2m \ge 2$** — elementary combinatorial proof via two explicit injections ($`\Psi_1 : Q_{od}^{eu,\mathrm{(A)}}(2m) \hookrightarrow P_2(m)`$ and a 3-copy injection $`\Gamma : \{0,1,2\} \times P_2(m) \hookrightarrow P(m-1)`$ for $m \ge 66$) plus exact DP for $1 \le m \le 65$.

**Author:** Rajath Gadagkar

---

<p align="center">
  <img src="../../assets/alanazi_parity_separated_fivefold.svg" alt="Four-Step Combinatorial Proof of Alanazi-Kalita-Mahanta-Saikia Conjecture 10.3" width="880" />
</p>

---

## Summary of the Proof

In **Convention (A)** (all parts $\ge 2$), $`q_{eu}^{od}(n)`$ counts partitions with unrestricted even parts below distinct odd parts (including pure-even partitions), while $`q_{od}^{eu}(n)`$ counts partitions with distinct odd parts ($\ge 3$) below unrestricted even parts (requiring at least one odd part).

1. **Reduction (Remark 10.4 / Theorem 1.7 of `arXiv:2611.38934v1`):** Pure-even partitions contribute $p(m)$ and the staircase transfer embeds $`Q_{od}^{eu,\mathrm{(A)}}(2m)`$ into the non-pure-even part of $`Q_{eu}^{od,\mathrm{(A)}}(2m)`$, giving $`q_{eu}^{od}(2m) \ge q_{od}^{eu}(2m) + p(m)`$. Thus it suffices to prove $`4\,q_{od}^{eu}(2m) < p(m)`$ for all $m \ge 1$.
2. **Injection $`\Psi_1 : Q_{od}^{eu,\mathrm{(A)}}(2m) \hookrightarrow P_2(m)`$ (all $m \ge 1$):** Maps every $(\mathbf{b}, \mathbf{a})$ pair into partitions of $m$ with all parts $\ge 2$ using pairwise disjoint multiplicity-of-2 intervals $`[r^2 - r, r^2 + r - 1]`$ for $r \ge 3$ and $`\{3, 4, 5\}`$ for $r = 2$, proving $`q_{od}^{eu}(2m) \le p_2(m)`$.
3. **Three-Copy Injection $`\Gamma : \{0, 1, 2\} \times P_2(m) \hookrightarrow P(m - 1)`$ (all $m \ge 66$):** Decomposes $P(m - 1)$ into $`A_0(m)`$ (receives Copy 0 via an explicit injection), $`A_1(m)`$ (bijects with Copy 1 minus $`(2^{m/2})`$), and $S(m)$ (receives Copy 2 via 11 main branches B1–B11 and 8 small families F1–F8, plus Copy 1's $`(2^{m/2})`$ at $k = 11$). The witness $`(m - 17, 2, 2, 1^{12}) \in S(m)`$ lies strictly outside $`\mathrm{im}(\Gamma)`$, giving $`3\,p_2(m) < p(m - 1)`$ and hence $`4\,p_2(m) < p(m)`$.
4. **Finite Range ($1 \le m \le 65$):** Settled by exact dynamic programming (and verified through $m = 200$).

---

## Files

- [`proof.md`](proof.md) — Complete human-readable combinatorial proof.
- [`audit.md`](audit.md) — Statement fidelity, Lean 4 axiom audit, and Python verification summary.
- [`AlanaziFivefoldBound.lean`](AlanaziFivefoldBound.lean) — Pure Lean 4 core formalization (zero Mathlib, zero `sorry`, zero `native_decide`).
- [`verify.py`](verify.py) — Standalone zero-dependency Python 3 verifier (checks Table 1, Remark 10.4, exhaustive invertibility of $`\Psi_1`$ for $m \le 24$ and $`\Gamma`$ for all $310{,}962$ partitions in $`P_2(66)`$, and exact DP for $1 \le m \le 200$).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf) — Self-contained LaTeX note and compiled PDF.

## Reproducing

```bash
python3 verify.py
lean AlanaziFivefoldBound.lean
```
