# Unconditional Proof of Sarmah–Kalita Conjecture 6.12 and Modulo 32 Periodicity

**Source Preprint:** Bipul Kumar Sarmah and Gitartha Kalita, *Higher 2-adic Congruences for the parity bias of missing integers in overpartitions*, [`arXiv:2612.14686v1`](https://arxiv.org/abs/2612.14686) (`[math.NT]`, December 2026) — **Conjecture 6.12** and **Question 1** (for $k = 3$).

**Author:** Rajath Gadagkar

**Outcome:** **Proved unconditionally** for every integer $n \ge 2$:
$$c(2^n) \equiv \begin{cases} 0 \pmod 4 & n \equiv 0 \pmod 4, \\ 1 \pmod 4 & n \equiv 1 \pmod 4, \\ 2 \pmod 4 & n \equiv 2 \pmod 4, \\ 1 \pmod 4 & n \equiv 3 \pmod 4, \end{cases} \qquad \text{and} \qquad \overline{\mathcal{M}}(2^{n+8}) \equiv \overline{\mathcal{M}}(2^n) \pmod{32}.$$

---

## Overview

For $c(N) := \sum_{k=1}^{\lfloor \sqrt{N-1} \rfloor} (-1)^k d(N - k^2)$, Sarmah and Kalita showed that resolving Conjecture 6.12 completes the modulo $32$ periodicity of the missing-integer overpartition parity bias $\overline{\mathcal{M}}(2^n)$ (Question 1 for $k = 3$), and verified the conjecture numerically up to $n \le 30$.

Splitting $c(2^n) = s_{\mathrm{even}}(n) - s_{\mathrm{odd}}(n)$, we prove two completely elementary results:

1. **Universal Exact Bijection for $S_{\mathrm{odd}}(M)$:** For **every** positive integer $M \ge 1$, an explicit piecewise bijection $\Phi : B_{>}(M) \xrightarrow{\sim} A(M) \sqcup B_{<}(M)$ (whose second branch is a self-inverse involution) yields the exact integer identity
   $$S_{\mathrm{odd}}(M) = \mathbf{1}_{M = s^2} \cdot s + |B_{\mathrm{eq}}(M)| + 2|B_{>}(M)|.$$
   For $M = 2^{n-2}$ ($n \ge 2$), this forces $S_{\mathrm{odd}}(2^{n-2})$ to be odd—and hence $s_{\mathrm{odd}}(n) \equiv 2 \pmod 4$ universally.
2. **Exact Recurrence for $s_{\mathrm{even}}(n) \pmod 4$:** Combining $d(4m) = d(m) + 2\,d(\mathrm{odd}(m))$ with two infinite-descent lemmas for $j^2 + y^2 = 2^m$ and $j^2 + 2y^2 = 2^m$ gives
   $$s_{\mathrm{even}}(n) \equiv s_{\mathrm{even}}(n-2) + s_{\mathrm{odd}}(n-2) + 2\,\mathbf{1}_{n \text{ odd}} \pmod 4 \qquad (n \ge 3),$$
   which closes Conjecture 6.12 by induction and yields $\overline{\mathcal{M}}(2^{n+8}) \equiv \overline{\mathcal{M}}(2^n) \pmod{32}$ for all $n \ge 2$.

<p align="center">
  <img src="../../assets/overpartition_missing_congruence.svg" alt="Bijective Proof of Sarmah-Kalita Conjecture 6.12 and Modulo 32 Periodicity" width="880" />
</p>

---

## Artifacts

| Artifact | Description |
| :--- | :--- |
| [`proof.md`](proof.md) | Complete human-readable mathematical proof |
| [`audit.md`](audit.md) | Statement fidelity, Lean 4 axiom audit, and Python verification report |
| [`OverpartitionMissingCongruence.lean`](OverpartitionMissingCongruence.lean) | Pure Lean 4 core formalization (`v4.36.0`, zero `sorry`, standard axioms only) |
| [`verify.py`](verify.py) | Standalone zero-dependency Python 3 verifier |
| [`paper.tex`](paper.tex) · [`paper.pdf`](paper.pdf) | Self-contained LaTeX manuscript and compiled PDF |

---

## Reproducing Locally

```bash
python3 verify.py
lean OverpartitionMissingCongruence.lean
```
