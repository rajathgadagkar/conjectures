# Unconditional Proof of Alghafri–Dossou-Olory Conjecture 51

**Source Preprint:** Ahmed Alghafri and Audace A. V. Dossou-Olory, *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*, [`arXiv:2612.00029v1`](https://arxiv.org/abs/2612.00029) (`[math.CO]`, November 2026) — **Conjecture 51** (Open Problem (3), Section 8.4).

**Author:** Rajath Gadagkar

**Outcome:** **Proved unconditionally** for all $2$-connected graphs $B$ of order $k \ge 3$ and all nonempty $S \subseteq V(B)$, via the strictly stronger **Pair-Hitting Generalization (Theorem 51+)**:
$$N(B)_{S;\mathcal{P}} \ge 1 + \mu_{\ell + q}(k - \ell).$$

---

## Overview

For a $2$-connected graph $B$ of order $k \ge 3$ and a nonempty vertex subset $S \subseteq V(B)$ of size $\ell$, Alghafri and Dossou-Olory conjectured that the number $N(B)_S$ of connected induced subgraphs containing $S$ satisfies $N(B)_S \ge 1 + \mu_\ell(k - \ell)$, where $\mu_\ell(m) = \min\{\sum_{i=1}^\ell \binom{g_i+1}{2} : \sum g_i = m\}$ is the balanced cycle count. They established the bound when $\ell \ge k/2$, when $S$ lies on a common cycle, or when $k \le 9$.

Direct ear-decomposition induction fails because the whole-ear contribution counts connected sets in $B'$ hitting the ear-endpoint pair $\{x, y\}$. Strengthening the induction hypothesis to arbitrary finite multisets $\mathcal{P}$ of $2$-element **pair-hitting constraints** ($X \cap P_i \ne \emptyset$ for all $P_i \in \mathcal{P}$) makes the induction on cyclomatic number $\beta(B) = |E(B)| - |V(B)| + 1$ completely self-closing across five explicit ear-step subcases.

<p align="center">
  <img src="../../assets/connected_sets_block_bound.svg" alt="Pair-Hitting Generalization and Ear-Decomposition Closure for Conjecture 51" width="880" />
</p>

---

## Artifacts

| Artifact | Description |
| :--- | :--- |
| [`proof.md`](proof.md) | Complete human-readable mathematical proof (Theorem 51+ and all 5 subcases) |
| [`audit.md`](audit.md) | Statement fidelity, Lean 4 axiom audit, and Python verification report |
| [`ConnectedSetsBlockBound.lean`](ConnectedSetsBlockBound.lean) | Pure Lean 4 core formalization (`v4.36.0`, zero `sorry`, standard axioms only) |
| [`verify.py`](verify.py) | Standalone zero-dependency Python 3 verifier |
| [`paper.tex`](paper.tex) · [`paper.pdf`](paper.pdf) | Self-contained LaTeX manuscript and compiled PDF |

---

## Reproducing Locally

```bash
python3 verify.py
lean ConnectedSetsBlockBound.lean
```
