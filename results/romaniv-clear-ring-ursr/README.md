# Refutation of Question 2.4 of Romaniv (`arXiv:2612.09557v1`)

**Problem:** In *Clear Rings, Unit-Regular Stable Range One, and Peirce--Schur Decompositions* (`arXiv:2612.09557v1`, December 6, 2026, Section 2, Question 2.4), Oleh Romaniv asks:

> *Does every commutative clear ring $R$ of stable range one satisfy $\mathrm{ursr}(R) = 1$?*

**Outcome:** **Refuted (Negative Answer).** We construct a countable commutative integral domain $R$ (a $\mathbb{Q}$-algebra obtained as an ascending union of countable UFDs starting from $R_0 = \mathbb{Q}[p, q]$) which is **$2$-good** (every element is a sum of two units, hence **clear**), satisfies **stable range one** ($\mathrm{sr}(R) = 1$), and **fails unit-regular stable range one** ($\mathrm{ursr}(R) \neq 1$) at the unimodular pair $(a_0, b_0) = (1 + pq, -p)$.

<p align="center">
  <img src="../../assets/romaniv_clear_ring_ursr.svg" alt="Ascending UFD Construction Refuting Romaniv Question 2.4" width="880" />
</p>

## Proof Overview

1. **Domain Reduction:** In any integral domain $R$, $U_{\mathrm{reg}}(R) = \{0\} \cup U(R)$. Hence the unimodular pair $(a_0, b_0) = (1 + pq, -p)$ (satisfying $1 \cdot a_0 + q \cdot b_0 = 1$) witnesses $\mathrm{ursr}(R) \neq 1$ whenever $1 + pq \notin U(R)$ and $1 + p(q - u) \notin U(R)$ for all $u \in U(R)$.
2. **Step A ($2$-Good Extension):** Given $x \in R_n \setminus \{0\}$, $R_{n+1} = R_n[t, t^{-1}, (x - t)^{-1}]$ represents $x = t + (x - t)$ as a sum of two units. Over characteristic $0$, the Laurent equation $(1 + pq) - p u t^k (x - t)^m = v t^a (x - t)^b$ with $(k, m) \neq (0, 0)$ admits exactly six $S_3$-solutions via the polynomial trinomial lemma $c_1 + c_2 s^d = c_3(1 - s)^e \implies d = e \in \{0, 1\}$, and every one of the six forces $p \in U(R_n)$ or $1 + pq \in U(R_n)$.
3. **Step B ($\mathrm{sr} = 1$ Extension):** Given a unimodular pair $(a, b)$ in $R_n$ with $b \neq 0$, $a + bz$ is irreducible in $R_n[z]$ and $R_{n+1} = R_n[z, (a + bz)^{-1}]$ unitizes $a + bz$. The equation $(1 + pq) - p u (a + bz)^k = v (a + bz)^m$ ($k \neq 0$) is impossible in $\mathrm{Frac}(R_n)[T, T^{-1}]$ ($T = a + bz$).
4. **Direct Limit:** Dovetailing Steps A and B over all nonzero elements and unimodular pairs yields $R = \bigcup_{n=0}^{\infty} R_n$ with $2$-goodness (hence clearness), $\mathrm{sr}(R) = 1$, and $\mathrm{ursr}(R) \neq 1$.

## Artifacts

- [`proof.md`](proof.md) — Complete human-readable mathematical proof.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf) — Self-contained LaTeX manuscript.
- [`ClearRingURSR.lean`](ClearRingURSR.lean) — Pure Lean 4.36.0 core formalization (zero Mathlib, zero `sorry`, standard axioms only).
- [`verify.py`](verify.py) — Standalone zero-dependency Python 3 verifier.
- [`audit.md`](audit.md) — Statement fidelity, Lean axiom, Python, and bibliographic audit.
