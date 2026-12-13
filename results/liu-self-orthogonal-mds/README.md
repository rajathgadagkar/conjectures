# Subiaco-Coordinate `[18, 3, 16]` Self-Orthogonal MDS Code on the Lunelli–Sce Hyperoval & Lean 4 Verification

**Author:** Rajath Gadagkar  
**Target Paper:** Shu Liu, *On Self-orthogonal MDS Codes*, [arXiv:2611.30048v1](https://arxiv.org/abs/2611.30048) (Nov 23, 2026); settled in W. Huang & S. Liu ([arXiv:2611.30048v2–v3](https://arxiv.org/abs/2611.30048)) and V. Genkin ([arXiv:2611.38114v1](https://arxiv.org/abs/2611.38114), Nov 27, 2026).  
**Contribution:** Explicit Subiaco-coordinate ($d = \alpha$) generator matrix $G_{16}$ and squared weight vector on the Lunelli–Sce hyperoval over $\mathbb{F}_{16}$ with a full Lean 4 kernel check, plus the regular-hyperoval obstruction and the $i = 2, c = 1$ specialization of Genkin's Theorem 1.2 for odd $m \ge 5$.

![Exact threshold dichotomy for even-characteristic [q+2, 3] self-orthogonal MDS codes](../../assets/self_orthogonal_mds.svg)

---

## Summary of Results

In [arXiv:2611.30048v1](https://arxiv.org/abs/2611.30048), Liu initially conjectured that no even-characteristic $[q + 2, 3]$ Euclidean self-orthogonal MDS code exists for $q \ge 4$. Huang and Liu (`arXiv:2611.30048v2–v3`) proved existence iff $q \ge 16$ and excluded all regular hyperovals; independently, V. Genkin (`arXiv:2611.38114v1`) gave explicit codes for $q = 16$ (Lunelli–Sce) and $q = 64$ (Proposition 4.1) and for all $m \ge 5$ except $m = 6$, including even $m \ge 8$ (Theorem 1.2). This folder provides a Subiaco-coordinate ($d = \alpha$) generator matrix $G_{16}$ over $\mathbb{F}_{16}$ with a full Lean 4 kernel check, together with the regular-hyperoval obstruction and the $i = 2, c = 1$ specialization of Genkin's Theorem 1.2:

| Field $q = 2^m$ | Hyperoval Geometry in $\operatorname{PG}(2, q)$ | `[q+2, 3]` Self-Orthogonal MDS Code? | Mechanism |
| :--- | :--- | :--- | :--- |
| $q = 4, 8$ | **Regular only** (Segre 1957) | **NO** (Conjecture 1 holds) | $(G G^T)_{2,2} + (G G^T)_{1,3} = d_1^2 = 0$ |
| **$q = 16$** | **Lunelli–Sce** (first irregular hyperoval) | **YES — `[18, 3, 16]`** (exact threshold) | Explicit $3 \times 18$ matrix $G_{16}$ over $\mathbb{F}_{16}$ |
| **$q = 2^m$, odd $m \ge 5$** | **Translation** $(t^4, t, 1)$ | **YES — `[q+2, 3, q]`** (infinite family) | Closed-form weights $w_t = 1 + t^{-8} + t^{-2}$ |

---

## Proof Overview

### 1. Theorem 1 — Regular Hyperoval Obstruction (All Even $q \ge 4$, hence $q \in \{4, 8\}$)
Any $3 \times (q + 2)$ generator matrix $G$ of a $[q + 2, 3]$ MDS code has columns scaling a hyperoval $\mathcal{O} \subset \operatorname{PG}(2, q)$. Left multiplication by $A \in \operatorname{GL}(3, q)$ preserves both the code and Euclidean self-orthogonality $(AG)(AG)^T = A(G G^T)A^T = 0$. If $\mathcal{O}$ is a **regular hyperoval** (conic + nucleus), we may put the columns in standard form

$$
d_0(1,0,0)^T,\quad d_1(0,1,0)^T,\quad d_2(0,0,1)^T,\quad d_t(t^2, t, 1)^T \quad (t \in \mathbb{F}_q^*),
$$

with all $d_j \in \mathbb{F}_q^*$. Then:

$$
(G G^T)_{2,2} = d_1^2 + \sum_{t \in \mathbb{F}_q^*} d_t^2 t^2 = 0, \qquad (G G^T)_{1,3} = \sum_{t \in \mathbb{F}_q^*} d_t^2 t^2 = 0.
$$

Adding the two equations in characteristic $2$ forces $d_1^2 = 0 \implies d_1 = 0$, contradicting MDS. Because every hyperoval in $\operatorname{PG}(2, 4)$ and $\operatorname{PG}(2, 8)$ is regular, Conjecture 1 holds for $q = 4$ and $q = 8$.

### 2. Theorem 2 — Minimal Counterexample at $q = 16$ (Lunelli–Sce Hyperoval)
Working over $\mathbb{F}_{16} = \mathbb{F}_2[\alpha]/(\alpha^4 + \alpha + 1)$ (elements encoded as $c_0 + 2c_1 + 4c_2 + 8c_3 \in \{0, \dots, 15\}$), the $3 \times 18$ generator matrix
```text
Row 0: [3,  0, 0, 12, 10, 1,  2, 10,  3,  8, 15, 13, 15, 4,  3, 10,  5,  2]
Row 1: [0, 14, 0, 12, 14, 9,  5,  1, 13, 11,  5,  9, 10, 1, 11,  9,  8, 10]
Row 2: [0,  0, 6, 12,  7, 7, 12, 11,  5, 15,  6,  1,  1, 5,  2,  2, 11, 15]
```
satisfies $G_{16} G_{16}^T = 0$ and has all $\binom{18}{3} = 816$ $3 \times 3$ minors strictly nonzero (exact weight distribution over all $4095$ nonzero codewords: $A_{16} = 2295$, $A_{17} = 0$, $A_{18} = 1800$).

### 3. Theorem 3 — Explicit Infinite Family for All Odd $m \ge 5$ ($q = 2^m$)
For every odd $m \ge 5$ ($q \in \{32, 128, 512, 2048, \dots\}$), take the translation hyperoval

$$
\mathcal{O} = \{(1,0,0), (0,1,0), (0,0,1)\} \cup \{(t^4, t, 1) : t \in \mathbb{F}_q^*\}
$$

with closed-form squared column weights $w_0 = w_1 = w_2 = 1$ and $w_t = 1 + t^{-8} + t^{-2}$ ($d_t = w_t^{q/2}$):
- **Non-vanishing weights:** Setting $u = t^{-2}$, $\operatorname{Tr}(1 + u^4 + u) = \operatorname{Tr}(1) + \operatorname{Tr}(u) + \operatorname{Tr}(u) = m \bmod 2 = 1 \neq 0$, so $w_t \neq 0$ for all $t \in \mathbb{F}_q^*$.
- **MDS property:** Because $2 \nmid m$, $\mathbb{F}_4 \not\subseteq \mathbb{F}_{2^m}$, so $x^2 + xy + y^2 \neq 0$ for all $x, y \in \mathbb{F}_q^*$ and every curve triple has determinant $xy(x+y)(x^2+xy+y^2) \neq 0$.
- **Self-orthogonality:** Since $q - 1 = 2^m - 1 \ge 31 > 8$, the power sum $S(r) = \sum_{t \in \mathbb{F}_q^*} t^r$ satisfies $S(0) = 1$ and $S(r) = 0$ for all $0 < |r| \le 8$, making all six entries of $G G^T$ vanish identically.

---

## Verification

| File | Description | Verification Command |
| :--- | :--- | :--- |
| `SelfOrthogonalMDS.lean` | Pure Lean 4 core formalization of Theorems 1, 2, and 3 (zero Mathlib, zero `sorry`, zero `native_decide`) | `lean results/liu-self-orthogonal-mds/SelfOrthogonalMDS.lean` |
| `verify.py` | Zero-dependency Python 3.9+ verifier (regular obstruction, full 4095-codeword check for `GF(16)`, infinite family for $q = 32, 128, 512$) | `python3 results/liu-self-orthogonal-mds/verify.py` |
| `paper.tex` | Self-contained LaTeX manuscript | `pdflatex results/liu-self-orthogonal-mds/paper.tex` |
