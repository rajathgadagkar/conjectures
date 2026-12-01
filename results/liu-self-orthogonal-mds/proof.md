# Proof: Refutation and Exact Threshold for Even-Characteristic $[q+2, 3]$ Self-Orthogonal MDS Codes

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Target Preprint:** Shu Liu, *On Self-orthogonal MDS Codes*, [arXiv:2611.30048v1](https://arxiv.org/abs/2611.30048) (November 23, 2026)  
**Target Statement:** Conjecture 1 — *For an even $q \ge 4$, there do not exist $q$-ary $[q + 2, 3]$ self-orthogonal MDS codes.*  
**Outcome:** **Refuted** (exact sharp threshold: **TRUE** for $q \in \{4, 8\}$, **FALSE** for $q = 16$ and for all $q = 2^m$ with odd $m \ge 5$).

---

## 1. Hyperoval Formulation

Let $q = 2^m \ge 4$. A $3 \times (q + 2)$ matrix $G \in \mathbb{F}_q^{3 \times (q + 2)}$ generates a $q$-ary $[q + 2, 3, q]$ MDS code if and only if its columns are nonzero scalar multiples $d_j \mathbf{p}_j$ ($d_j \in \mathbb{F}_q^*$) of the homogeneous coordinates of a **hyperoval** $\mathcal{O} = \{\mathbf{p}_0, \dots, \mathbf{p}_{q+1}\} \subset \operatorname{PG}(2, q)$ (no three points collinear).

Because row operations $G \mapsto A G$ ($A \in \operatorname{GL}(3, q)$) preserve both the code and Euclidean self-orthogonality $(A G)(A G)^T = A (G G^T) A^T = 0$, a hyperoval $\mathcal{O}$ supports a self-orthogonal MDS code if and only if there exist nonzero weights $w_j = d_j^2 \in \mathbb{F}_q^*$ (unique square root $d_j = w_j^{q/2}$ in characteristic $2$) satisfying

$$
\sum_{j=0}^{q+1} w_j \, \mathbf{p}_j \mathbf{p}_j^T = 0.
$$

---

## 2. Theorem 1 — Regular Hyperoval Obstruction (All Even $q \ge 4$, Settling $q \in \{4, 8\}$)

**Theorem 1.** *Over any field $F$ of characteristic $2$, no $[q+2, 3]$ Euclidean self-orthogonal MDS code can arise from a regular hyperoval (conic plus nucleus).*

*Proof.* After a $\operatorname{GL}(3, F)$ row operation, the columns have the form $d_0(1,0,0)^T$, $d_1(0,1,0)^T$, $d_2(0,0,1)^T$, and $d_t(t^2, t, 1)^T$ ($t \in \mathbb{F}_q^*$), with all $d_j \neq 0$. The $(2,2)$ and $(1,3)$ entries of $G G^T = 0$ give

$$
(G G^T)_{2,2} = d_1^2 + \sum_{t \in \mathbb{F}_q^*} d_t^2 t^2 = 0, \qquad (G G^T)_{1,3} = \sum_{t \in \mathbb{F}_q^*} d_t^2 t^2 = 0.
$$

Adding in characteristic $2$ yields $d_1^2 = 0 \implies d_1 = 0$, contradicting MDS. By Segre's theorem (every hyperoval in $\operatorname{PG}(2, 4)$ and $\operatorname{PG}(2, 8)$ is regular), Conjecture 1 holds for $q = 4$ and $q = 8$. $\square$

---

## 3. Theorem 2 — Minimal Counterexample at $q = 16$ (Lunelli–Sce Hyperoval)

Over $\mathbb{F}_{16} = \mathbb{F}_2[\alpha]/(\alpha^4 + \alpha + 1)$ (elements encoded as $c_0 + 2 c_1 + 4 c_2 + 8 c_3 \in \{0, \dots, 15\}$), the Subiaco representation of the Lunelli–Sce hyperoval ($d = \alpha$) with squared weights $w = [5, 11, 7, 15, 6, 6, 15, 9, 2, 10, 7, 1, 1, 2, 4, 4, 9, 10]$ produces the $3 \times 18$ generator matrix:
```text
Row 0: [3,  0, 0, 12, 10, 1,  2, 10,  3,  8, 15, 13, 15, 4,  3, 10,  5,  2]
Row 1: [0, 14, 0, 12, 14, 9,  5,  1, 13, 11,  5,  9, 10, 1, 11,  9,  8, 10]
Row 2: [0,  0, 6, 12,  7, 7, 12, 11,  5, 15,  6,  1,  1, 5,  2,  2, 11, 15]
```
Direct verification (certified in the Lean 4 kernel) confirms $G_{16} G_{16}^T = 0$ and $\det \neq 0$ on all $\binom{18}{3} = 816$ column triples, generating a $16$-ary $[18, 3, 16]$ self-orthogonal MDS code ($A_{16} = 2295, A_{17} = 0, A_{18} = 1800$).

---

## 4. Theorem 3 — Explicit Infinite Family for All Odd $m \ge 5$ ($q = 2^m$)

For every odd $m \ge 5$ ($q = 2^m \in \{32, 128, 512, \dots\}$), take the translation hyperoval $\{(1,0,0), (0,1,0), (0,0,1)\} \cup \{(t^4, t, 1) : t \in \mathbb{F}_q^*\}$ with squared weights $w_0 = w_1 = w_2 = 1$ and $w_t = 1 + t^{-8} + t^{-2}$ ($d_t = w_t^{q/2}$):
1. **Non-vanishing weights:** Set $u = t^{-2}$. Since $m$ is odd, $\operatorname{Tr}(1) = 1$, so $\operatorname{Tr}(w_t) = \operatorname{Tr}(1) + \operatorname{Tr}(u^4) + \operatorname{Tr}(u) = 1 + \operatorname{Tr}(u) + \operatorname{Tr}(u) = 1 \neq 0$, hence $w_t \neq 0$ for all $t \in \mathbb{F}_q^*$.
2. **MDS property:** Because $m$ is odd, $\mathbb{F}_4 \not\subseteq \mathbb{F}_{2^m}$, so $x^2 + xy + y^2 \neq 0$ for all $x, y \in \mathbb{F}_q^*$. Every curve triple has determinant $xy(x+y)(x^2+xy+y^2) \neq 0$ (where $x = t_1 + t_3$, $y = t_1 + t_2$).
3. **Self-orthogonality:** Let $S(r) = \sum_{t \in \mathbb{F}_q^*} t^r$. Since $q - 1 = 2^m - 1 \ge 31 > 8$, $S(0) = 1$ and $S(r) = 0$ for all $0 < |r| \le 8$. All six entries of $G G^T$ vanish identically: diagonal entries are $1 + 1 = 0$, and off-diagonal entries are sums of vanishing $S(r)$ terms. $\blacksquare$
