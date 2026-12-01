# Distance Eigenvalues of Connected Cographs: Left Accumulation at $-2$ and Sharp Dilworth-Number Multiplicity

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Target Problem:** Open Problem 14.2 (and Section 6) of Pallabi Manna, Santanu Mandal, and Fernando C. Tura, *The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*, [arXiv:2611.06981v1](https://arxiv.org/abs/2611.06981) (`math.HO`, November 4, 2026).

---

## 1. Problem Statement

A graph $G$ is a **cograph** if it contains no induced path $P_4$ on four vertices; equivalently, $G$ is built from $K_1$ by disjoint union $\cup$ and join $\vee$. Every connected cograph $G$ on $n$ vertices has diameter at most $2$, so its distance matrix $D(G)$ satisfies

$$
D(G) = 2(J - I) - A(G),
$$

where $A(G)$ is the adjacency matrix and $J$ is the all-ones matrix. The **vicinal preorder** on $V(G)$ is defined by $u \preceq v \iff N(u) \subseteq N[v]$, and the **Dilworth number** $\nabla(G)$ is the width of this preorder (the minimum number of chains covering $V(G)$, equivalently the maximum size of an antichain).

By Theorems 6.4 and 6.5 (Lou–Lin) in Manna–Mandal–Tura (2026), every distance eigenvalue of a connected cograph lies outside $(-2, -1)$, and every distance eigenvalue $\lambda \notin \{-1, -2\}$ satisfies $m_G(\lambda) \le \nabla(G)$. In Section 6, the authors observe that Lou–Lin's claimed sharpness family $K_1 \vee (K_{s,\dots,s} \cup E_{s^2 - s})$ fails to attain $m_G(s - 2) = \nabla(G) = k$ for $(k, s) \in \{(2,3), (3,3), (2,4)\}$, achieving multiplicity only $k - 1$. They pose:

> **Open Problem 14.2.** *(i) Is there $\varepsilon > 0$ such that $(-2 - \varepsilon, -2)$ contains no distance eigenvalue of any connected cograph? (ii) Characterize the connected cographs for which $m_G(\lambda) = \nabla(G)$ for some $\lambda \neq -1, -2$, and give an explicit infinite family attaining the bound of Theorem 6.4.*

We **refute Part (i)** completely and **resolve the sharpness / infinite-family problem in Part (ii)** for every Dilworth number $k \ge 1$ and every non-negative integer eigenvalue $\lambda = s - 2 \ge 0$, while also proving for all $k \ge 2, s \ge 2$ why Lou–Lin's $r = 1$ family falls short by $1$.

---

## 2. Refutation of Open Problem 14.2(i): Left Accumulation at $-2$

### Theorem 1 (No Spectral Gap Below $-2$)
For every integer $m \ge 1$, let

$$
H_m = K_1 \vee (m K_2 \cup K_1), \qquad G_m = K_1 \vee (H_m \cup H_m).
$$

Then $G_m$ is a connected cograph on $4m + 5$ vertices, and $D(G_m)$ has an exact real eigenvalue $\lambda_m = -2 - \mu_m$, where $\mu_m$ is the unique root of the cubic

$$
p_m(\mu) = \mu^3 - \mu^2 - (2m + 1)\mu + 1
$$

in the open interval $\left(\frac{1}{2m+2},\, \frac{1}{2m+1}\right)$. Consequently,

$$
-2 - \frac{1}{2m+1} < \lambda_m < -2 - \frac{1}{2m+2} < -2 \qquad \text{for every } m \ge 1.
$$

In particular, $-2$ is a left accumulation point of distance eigenvalues of connected cographs, so no $\varepsilon > 0$ makes $(-2 - \varepsilon, -2)$ eigenvalue-free.

### Proof

**Step 1 (Cograph and diameter).** Since $K_2 = K_1 \vee K_1$, $mK_2 \cup K_1$ is a disjoint union of cographs, $H_m$ is a join of cographs, and $G_m = K_1 \vee (H_m \cup H_m)$ is a join of $K_1$ with a cograph. Hence $G_m$ is a connected cograph with a universal top apex $z$, so $\operatorname{diam}(G_m) = 2$ and $D(G_m) = 2(J - I) - A(G_m)$.

**Step 2 (Exact root bracket).** Homogenizing $b^3 p_m(a/b) = a^3 - a^2 b - (2m + 1) a b^2 + b^3$, direct algebraic evaluation gives

$$
(2m + 2)^3 p_m\!\left(\frac{1}{2m+2}\right) = 1 - (2m + 2) + (2m + 2)^2 = 4m^2 + 6m + 3 > 0,
$$

$$
(2m + 1)^3 p_m\!\left(\frac{1}{2m+1}\right) = 1 - (2m + 1) = -2m < 0
$$

for every $m \ge 1$. By the Intermediate Value Theorem, $p_m$ has a real root $\mu_m \in \left(\frac{1}{2m+2}, \frac{1}{2m+1}\right)$. (Moreover $p_m'(\mu) = 3\mu^2 - 2\mu - (2m+1) < 0$ on $[0, 1]$, so $\mu_m$ is unique in $(0, 1)$.)

**Step 3 (Zero-sum polynomial eigenvector).** Label the vertices of $H_m$ by its inner apex $a$, its $2m$ edge vertices (from $mK_2$), and its pendant vertex $b$. For any root $\mu$ of $p_m(\mu) = 0$, define $u \in \mathbb{R}^{V(H_m)}$ by

$$
u(a) = \mu^2 - \mu, \qquad u(v) = \mu \;\; (v \in mK_2), \qquad u(b) = \mu - 1.
$$

Since $0 < \mu_m < 1$, every entry of $u$ is nonzero. Direct evaluation of $A(H_m) u$ yields:

- $(A(H_m) u)(b) = u(a) = \mu(\mu - 1) = \mu u(b)$,
- $(A(H_m) u)(v) = u(a) + u(v') = (\mu^2 - \mu) + \mu = \mu^2 = \mu u(v)$ for each $v \in mK_2$ with partner $v'$,
- $(A(H_m) u)(a) = 2m\mu + (\mu - 1) = (2m + 1)\mu - 1 = \mu^3 - \mu^2 - p_m(\mu) = \mu u(a)$.

Now lift $u$ antisymmetrically to $w \in \mathbb{R}^{V(G_m)}$ by setting $w(z) = 0$ on the top apex $z$, $w = +u$ on the first copy $H_m^{(1)}$, and $w = -u$ on the second copy $H_m^{(2)}$. Then $w \neq 0$ and

$$
\sum_{x \in V(G_m)} w(x) = 0 + \sum u - \sum u = 0 \implies J w = 0.
$$

At the top apex, $(A(G_m) w)(z) = \sum u - \sum u = 0 = \mu w(z)$. On $H_m^{(1)}$ and $H_m^{(2)}$, the top apex contributes $w(z) = 0$, so $A(G_m) w = \mu w$. Therefore

$$
D(G_m) w = (2J - 2I - A(G_m)) w = (-2 - \mu_m) w.
$$

For any $\varepsilon > 0$, choosing any positive integer $m > \frac{1}{2\varepsilon}$ (e.g., $m = q$ for $\varepsilon = p/q > 0$) gives $\frac{1}{2m+1} < \varepsilon$, hence $\lambda_m = -2 - \mu_m \in (-2 - \varepsilon, -2)$. $\blacksquare$

---

## 3. Sharpness Resolution for Open Problem 14.2(ii)

### Theorem 2 (Divisor-Parameterized Sharp Infinite Family & Lou–Lin Diagnosis)
For every $k \ge 1$, $s \ge 2$, and every pair of positive integers $(r, t)$ satisfying the exact Diophantine equation

$$
t(r - 2s + 2) = s(s - 1),
$$

define the graph

$$
G_{k,s,r,t} = K_r \vee \big(K_{\underbrace{s,\dots,s}_{k}} \cup E_t\big)
$$

on $n = r + ks + t$ vertices, where $K_{s,\dots,s}$ is the complete $k$-partite graph with $k$ parts $P_1, \dots, P_k$ of size $s$ and $E_t = \overline{K_t}$. Then:

1. $G_{k,s,r,t}$ is a connected cograph ($P_4$-free, diameter $2$).
2. Its exact Dilworth number is $\nabla(G_{k,s,r,t}) = k$.
3. Its distance matrix $D(G_{k,s,r,t})$ has eigenvalue $\lambda = s - 2 \ge 0$ (hence $\lambda \notin \{-1, -2\}$) with **exact multiplicity**

$$
m_{G_{k,s,r,t}}(s - 2) = k = \nabla(G_{k,s,r,t}).
$$

4. Conversely, for Lou–Lin's claimed family ($r = 1, t = s(s - 1)$), the $3 \times 3$ quotient matrix satisfies

$$
\det\big(Q_D - (s - 2)I\big) = 2 k s^2 (s - 1)^2 > 0
$$

for all $k \ge 2, s \ge 2$, proving $m_G(s - 2) = k - 1 < k = \nabla(G)$.

### Proof

**Step 1 ($P_4$-freeness).** $K_r$, $E_s$, $E_t$ are cographs, $K_{s,\dots,s} = E_s \vee \dots \vee E_s$ is a join of cographs, and $G_{k,s,r,t} = K_r \vee (K_{s,\dots,s} \cup E_t)$ is a join of cographs (also verified directly by vertex case analysis in Lean 4). Since $r \ge 1$, every vertex outside $K_r$ is adjacent to $K_r$, so $\operatorname{diam}(G_{k,s,r,t}) = 2$.

**Step 2 (Exact Dilworth number $\nabla = k$).**
- *Lower bound ($\nabla \ge k$):* Choose one vertex $u_p \in P_p$ from each part ($p = 1, \dots, k$). For $p \neq q$, since $s \ge 2$, there is a second vertex $u_q' \in P_q \setminus \{u_q\}$. Then $u_q'$ is adjacent to $u_p$ (different parts) but neither equal nor adjacent to $u_q$ (same independent part $P_q$), so $N(u_p) \not\subseteq N[u_q]$. Hence $\{u_1, \dots, u_k\}$ is a size-$k$ antichain in the vicinal preorder.
- *Upper bound ($\nabla \le k$):* Partition $V(G)$ into $k$ chains: Chain $1$ is $E_t \preceq P_1 \preceq K_r$, and Chains $2, \dots, k$ are $P_2, \dots, P_k$. Every $x \in E_t$ has $N(x) = K_r \subseteq N[u]$ for every $u \in P_1$; every $u \in P_1$ has $N(u) \subseteq V(G) = N[w]$ for every $w \in K_r$; and vertices within each of $E_t$, $P_p$, and $K_r$ are twins, hence mutually comparable.

Thus $\nabla(G_{k,s,r,t}) = k$.

**Step 3 (Spectral decomposition and exact quotient determinant).** The equitable partition $(K_r,\, K_{s,\dots,s},\, E_t)$ decomposes $\mathbb{R}^{r + ks + t}$ orthogonally into:

- vectors supported on $K_r$ summing to $0$: dimension $r - 1$, eigenvalue $-1 \neq s - 2$;
- vectors supported on a single part $P_p$ summing to $0$: dimension $k(s - 1)$, eigenvalue $-2 \neq s - 2$;
- vectors supported on $E_t$ summing to $0$: dimension $t - 1$, eigenvalue $-2 \neq s - 2$;
- the $(k - 1)$-dimensional **part-difference subspace** spanned by $v^{(j)} = \mathbf{1}_{P_1} - \mathbf{1}_{P_{j+1}}$ ($j = 1, \dots, k - 1$): on $K_r$, $E_t$, and any $P_p$ ($p \neq 1, j + 1$), the row sums cancel to $0$; on $P_1$, $(D v^{(j)})_u = 2(s - 1) - s = s - 2$; on $P_{j+1}$, $(D v^{(j)})_u = s - 2(s - 1) = -(s - 2)$. Thus $D v^{(j)} = (s - 2) v^{(j)}$;
- the $3$-dimensional **quotient subspace** (constant on $K_r$, $K_{s,\dots,s}$, $E_t$), where $D$ acts via the $3 \times 3$ quotient matrix

$$
Q_D = \begin{pmatrix} r - 1 & ks & t \\ r & (k + 1)s - 2 & 2t \\ r & 2ks & 2t - 2 \end{pmatrix}, \qquad Q_D - (s - 2)I = \begin{pmatrix} r + 1 - s & ks & t \\ r & ks & 2t \\ r & 2ks & 2t - s \end{pmatrix}.
$$

Direct expansion of the $3 \times 3$ determinant gives

$$
\det\big(Q_D - (s - 2)I\big) = ks\big(s(s - 1) - t(r - 2s + 2)\big).
$$

Therefore $\lambda = s - 2$ is an eigenvalue of $Q_D$ if and only if $t(r - 2s + 2) = s(s - 1)$. Moreover, the top-right $2 \times 2$ minor of $Q_D - (s - 2)I$ is

$$
\det \begin{pmatrix} ks & t \\ ks & 2t \end{pmatrix} = kst > 0,
$$

so $\operatorname{rank}(Q_D - (s - 2)I) = 2$ and $\dim \ker(Q_D - (s - 2)I) = 1$ whenever $t(r - 2s + 2) = s(s - 1)$. Explicitly, the integer vector $v^{(0)}$ taking $-kt$ on $K_r$, $s - 1$ on $K_{s,\dots,s}$, and $k(s - 1)$ on $E_t$ satisfies $(Q_D - (s - 2)I) v^{(0)} = 0$ on all three rows. Since $v^{(0)}, v^{(1)}, \dots, v^{(k-1)}$ are linearly independent (evaluating $\sum_{j=0}^{k-1} c_j v^{(j)} = 0$ at $K_r$ yields $-kt c_0 = 0 \implies c_0 = 0$, and then at $P_{j+1}$ yields $-c_j = 0$), we conclude

$$
m_{G_{k,s,r,t}}(s - 2) = (k - 1) + 1 = k = \nabla(G_{k,s,r,t}).
$$

Finally, substituting Lou–Lin's parameters $r = 1, t = s(s - 1)$ into the determinant formula gives

$$
\det\big(Q_D - (s - 2)I\big) = ks\big(s(s - 1) - s(s - 1)(3 - 2s)\big) = 2ks^2(s - 1)^2 > 0,
$$

confirming $m_G(s - 2) = k - 1 < k$ for all $k \ge 2, s \ge 2$. $\blacksquare$

### Explicit Infinite Subfamilies
- **Minimal-apex repair of Lou–Lin ($r = 2s - 1,\, t = s(s - 1)$):** $K_{2s - 1} \vee (K_{s,\dots,s} \cup E_{s^2 - s})$ attains $m_G(s - 2) = \nabla(G) = k$ for every $k \ge 1$ and every $s \ge 2$.
- **Minimal-order family ($\lambda = 0$, $s = 2$):** $K_4 \vee (K_{2,\dots,2} \cup K_1)$ and $K_3 \vee (K_{2,\dots,2} \cup E_2)$, both on $2k + 5$ vertices, attain $m_G(0) = \nabla(G) = k$ for every $k \ge 1$.
- **Minimal-pendant family ($t = 1,\, r = s^2 + s - 2$):** $K_{s^2 + s - 2} \vee (K_{s,\dots,s} \cup K_1)$ attains $m_G(s - 2) = \nabla(G) = k$ for every $k \ge 1$ and $s \ge 2$.

*Note on scope:* While Theorem 2 resolves the sharpness and infinite-family question of Open Problem 14.2(ii) for every $k \ge 1$ and every $\lambda \in \mathbb{Z}_{\ge 0}$, a complete structural classification of all connected cographs attaining $m_G(\lambda) = \nabla(G)$ remains open.
