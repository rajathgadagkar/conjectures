# Proof: Accumulation Points and Infinite Cantor–Bendixson Rank of the Group-Theoretical Gauss Function

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Target Problem:** Open problem in Remark 3.4 of M. Tărnăuceanu, *On some problems regarding a group-theoretical generalization of the Gauss formula*, [`arXiv:2611.34371v1`](https://arxiv.org/abs/2611.34371) (November 25, 2026).

---

## 1. Problem Statement

For a finite group $G$, define

$$
S(G) = \sum_{H \le G} |\operatorname{Aut}(H)| \qquad\text{and}\qquad f(G) = \frac{S(G)}{|G|}.
$$

By the Gauss totient identity, the cyclic subgroups $H \in C(G)$ contribute $\sum_{H \in C(G)} \varphi(|H|) = |G|$, so

$$
f(G) = 1 + \frac{1}{|G|} \sum_{H \le G,\; H \notin C(G)} |\operatorname{Aut}(H)|.
$$

Moreover, $f$ is multiplicative on direct products of groups of coprime orders: $f(G_1 \times G_2) = f(G_1)f(G_2)$ whenever $\gcd(|G_1|, |G_2|) = 1$.

At the end of Remark 3.4 of `arXiv:2611.34371v1`, Tărnăuceanu posed:

> *It remains an open problem to determine the accumulation points of $\operatorname{Im}(f)$ (or to decide whether $\operatorname{Im}(f)$ is closed and discrete in $[1, \infty)$).*

We resolve the discreteness question in the **negative** and establish explicit infinite families of accumulation points across all finite Cantor–Bendixson derived-set levels.

---

## 2. Main Results

### Theorem 1 (Exact Closed Form for All Rank-2 Abelian $p$-Groups)
For every prime $p$ and all integers $a \ge b \ge 1$,

$$
S(\mathbb{Z}_{p^a} \times \mathbb{Z}_{p^b}) = p^{a+b} L(p, b) - C(p, b), \qquad f(\mathbb{Z}_{p^a} \times \mathbb{Z}_{p^b}) = L(p, b) - \frac{C(p, b)}{p^{a+b}},
$$

where

$$
L(p, b) = 1 + (p - 1) \sum_{s=1}^{b} p^{2s - 1} = 1 + \frac{p(p^{2b} - 1)}{p + 1} \in \mathbb{Z}_{>0},
$$

$$
C(p, b) = (p - 1) \sum_{s=1}^{b} p^{4s - 3} = \frac{p(p^{4b} - 1)}{(p + 1)(p^2 + 1)} \in \mathbb{Z}_{>0}.
$$

In particular, for $b = 1$:

$$
f(\mathbb{Z}_{p^a} \times \mathbb{Z}_p) = (p^2 - p + 1) - \frac{p - 1}{p^a},
$$

and for $p = 2, b = 1$:

$$
f(\mathbb{Z}_{2^a} \times \mathbb{Z}_2) = 3 - \frac{1}{2^a} \qquad (a \ge 1).
$$

### Corollary 2 (Non-Discreteness and Infinite Families of Accumulation Points)
1. **$\operatorname{Im}(f)$ is not discrete in $[1, \infty)$:** $f(\mathbb{Z}_{2^a} \times \mathbb{Z}_2) = 3 - 2^{-a}$ increases strictly to $3$, so $3 \in \operatorname{Im}(f)'$.
2. **Infinitely many integer accumulation points:** Every $L(p, b) = 1 + \frac{p(p^{2b}-1)}{p+1}$ ($p$ prime, $b \ge 1$) lies in $\operatorname{Im}(f)'$ (e.g., $3, 7, 11, 21, 43, 61, \dots$).
3. **Infinitely many non-integer rational accumulation points:** For every finite group $H$ with $p \nmid |H|$, coprime multiplicativity gives $f((\mathbb{Z}_{p^a} \times \mathbb{Z}_{p^b}) \times H) \to L(p, b)\,f(H)$, so $L(p, b)\,f(H) \in \operatorname{Im}(f)'$. Taking $H = \mathbb{Z}_2 \times \mathbb{Z}_2$ ($f(H) = 5/2$) and odd primes $p$ yields $\frac{5}{2} L(p, b) \in \operatorname{Im}(f)'$ (beginning at $\frac{35}{2}$).

### Theorem 3 (Infinite Cantor–Bendixson Rank $\ge \omega$)
Let $X^{(0)} = X$ and $X^{(r+1)} = (X^{(r)})'$ be the iterated Cantor–Bendixson derived sets of $X \subseteq \mathbb{R}$. For every integer $r \ge 1$, any $r$ pairwise distinct primes $p_1, \dots, p_r$, and any integers $b_1, \dots, b_r \ge 1$,

$$
\prod_{i=1}^{r} L(p_i, b_i) \in \operatorname{Im}(f)^{(r)}.
$$

Hence every finite derived set $\operatorname{Im}(f)^{(r)}$ is infinite, and the Cantor–Bendixson rank of $\operatorname{Im}(f)$ is at least $\omega$.

---

## 3. Complete Proof

### Step 1: Automorphism Orders of $\mathbb{Z}_{p^r} \times \mathbb{Z}_{p^s}$ ($r \ge s \ge 1$)
An endomorphism $\phi$ of $\mathbb{Z}_{p^r} \times \mathbb{Z}_{p^s}$ is uniquely determined by $\phi(1, 0) = (u, w)$ and $\phi(0, 1) = (p^{r-s} v, t)$ with $u \in \mathbb{Z}_{p^r}$ and $v, w, t \in \mathbb{Z}_{p^s}$ (because $\phi(0, 1)$ must have order dividing $p^s$). Such $\phi$ is an automorphism iff its reduction modulo $p$ lies in $\operatorname{GL}_2(\mathbb{F}_p)$:
- If $r = s$, reduction modulo $p$ maps onto $\operatorname{GL}_2(\mathbb{F}_p)$ with kernel of size $p^{4(r-1)}$, giving

$$
|\operatorname{Aut}(\mathbb{Z}_{p^r} \times \mathbb{Z}_{p^r})| = p^{4(r-1)}(p^2 - 1)(p^2 - p) = p^{4r - 3}(p - 1)^2(p + 1).
$$

- If $r > s$, the upper-right entry $p^{r-s} v \equiv 0 \pmod p$, so the reduced matrix is lower-triangular and invertible iff $p \nmid u$ and $p \nmid t$. This gives $p^{r-1}(p-1) \cdot p^s \cdot p^s \cdot p^{s-1}(p-1) = p^{r + 3s - 2}(p - 1)^2$ automorphisms.

### Step 2: Counting Subgroups of Type $(s + d, s)$ in $G = \mathbb{Z}_{p^a} \times \mathbb{Z}_{p^b}$
Fix $1 \le s \le b$ and $0 \le d \le a - s$, and set $B = b - s$. Since $G$ has rank $2$, its $p^s$-torsion subgroup $\Omega_s(G) = \{x \in G : p^s x = 0\} \cong \mathbb{Z}_{p^s} \times \mathbb{Z}_{p^s}$ has order $p^{2s}$. Every subgroup $H \le G$ of type $(s + d, s)$ also has $|\Omega_s(H)| = p^{2s}$, so $\Omega_s(H) = \Omega_s(G)$ and hence $\Omega_s(G) \le H$.

By the correspondence theorem, subgroups $H \le G$ of type $(s + d, s)$ correspond bijectively to cyclic subgroups of order $p^d$ in $G / \Omega_s(G) \cong \mathbb{Z}_{p^{a-s}} \times \mathbb{Z}_{p^B}$:
- For $d = 0$, there is $N_{a,b}(s, s) = 1$ such subgroup.
- For $1 \le d \le B$, there are $p^{2d} - p^{2d-2}$ elements of order $p^d$; dividing by $\varphi(p^d) = p^{d-1}(p - 1)$ gives $N_{a,b}(s + d, s) = p^{d-1}(p + 1)$.
- For $B < d \le a - s$, there are $p^{d + B} - p^{d - 1 + B}$ elements of order $p^d$; dividing by $\varphi(p^d) = p^{d-1}(p - 1)$ gives $N_{a,b}(s + d, s) = p^B$.

### Step 3: Exact Telescoping of the Layer Sum
For fixed $1 \le s \le b$, let $\Sigma_s = \sum_{d=0}^{a-s} N_{a,b}(s+d, s)\,|\operatorname{Aut}(\mathbb{Z}_{p^{s+d}} \times \mathbb{Z}_{p^s})|$.
- **Range $0 \le d \le B$:** Both $d = 0$ and $1 \le d \le B$ yield the identical term $(p - 1)^2(p + 1)p^{4s - 3 + 2d} = (p - 1)(p^2 - 1)p^{4s - 3 + 2d}$. Summing over $d = 0, \dots, B$:

$$
\Sigma_s^{(1)} = (p - 1)\bigl(p^{4s - 3 + 2(B + 1)} - p^{4s - 3}\bigr) = (p - 1)\bigl(p^{2b + 2s - 1} - p^{4s - 3}\bigr).
$$

- **Range $B + 1 \le d \le a - s$:** Writing $d = B + 1 + i$ ($0 \le i < a - b$), each term is $p^B \cdot p^{4s + B + 1 + i - 2}(p - 1)^2 = (p - 1)^2 p^{2b + 2s - 1 + i}$. Summing over $i = 0, \dots, a - b - 1$:

$$
\Sigma_s^{(2)} = (p - 1)\bigl(p^{2b + 2s - 1 + (a - b)} - p^{2b + 2s - 1}\bigr) = (p - 1)\bigl(p^{a + b + 2s - 1} - p^{2b + 2s - 1}\bigr).
$$

- **Cancellation:** Adding $\Sigma_s^{(1)} + \Sigma_s^{(2)}$ cancels $(p - 1)p^{2b + 2s - 1}$ identically:

$$
\Sigma_s = (p - 1)\bigl(p^{a + b + 2s - 1} - p^{4s - 3}\bigr).
$$

Summing over $s = 1, \dots, b$ and adding the cyclic contribution $|G| = p^{a+b}$ gives

$$
S(\mathbb{Z}_{p^a} \times \mathbb{Z}_{p^b}) = p^{a+b}\left(1 + (p - 1)\sum_{s=1}^{b} p^{2s - 1}\right) - (p - 1)\sum_{s=1}^{b} p^{4s - 3} = p^{a+b} L(p, b) - C(p, b),
$$

proving Theorem 1 and Corollary 2.

### Step 4: Induction for Cantor–Bendixson Rank $\ge \omega$
For any finite set $F$ of primes, let $I_F \subseteq \operatorname{Im}(f)$ be the image of $f$ on finite groups of order coprime to every prime in $F$. We prove by induction on $r \ge 0$ that for any $r$ distinct primes $p_1, \dots, p_r \notin F$ and $b_1, \dots, b_r \ge 1$, $\prod_{i=1}^r L(p_i, b_i) \in I_F^{(r)}$:
- **Base case ($r = 0$):** $1 = f(\{1\}) \in I_F^{(0)}$.
- **Inductive step ($r \ge 1$):** Set $F' = F \cup \{p_1\}$ and $P = \prod_{i=2}^r L(p_i, b_i) \in I_{F'}^{(r-1)}$. For each $a \ge b_1$, set $c_a = f(\mathbb{Z}_{p_1^a} \times \mathbb{Z}_{p_1^{b_1}}) > 0$. By coprime multiplicativity, $c_a \cdot I_{F'} \subseteq I_F$. Scaling by $c_a > 0$ is a homeomorphism of $\mathbb{R}$, so $c_a P \in (c_a I_{F'})^{(r-1)} \subseteq I_F^{(r-1)}$. Since $c_a P$ increases strictly to $L(p_1, b_1) P = \prod_{i=1}^r L(p_i, b_i)$ as $a \to \infty$, we conclude $\prod_{i=1}^r L(p_i, b_i) \in I_F^{(r)}$.

Setting $F = \emptyset$ proves Theorem 3.

### Remark on Non-Abelian Witnesses and $D_8$
The non-abelian modular $2$-groups $M_{2^{a+1}} = \langle x, y \mid x^{2^a} = y^2 = 1,\, yxy = x^{1 + 2^{a-1}} \rangle$ ($a \ge 3$) have the exact same subgroup lattice and automorphism orders as $\mathbb{Z}_{2^a} \times \mathbb{Z}_2$, so $f(M_{2^{a+1}}) = 3 - 2^{-a} \to 3$ as well. We also note a minor arithmetic slip in Table 1 of `arXiv:2611.34371v1` for $D_8$: the displayed sum $1 + 5\cdot 1 + (2 + 2\cdot 6) + 8$ equals $28$, giving $f(D_8) = 7/2$ rather than $11/4$ (whereas $f(\mathbb{Z}_4 \times \mathbb{Z}_2) = 11/4$ is exact).
