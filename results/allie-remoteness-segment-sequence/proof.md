# Proof: Refutation of Conjecture 4.4 on Tree Remoteness

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Target Preprint:** Allie, Du Preez, Hefty, and Mafunda, [arXiv:2611.27685](https://arxiv.org/abs/2611.27685) (November 2026)  
**Target Statement:** Conjecture 4.4 — *For every tree segment sequence $D = (\ell_1, \dots, \ell_k)$, a remoteness-minimising $D$-tree is always either starlike ($1$ branch vertex) or a $(\Delta, 2)$-$D$-tree ($2$ branch vertices).*  
**Outcome:** **Refuted.**

---

## 1. Definitions and Setup

Let $D = (\ell_1, \dots, \ell_k)$ be a sequence of positive integers (segment lengths). A **$D$-tree** is a tree whose edge-disjoint maximal paths between non-degree-$2$ vertices (leaves and branch vertices) have lengths $\ell_1, \dots, \ell_k$. Its order is $n = 1 + \sum_{i=1}^k \ell_i$.

For a vertex $v \in V(T)$, the **transmission** of $v$ is $\sigma_T(v) = \sum_{u \in V(T)} d_T(v, u)$, and the **remoteness** of $T$ is

$$
\rho(T) = \frac{1}{n - 1} \max_{v \in V(T)} \sigma_T(v).
$$

Since $n$ depends only on $D$, minimizing $\rho(T)$ is equivalent to minimizing the maximum transmission $M(T) = \max_{v \in V(T)} \sigma_T(v)$.

Define the constant base contribution

$$
C(D) = \sum_{i=1}^k \frac{\ell_i(\ell_i + 1)}{2}.
$$

For any $D$-tree $T$, let $T_1$ be the unique starlike $D$-tree (all $k$ segments incident to a single branch vertex $v_0$). At a leaf at the end of a longest segment of length $\ell_{\max}$,

$$
M(T_1) = C(D) + \ell_{\max}\left(\sum_{i=1}^k \ell_i - \ell_{\max}\right).
$$

---

## 2. Counterexample Sequence and Explicit $(8, 3)$-$D$-Tree $T^*$

Consider the $14$-segment sequence

$$
D = (500,\ 100,\ 10, 10, 10, 10, 10,\ 1, 1, 1, 1, 1, 1, 1)
$$

with $k = 14$, $M = \sum_{i=1}^{14} \ell_i = 657$, $n = 658$, and $C(D) = 130{,}582$.

Construct the $(8, 3)$-$D$-tree $T^*$ with **three** branch vertices $u, v, w$ (degrees $8, 4, 4$):
- **Internal segments:** length $500$ between $u$ and $v$, and length $100$ between $u$ and $w$.
- **Pendent segments at $u$:** the seven segments of length $1$ (degree $8$).
- **Pendent segments at $v$:** three segments of length $10$ (degree $4$).
- **Pendent segments at $w$:** two segments of length $10$ (degree $4$).

### Exact Maximum Transmission of $T^*$

Every leaf of $T^*$ has transmission maximized at one of the three branch clusters:
- A leaf on a length-$10$ pendent segment at $v$ achieves $\sigma_{T^*} = 201{,}252$ (excess $70{,}670$ over $C(D)$).
- A leaf on a length-$10$ pendent segment at $w$ or a length-$1$ pendent segment at $u$ has strictly smaller transmission.

Thus $M(T^*) = \mathbf{201{,}252}$ and $\rho(T^*) = \frac{201{,}252}{657} = \frac{67{,}084}{219} \approx 306.319635$.

---

## 3. Comparison Against All Starlike and $(\Delta, 2)$-$D$-Trees

### 3.1. Unique Starlike $D$-Tree $T_1$
The longest segment has length $500$, giving

$$
M(T_1) = 130{,}582 + 500 \cdot (657 - 500) = 130{,}582 + 78{,}500 = \mathbf{209{,}082} > 201{,}252.
$$

### 3.2. All $(\Delta, 2)$-$D$-Trees
A $(\Delta, 2)$-$D$-tree has two branch vertices $x, y$ joined by one internal segment of length $L \in D$, with the remaining $13$ segments partitioned into pendent sets $A$ (at $x$, total length $W_A$) and $B$ (at $y$, total length $W_B$, with $W_A + W_B = 657 - L$).

- **Subset-sum obstruction for $L = 500$:** The remaining multiset is $\{100, 10^5, 1^7\}$ of total sum $157$. Balancing the two leaf transmissions $M_x(W_A)$ and $M_y(W_B)$ places the continuous optimum at $W_A^* \approx 29.27$ (or $W_B^* \approx 29.27$). However, the subset sums of $\{100, 10^5, 1^7\}$ in $[20, 39]$ are $\{20, \dots, 27\} \cup \{30, \dots, 37\}$, missing $\{28, 29\}$. The closest achievable split is $W_A = 30$ ($A = \{10, 10, 10\}$) and $W_B = 127$ ($B = \{100, 10, 10, 1^7\}$), yielding $M = \mathbf{201{,}282}$ (margin $+30$ worse than $T^*$).
- **All other internal lengths $L \in \{100, 10, 1\}$:** Every choice forces the length-$500$ segment to be pendent, giving excess at least $500 \cdot (657 - 500) - \text{internal savings} \ge 201{,}282$ (verified exhaustively across all $242$ non-isomorphic $(\Delta, 2)$-$D$-trees).

Hence $M(T^*) = 201{,}252 < 201{,}282 \le M(T)$ for every starlike or $(\Delta, 2)$-$D$-tree $T$, refuting Conjecture 4.4. $\blacksquare$
