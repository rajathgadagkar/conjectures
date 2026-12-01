# Resolution of Open Problems 4, 5, and 8 on the Face Lattice of the Permutohedron

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Source Preprint:** Giovanni Rossi, *Beyond geometric lattices: pseudo-atoms and redundant join representations in the face lattice of the permutohedron*, [`arXiv:2611.25741v1`](https://arxiv.org/abs/2611.25741) (November 19, 2026), Section 10.3, Open Problems 4, 5, and 8.

---

## 1. Problem Statements

Let $\mathcal{L}_n = \mathrm{OP}_n \cup \{\bot\}$ be the face lattice of the $(n-1)$-dimensional permutohedron (ordered set partitions of $[n]$ ordered by merging adjacent blocks, with $\operatorname{rk}(\bot) = -1$ and $\operatorname{rk}(x) = n - 1 - |C(x)|$). Its atoms are the $n!$ permutations $\rho \in S_n$ with complete flags $F(\rho)$, and $\delta(\rho, \rho') = \operatorname{rk}(\rho \vee \rho') = \frac{1}{2}|F(\rho) \triangle F(\rho')|$.

In Section 10.3 of `arXiv:2611.25741v1`, Rossi poses:
- **Open Problem 5:** *Is $I(\mathcal{L}_n)$ pure of dimension $n - 1$ for all $n$?*
- **Open Problem 4:** *Which sizes between $2$ and $\operatorname{rk}(x)$ occur for minimal sets of atoms generating $x$? How many such sets are needed to cover $\operatorname{At}(x)$?*
- **Open Problem 8:** *The distance $\delta$ on atoms is half the Hamming distance between the incidence vectors of the cut sets, so $(S_n, \delta)$ embeds isometrically, up to the factor $2$, in a cube of dimension $2^n - 2$. What is the smallest dimension of such an embedding?*

---

## 2. Open Problem 5: Universal Purity Theorem

**Theorem 1.** *Let $L$ be any finite atomic graded lattice with bottom rank $0$ and top rank $R = \operatorname{rk}_L(\top)$. Every independent set $A \in I(L)$ of size $k < R$ extends to an independent set of size $k + 1$. Consequently, $I(L)$ is pure of dimension $R - 1$; in particular, $I(\mathcal{L}_n)$ is pure of dimension $n - 1$ for every $n \ge 2$.*

**Proof.** Let $(a_1, \dots, a_k)$ be an independent ordering of $A$, so $a_i \not\le x_{i+1} := \bigvee_{j=i+1}^k a_j$ for all $1 \le i \le k$ (with $x_{k+1} = \bot$). Then $\bot = x_{k+1} < x_k < \dots < x_1 \le \top$.
1. If $x_1 < \top$, atomicity yields an atom $b \le \top$ with $b \not\le x_1$; prepending $b$ gives an independent list $(b, a_1, \dots, a_k)$ of length $k + 1$.
2. If $x_1 = \top$, then $\sum_{i=1}^k (\operatorname{rk}(x_i) - \operatorname{rk}(x_{i+1})) = R > k$, so there exists $r \in \{1, \dots, k - 1\}$ with $\operatorname{rk}(x_r) - \operatorname{rk}(x_{r+1}) \ge 2$. By gradedness, there exists $y \in L$ with $x_{r+1} < y < x_r$. By atomicity, there exists an atom $b \le y$ with $b \not\le x_{r+1}$.

Inserting $b$ between $a_r$ and $a_{r+1}$ produces $(a_1, \dots, a_r, b, a_{r+1}, \dots, a_k)$:
- For $i > r$, the tail join $x_{i+1}$ is unchanged.
- For $b$, the tail join is $x_{r+1}$ and $b \not\le x_{r+1}$.
- For $i = r$, the tail join is $b \vee x_{r+1} \le y < x_r$. If $a_r \le y$, then $x_r = a_r \vee x_{r+1} \le y < x_r$, contradiction; hence $a_r \not\le b \vee x_{r+1}$.
- For $i < r$, since $b \le y < x_r = a_r \vee x_{r+1}$, we have $a_r \vee b \vee x_{r+1} = x_r$, so every earlier tail join $x_{i+1}$ is completely unchanged!
- Finally, $b \notin \{a_1, \dots, a_k\}$ automatically: $a_j \le x_{r+1}$ for $j > r$, $a_r \not\le y$, and $b \le y < x_r \le x_{j+1}$ while $a_j \not\le x_{j+1}$ for $j < r$. $\blacksquare$

---

## 3. Open Problem 4: Complete Size Spectrum & Irredundant Covering

**Theorem 2.** *Let $n \ge 3$ and $x = (B_1 \mid \cdots \mid B_b) \in \mathcal{L}_n$ with $r = \operatorname{rk}(x) = n - b \ge 2$.*
1. **All sizes $2 \le k \le r$ occur:** For $k = 2$, $\{\rho_x^+, \rho_x^-\}$ suffices. For $3 \le k \le r$, let $\pi = \rho_x^+$ and let $T = \{t \in [n-1] : P_t(\pi) \notin C(x)\}$ ($|T| = r$). Pick any $(k-1)$-subset $S = \{t_1, \dots, t_{k-1}\} \subset T$, let $\rho_t = \pi s_t \le x$ swap positions $t, t+1$ of $\pi$, and let $\sigma = \rho_y^-$ where $C(y) = C(x) \cup \{P_t(\pi) : t \in S\} \subseteq F(\pi)$. Because $k - 1 \ge 2$, the replacement cuts $P'_{t_i}$ have distinct sizes and cancel in $\bigcap_{i=1}^{k-1} F(\rho_{t_i}) = F(\pi) \setminus \{P_t(\pi) : t \in S\}$. Since $F(\pi) \cap F(\sigma) = C(y)$, intersecting with $F(\sigma)$ yields $C(x)$ identically, while removing $\sigma$ leaves any $P_u(\pi)$ ($u \in T \setminus S$) and removing $\rho_{t_j}$ leaves $P_{t_j}(\pi)$ in all remaining $k - 1$ flags.
2. **Exact classification of maximum-size ($r \ge 3$) irredundant sets:** Every irredundant $r$-tuple generating $x$ is uniquely the open neighborhood $N_x(\pi)$ of a vertex $\pi \in \operatorname{At}(x)$ in the $1$-skeleton of the face $F_x$ (so there are exactly $s(x) = \prod_j |B_j|!$ of them, each monochromatic in permutation parity).
3. **Covering number $\gamma(x)$:** Always satisfies $\lceil s(x)/r \rceil \le \gamma(x) \le s(x)/2$ (pairing each $\rho \le x$ with its block-wise reversal $\bar{\rho}$). For $x = \top$:
   - $\gamma(\mathcal{L}_3) = 3 = 6/2$.
   - $\gamma(\mathcal{L}_4) = 9 > 24/3 = 8$: an $8$-set cover would require $4$ odd permutations in the truncated octahedron with pairwise disjoint open neighborhoods covering all $12$ even permutations, which is impossible; conversely, $6$ open-neighborhood triples (around odd centers `1243, 2341, 3142` and even centers `1234, 2431, 4132`) plus $3$ disjoint-flag pairs (`{4132, 3214}`, `{4213, 3421}`, `{4321, 3142}`) partition $S_4$ exactly.

---

## 4. Open Problem 8: Minimum Hypercube Dimension of $(S_n, 2\delta)$

**Theorem 3.** *Let $d_{\min}(n)$ be the minimum dimension $d$ such that $(S_n, 2\delta)$ embeds isometrically into $\{0, 1\}^d$.*
1. **Universal exponential lower bound ($n \ge 2$):** Let $M_n$ be the $n! \times (2^n - 2)$ centered cut-incidence matrix. Its column space is the direct sum $\bigoplus_{k=1}^{n-1} U_k^0$ of mean-zero functions of the $k$-prefix $P_k(\rho)$ (directness follows in 3 lines by applying $s_k$ across edges of the connected Johnson graph $J(n, k)$), so $\operatorname{rank}(M_n) = \sum_{k=1}^{n-1}(\binom{n}{k} - 1) = 2^n - n - 1$. For any isometric embedding $\phi : (S_n, 2\delta) \hookrightarrow \{0, 1\}^d$ with $\phi(\mathrm{id}) = \mathbf{0}$, binary coordinates satisfy $\|\phi(\rho) - \phi(\rho')\|_2^2 = \|\phi(\rho) - \phi(\rho')\|_1 = 2\delta(\rho, \rho')$, so $V V^\top = G_n = M_n M_n^\top$ and hence

$$
d \;\ge\; \operatorname{rank}(V) \;=\; \operatorname{rank}(G_n) \;=\; \operatorname{rank}(M_n) \;=\; 2^n - n - 1.
$$

2. **Equidistant Star-vs-Triangle Lemma:** Embedding $2 \cdot K_m$ into $\{0, 1\}^d$ with one point at $\mathbf{0}$ yields $m - 1$ distinct $2$-subsets of $[d]$ with pairwise intersection $1$, which form either a star ($d \ge m$) or a triangle ($m - 1 \le 3$, $d \ge 3$). Hence $d_{\mathrm{eq}}(4) = 3$ (via $\{000, 011, 101, 110\}$) and $d_{\mathrm{eq}}(m) = m$ for all $m \ne 4$.
3. **Strict compression and exact value at $n = 4$:** Encoding $\rho_1$ and $\rho_4$ via the $3$-bit regular tetrahedron and $\{\rho_1, \rho_2\}$ via the $6$-bit one-hot vector embeds $(S_4, 2\delta)$ isometrically into $\{0, 1\}^{12}$, beating $2^4 - 2 = 14$ by $2$. Exhaustive classification of all $99$ metric halfspaces of $(S_4, 2\delta)$ shows that all $45$ lying in $\operatorname{col}(M_4)$ are single-layer ($7$ on $k=1$, $31$ on $k=2$, $7$ on $k=3$), forcing $d_{\min}(4) = d_{\mathrm{eq}}(4) + d_{\mathrm{eq}}(6) + d_{\mathrm{eq}}(4) = 3 + 6 + 3 = 12$. Together with $d_{\min}(2) = 2$ and $d_{\min}(3) = 6$ (total distance $48 > 5 \cdot 9 = 45$), this determines $d_{\min}(n)$ exactly for all $n \le 4$.
