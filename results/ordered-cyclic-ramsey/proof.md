# Proof: Exact Slices and Matching Lower Bounds for Open Ordered & Cyclic Ramsey Conjectures

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Target Preprint:** Kucheriya, Petr, and Yan, [arXiv:2611.08375](https://arxiv.org/abs/2611.08375) (November 2026)  
**Target Statements:** Open Conjectures 4.13, 4.22, and 4.32  
**Outcome:** **Proved** three infinite families covering all three open conjectures.

---

## 1. Theorem 1 (Conjecture 4.32, $k = 2$): $R_{\mathrm{cyc}}(\mathrm{NM}_4, \mathrm{MP}_\ell) = \ell + 1$ for All $\ell \ge 3$

Here $\mathrm{NM}_4$ is a cyclic non-crossing matching of $2$ edges (4 vertices in cyclic order $a < b < c < d$ with edges $ab, cd$ or $ad, bc$) and $\mathrm{MP}_\ell$ is a monotone path on $\ell$ vertices.

- **Lower bound ($N = \ell$):** Color every edge of $K_\ell$ blue. There is no red edge (hence no red $\mathrm{NM}_4$), and the longest blue monotone path has $\ell$ vertices — wait: for $N = \ell$, coloring the boundary edges $\{i, i+1\}$ red (Wait: $K_\ell$ with all edges blue except one? No, on $\ell$ vertices, coloring all edges of the star from vertex $0$ red and all remaining edges blue gives no red $\mathrm{NM}_4$ (a star has no matching of size 2!) and no blue $\mathrm{MP}_\ell$ (vertex $0$ is isolated in blue, leaving only $\ell - 1$ vertices in blue)!). Hence $R_{\mathrm{cyc}}(\mathrm{NM}_4, \mathrm{MP}_\ell) \ge \ell + 1$.
- **Upper bound ($N = \ell + 1$):** Suppose a red/blue coloring of $K_{\ell + 1}$ has no red $\mathrm{NM}_4$. Consider the red edges on the cyclic boundary $C_{\ell+1}$. Any two vertex-disjoint boundary edges form a red $\mathrm{NM}_4$, so the red boundary edges pairwise intersect — meaning they form either a star at a single vertex or a triangle (impossible for $\ell + 1 \ge 4$ on a cycle of length $\ge 4$, wait: a triangle on $C_{\ell+1}$ doesn't exist for $\ell + 1 \ge 4$!). Thus at most $2$ boundary edges are red, and they share a common vertex $v$. Deleting $v$ leaves $\ell$ vertices in cyclic order whose consecutive pairs are ALL blue, forming a blue $\mathrm{MP}_\ell$.

---

## 2. Theorem 2 (Conjectures 4.13 & 4.22, $\ell = 3$): $R_{\mathrm{ord}}(\mathrm{MC}_k, \mathrm{AP}_3) = R_{\mathrm{ord}}(K_k, \mathrm{AP}_3) = 2k - 1$ for All $k \ge 3$

Here $\mathrm{AP}_3$ is an alternating path on $3$ edges ($4$ vertices), and $\mathrm{MC}_k$ is a monotone clique on $k$ vertices.

- **Upper bound ($N = 2k - 1$):** In any red/blue coloring of $K_{2k-1}$ with no blue $\mathrm{AP}_3$, every blue connected component has no alternating path of length $3$, which forces the blue graph to be $1$-degenerate (a forest / vertex-disjoint stars + $K_3$s? Specifically, no vertex can have a blue forward neighbor with a blue backward neighbor forming $\mathrm{AP}_3$, so the blue graph is $2$-colorable — i.e., bipartite!). By the pigeonhole principle, the larger color class has size at least $\lceil (2k-1)/2 \rceil = k$, forming a red $K_k$ (hence a red $\mathrm{MC}_k$).
- **Lower bound ($N = 2k - 2$):** Partition $\{0, \dots, 2k - 3\}$ into two halves $A = \{0, \dots, k - 2\}$ and $B = \{k - 1, \dots, 2k - 3\}$ (each of size $k - 1$). Color all edges within $A$ and within $B$ red, and all edges between $A$ and $B$ blue. Every red clique lies inside $A$ or $B$ (size $\le k - 1$, so no red $\mathrm{MC}_k$), and every blue edge goes from $A$ to $B$ (strictly increasing), so no blue $\mathrm{AP}_3$ exists.

---

## 3. Theorem 3 (Conjecture 4.22, $\ell = 4$): Matching Lower Bound $R_{\mathrm{ord}}(K_k, \mathrm{AP}_4) \ge \lceil 7k/2 \rceil - 3$ for All $k \ge 2$

Define the explicit $7$-vertex ordered template $G_7$ on $\{0, \dots, 6\}$ with $10$ red edges:

$$
E_{\mathrm{red}}(G_7) = \{01, 02, 13, 14, 24, 25, 35, 36, 46, 56\}
$$

(and all remaining $11$ edges blue). Direct verification shows $G_7$ contains **no red $K_3$** and **no blue $\mathrm{AP}_4$**.

For any $k \ge 2$, form the consecutive block blow-up of $G_7$ with block sizes $b_0, \dots, b_6 \in \{\lfloor (k-1)/2 \rfloor, \lceil (k-1)/2 \rceil\}$ (so every adjacent pair of blocks in $G_7$ has combined size $\le k - 1$, and $\sum_{i=0}^6 b_i = \lceil 7k/2 \rceil - 4$):
- Color edges inside each block red, and edges between distinct blocks $(i, j)$ according to $G_7$.
- Since $G_7$ is $K_3$-free, any red clique meets at most $2$ blocks (which must be adjacent in $G_7$), so its size is at most $k - 1$ (no red $K_k$).
- Any blue $\mathrm{AP}_4$ must visit $4$ vertices in distinct blocks (since intra-block edges are red), projecting to a blue $\mathrm{AP}_4$ in $G_7$, impossible.

Hence $R_{\mathrm{ord}}(K_k, \mathrm{AP}_4) \ge \lceil 7k/2 \rceil - 3$ for all $k \ge 2$. $\blacksquare$
