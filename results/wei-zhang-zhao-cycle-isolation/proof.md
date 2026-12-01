# Refuting Conjecture 1.5 of Wei, Zhang, and Zhao on $C_k$-Isolation

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)

---

## 1. Problem Statement and Background

Let $G = (V, E)$ be a finite simple graph of order $n = |V(G)|$ and size $m = |E(G)|$. For $v \in V(G)$, let $N_G(v) = \{u \in V(G) : uv \in E(G)\}$ and $N_G[v] = \{v\} \cup N_G(v)$. For $D \subseteq V(G)$, set $N_G[D] = \bigcup_{v \in D} N_G[v]$. For an integer $k \ge 3$, a subset $D \subseteq V(G)$ is a **$C_k$-isolating set** of $G$ if the induced subgraph $G - N_G[D]$ contains no copy of the $k$-cycle $C_k$ as a subgraph. The **$C_k$-isolation number** of $G$, denoted $\iota(G, C_k)$, is the minimum size of a $C_k$-isolating set of $G$.

Borg, Fenech, and Kaemawichanurat (*Discrete Math.* 345, 2022) proved that $\iota(G, C_3) \le (m + 1)/5$ for every connected graph $G \not\cong C_3$. Wei, Zhang, and Zhao ([arXiv:2310.17337v1](https://arxiv.org/abs/2310.17337), Oct 2023; *Discrete Mathematics, Algorithms and Applications*, [DOI:10.1142/S1793830926500679](https://doi.org/10.1142/S1793830926500679), July 2026) proved that $\iota(G, C_4) \le (m + 1)/6$ for every connected graph $G \not\cong C_4$ (subsequently extended to all non-triangle cycles by Borg and Scicluna, *Discrete Appl. Math.* 394, Dec 2026; [arXiv:2510.08361v1](https://arxiv.org/abs/2510.08361)), and posed the following general conjecture:

**Conjecture 1.5 (Wei–Zhang–Zhao).** *If $G \not\cong C_k$ is a connected graph of size $m$, then*

$$
\iota(G, C_k) \le \frac{m + 1}{k + 2}.
$$

We show that Conjecture 1.5 is false for every $k \ge 9$, admits arbitrarily large additive violations for every $k \ge 9$, and fails by an unbounded multiplicative factor as $k \to \infty$.

---

## 2. Universal Refutation for Every $k \ge 9$

**Construction 1 (Subdivided $K_4$).** Let $k \ge 9$ be any integer, and choose integers $a, b, c \ge 3$ with $a + b + c = k$ (for instance, $a = 3$, $b = 3$, $c = k - 6$). Let $G(a, b, c)$ be the simple graph obtained from the complete graph $K_4$ on branch vertices $\{0, 1, 2, 3\}$ by replacing each edge with an internally vertex-disjoint path of length:

- $a$ on the opposite edges $\{0, 1\}$ and $\{2, 3\}$,
- $b$ on the opposite edges $\{0, 2\}$ and $\{1, 3\}$,
- $c$ on the opposite edges $\{0, 3\}$ and $\{1, 2\}$.

**Theorem 1.** *For every $k \ge 9$ and every choice of $a, b, c \ge 3$ with $a + b + c = k$, the graph $G = G(a, b, c)$ is connected, $G \not\cong C_k$, has order $n = 2k - 2$ and size $m = 2k$, and satisfies*

$$
\iota(G, C_k) = 2 > \frac{2k + 1}{k + 2} = \frac{m + 1}{k + 2}.
$$

*Proof.* Since $a, b, c \ge 3$, $G$ is a simple subdivision of $K_4$, hence connected. Its order is

$$
n = 4 + 2(a - 1) + 2(b - 1) + 2(c - 1) = 2(a + b + c) - 2 = 2k - 2,
$$

and its size is

$$
m = 2a + 2b + 2c = 2k.
$$

Because $G$ has four vertices of degree $3$, $G \not\cong C_k$.

For each branch vertex $u \in \{0, 1, 2, 3\}$, let $T_u$ denote the cycle of $G$ formed by the three subdivided paths connecting the remaining three branch vertices $\{0, 1, 2, 3\} \setminus \{u\}$. Because opposite edges of $K_4$ share the same length, each of the four triangles $T_0, T_1, T_2, T_3$ uses one path of length $a$, one of length $b$, and one of length $c$, and is therefore a simple cycle of exact length $a + b + c = k$.

Now let $x \in V(G)$ be arbitrary. We show that $G - N_G[x]$ contains at least one of $T_0, T_1, T_2, T_3$:

1. **Case 1: $x = u$ is a branch vertex.** Then $N_G[u]$ consists of $u$ together with the three internal vertices at distance $1$ from $u$ along the three paths incident to $u$. Since $a, b, c \ge 3$, none of these vertices is a branch vertex, and none lies on the three paths between $\{0, 1, 2, 3\} \setminus \{u\}$. Hence $V(T_u) \cap N_G[u] = \emptyset$, so $T_u \subseteq G - N_G[u]$.
2. **Case 2: $x$ is an internal vertex on the path $P_{uv}$ of length $L \in \{a, b, c\} \ge 3$ between branch vertices $u$ and $v$.** Let $i \in \{1, \dots, L - 1\}$ be the distance from $u$ to $x$ along $P_{uv}$.
   - If $i = 1$, then $N_G[x]$ consists of $u$, $x$, and the vertex at distance $2$ from $u$ on $P_{uv}$. Since $L \ge 3$, $v \notin N_G[x]$, so every vertex of $N_G[x]$ is either $u$ or an internal vertex of $P_{uv}$. Consequently, $V(T_u) \cap N_G[x] = \emptyset$, and $T_u \subseteq G - N_G[x]$.
   - If $i \ge 2$, then $u \notin N_G[x]$, so every vertex of $N_G[x]$ is either $v$ (if $i = L - 1$) or an internal vertex of $P_{uv}$. Consequently, $V(T_v) \cap N_G[x] = \emptyset$, and $T_v \subseteq G - N_G[x]$.

Thus no singleton $\{x\}$ is a $C_k$-isolating set of $G$, proving $\iota(G, C_k) \ge 2$. Conversely, for $D = \{0, 1\}$, deleting $N_G[D]$ removes both branch vertices $0$ and $1$ and cuts all five paths incident to $\{0, 1\}$, leaving only the intact path $P_{23}$ with at most four pendant paths attached to $2$ and $3$ (plus possibly an isolated path from the interior of $P_{01}$ if $a \ge 4$). Hence $G - N_G[\{0, 1\}]$ is a forest, so $\iota(G, C_k) = 2$. Finally,

$$
2 - \frac{m + 1}{k + 2} = 2 - \frac{2k + 1}{k + 2} = \frac{3}{k + 2} > 0. \qquad \square
$$

---

## 3. Unbounded Additive Violation for Every $k \ge 9$

**Construction 2 (Chained Copies).** Fix $k \ge 9$ and $a, b, c \ge 3$ with $a + b + c = k$. For any integer $q \ge 1$, take $q$ vertex-disjoint copies $G^{(1)}, \dots, G^{(q)}$ of $G(a, b, c)$, and for each $i \in \{1, \dots, q - 1\}$ join branch vertex $0^{(i)}$ of $G^{(i)}$ to branch vertex $0^{(i+1)}$ of $G^{(i+1)}$ by a path of length $3$ (adding two internal vertices $w_{i,1}, w_{i,2}$ and three edges $0^{(i)}w_{i,1}$, $w_{i,1}w_{i,2}$, $w_{i,2}0^{(i+1)}$). Call the resulting connected graph $G_q(a, b, c)$.

**Theorem 2.** *For every $k \ge 9$ and every $q \ge 1$, the connected graph $G_q = G_q(a, b, c) \not\cong C_k$ has size $m_q = (2k + 3)q - 3$, $C_k$-isolation number $\iota(G_q, C_k) = 2q$, and additive excess*

$$
\iota(G_q, C_k) - \frac{m_q + 1}{k + 2} = \frac{q + 2}{k + 2} \xrightarrow{q \to \infty} +\infty.
$$

*Proof.* The size is $m_q = 2kq + 3(q - 1) = (2k + 3)q - 3$. For every vertex $x \in V(G_q)$, its closed neighborhood $N_{G_q}[x]$ intersects $V(G^{(i)})$ for at most one index $i \in \{1, \dots, q\}$:

- If $x \in V(G^{(i)})$, then $N_{G_q}[x]$ intersects only $V(G^{(i)})$ and possibly adjacent bridge vertices $w_{i,1}$ or $w_{i-1,2}$, never any $V(G^{(j)})$ with $j \neq i$.
- If $x = w_{i,1}$, then $N_{G_q}[x] \cap V(G^{(i)}) = \{0^{(i)}\} \subseteq N_{G^{(i)}}[0^{(i)}]$ and $N_{G_q}[x] \cap V(G^{(j)}) = \emptyset$ for all $j \neq i$; symmetrically for $x = w_{i,2}$ and $G^{(i+1)}$.

Moreover, whenever $N_{G_q}[x] \cap V(G^{(i)}) \neq \emptyset$, this intersection is contained in $N_{G^{(i)}}[y]$ for some $y \in V(G^{(i)})$. Let $D$ be any $C_k$-isolating set of $G_q$, and partition $D$ according to the unique copy $i$ (if any) hit by $N_{G_q}[x]$. Each copy $G^{(i)}$ must be hit by at least $\iota(G^{(i)}, C_k) = 2$ vertices of $D$, so $|D| \ge 2q$. Conversely, $D^* = \bigcup_{i=1}^q \{0^{(i)}, 1^{(i)}\}$ has size $2q$ and $G_q - N_{G_q}[D^*]$ is a forest, so $\iota(G_q, C_k) = 2q$. Finally,

$$
2q(k + 2) - (m_q + 1) = (2k + 4)q - \bigl((2k + 3)q - 2\bigr) = q + 2,
$$

yielding $\iota(G_q, C_k) - (m_q + 1)/(k + 2) = (q + 2)/(k + 2)$. $\square$

---

## 4. Unbounded Multiplicative Violation via the Torus Comb Cycle

We now prove that no constant factor $C$ can rescue Conjecture 1.5: there exist connected graphs $H_t \not\cong C_{k_t}$ for which $(m_t + 1)/(k_t + 2) < 4$ uniformly for all $t \ge 1$, while $\iota(H_t, C_{k_t}) \ge t + 1 \to +\infty$.

**Lemma 3 (Torus Comb Cycle Lemma).** *Let $t \ge 1$ be an integer, set $r = 4t$, and let $T_r = C_r \square C_r$ be the $r \times r$ torus graph on vertex set $\mathbb{Z}_r \times \mathbb{Z}_r$. For every subset $S \subseteq V(T_r)$ with $|S| \le t$, the graph $T_r - S$ contains a simple cycle of exact length*

$$
c_t = 8t^2 + 2t.
$$

*Proof.* Because $|S| \le t < 4t = r$, by the pigeonhole principle there exists a column $j^* \in \mathbb{Z}_r$ completely disjoint from $S$, i.e., $(i, j^*) \notin S$ for every $i \in \mathbb{Z}_r$.

Partition the $r = 4t$ rows into $2t$ pairwise disjoint consecutive double-rows (blocks)

$$
B_q = \{2q, 2q + 1\}, \qquad q \in \{0, 1, \dots, 2t - 1\}.
$$

Since $|S| \le t$, at most $t$ blocks intersect $S$, so at least $2t - t = t$ blocks are completely disjoint from $S$. Choose a subset $Q \subseteq \{0, 1, \dots, 2t - 1\}$ of **exact** cardinality $|Q| = t$ consisting of untouched blocks.

Construct a closed walk $C$ in $T_r$ by traversing the blocks $q = 0, 1, \dots, 2t - 1$ in order:

- If $q \notin Q$, visit the $2$ spine vertices $(2q, j^*)$ and $(2q + 1, j^*)$.
- If $q \in Q$, sweep right across row $2q$ from $(2q, j^*)$ to $(2q, j^* + r - 1)$, step down to $(2q + 1, j^* + r - 1)$, and sweep left across row $2q + 1$ back to $(2q + 1, j^*)$, visiting all $2r$ vertices of block $B_q$.

Every consecutive pair (including the wrap-around from $(r - 1, j^*)$ to $(0, j^*)$) is an edge of $T_r$. Because the blocks $B_q$ are pairwise disjoint and each row sweep visits the $r$ distinct columns $(j^* + s) \bmod r$ ($0 \le s < r$) once, all vertices of $C$ are pairwise distinct. Every vertex of $C$ lies either in the untouched column $j^*$ or in an untouched block $B_q$ ($q \in Q$), so $V(C) \cap S = \emptyset$. Finally, the exact length of $C$ is

$$
|C| = (2t - t) \cdot 2 + t \cdot (2r) = 2t + t \cdot 8t = 8t^2 + 2t. \qquad \square
$$

**Theorem 4 (Unbounded Multiplicative Violation).** *For every integer $t \ge 1$, let $H_t = (T_{4t})_3$ be the simple graph obtained from the torus $T_{4t} = C_{4t} \square C_{4t}$ by subdividing every edge into a path of length $3$, and set $k_t = 3(8t^2 + 2t) = 24t^2 + 6t$. Then $H_t$ is connected, $H_t \not\cong C_{k_t}$, has size $m_t = 96t^2$, and satisfies*

$$
\frac{m_t + 1}{k_t + 2} = \frac{96t^2 + 1}{24t^2 + 6t + 2} < 4 \qquad \text{and} \qquad \iota(H_t, C_{k_t}) \ge t + 1.
$$

*In particular, Conjecture 1.5 fails for every $t \ge 3$, and the violation ratio is unbounded:*

$$
\frac{\iota(H_t, C_{k_t})}{(m_t + 1)/(k_t + 2)} > \frac{t + 1}{4} \xrightarrow{t \to \infty} +\infty.
$$

*Proof.* The torus $T_{4t}$ has $(4t)^2 = 16t^2$ vertices and $2(4t)^2 = 32t^2$ edges, so $H_t$ is connected, has branch vertices of degree $4$ (hence $H_t \not\cong C_{k_t}$), and has size $m_t = 3 \cdot 32t^2 = 96t^2$.

Let $D \subseteq V(H_t)$ be any subset with $|D| \le t$. Because every edge $uv$ of $T_{4t}$ is subdivided into a path $u - w_1 - w_2 - v$ of length $3$, the closed neighborhood $N_{H_t}[x]$ of any vertex $x \in V(H_t)$ intersects at most one branch vertex $u_x \in V(T_{4t})$ (if $x = u$ is a branch vertex, $N_{H_t}[x]$ contains only $u$ and its incident first subdivision vertices; if $x = w_1$, $N_{H_t}[x] = \{u, w_1, w_2\}$ touches only $u$; if $x = w_2$, $N_{H_t}[x] = \{w_1, w_2, v\}$ touches only $v$). Moreover, $N_{H_t}[x]$ touches no edge of $T_{4t}$ whose endpoints are both different from $u_x$.

Setting $S = \{u_x : x \in D\} \subseteq V(T_{4t})$ gives $|S| \le |D| \le t$ and $(T_{4t} - S)_3 \subseteq H_t - N_{H_t}[D]$. By Lemma 3, $T_{4t} - S$ contains a simple cycle of length $8t^2 + 2t$, whose $3$-subdivision is a simple cycle of exact length $k_t = 3(8t^2 + 2t) = 24t^2 + 6t$ in $H_t - N_{H_t}[D]$. Thus no set of size at most $t$ is $C_{k_t}$-isolating, giving $\iota(H_t, C_{k_t}) \ge t + 1$.

Finally, for every $t \ge 1$,

$$
4(k_t + 2) = 4(24t^2 + 6t + 2) = 96t^2 + 24t + 8 > 96t^2 + 1 = m_t + 1,
$$

so $(m_t + 1)/(k_t + 2) < 4$ and

$$
\frac{\iota(H_t, C_{k_t})}{(m_t + 1)/(k_t + 2)} \ge \frac{(t + 1)(k_t + 2)}{m_t + 1} > \frac{t + 1}{4}.
$$

For every $t \ge 3$, $t + 1 \ge 4 > (m_t + 1)/(k_t + 2)$, strictly violating Conjecture 1.5. $\square$

---

## 5. Remark on $3$-Regular Counterexamples

The failure of Conjecture 1.5 does not depend on degree-$2$ subdivision vertices. Direct verification in `verify.py` shows that the $3$-regular Generalized Petersen graph $GP(8, 2)$ ($n = 16$, $m = 24$) satisfies $C_{11} \subseteq GP(8, 2) - N[v]$ for every vertex $v \in V(GP(8, 2))$, so

$$
\iota\bigl(GP(8, 2), C_{11}\bigr) \ge 2 > \frac{24 + 1}{11 + 2} = \frac{25}{13} \approx 1.9231.
$$

Likewise, the prism $C_r \square K_2 = GP(r, 1)$ ($n = 2r$, $m = 3r$) violates Conjecture 1.5 for every $r \ge 10$ at $k = 2r - 6$, since $\iota(C_r \square K_2, C_{2r-6}) \ge 2 > (3r + 1)/(2r - 4)$.
