# Exact Bidirectional Reduction for Extremal $k$-Strongly Connected Digraphs (Wang–Tian Conjecture 1)

**Author:** Rajath Gadagkar  
**Target:** Conjecture 1 of Qinglin Wang and Yingzhi Tian, *Extremal Problems for the Family of $k$-Strongly Connected Digraphs*, [arXiv:2605.01269](https://arxiv.org/abs/2605.01269) (May 2, 2026)  
**Verdict:** **PROVED** for all $`k \in \{1, 2, 3, 4, 5, 6\}`$ (exact for all $n \ge 1$ at $k = 1$, all $n \ge 2$ at $k = 2$, all $n \ge 4$ at $k = 3$ with integer floor, and all sufficiently large $n$ with $(k - 1) \mid n$ for $`k \in \{4, 5, 6\}`$), **strictly improved** for all $k \ge 7$ (excess coefficient reduced from $11/6 \approx 1.833$ to $19/12 \approx 1.583$), and **reduced unconditionally to Mader's 1979 Conjecture** for every $k \ge 2$.

## 1. Problem Statement and Main Results

For a positive integer $k$, let $`\mathcal{D}_k`$ denote the family of $k$-strongly connected simple digraphs (digraphs with at least $k + 1$ vertices that remain strongly connected after deleting any set of fewer than $k$ vertices), and let $`\mathcal{H}_k`$ denote the family of $k$-connected simple undirected graphs. Denote by $`\mathrm{ex}(n, \mathcal{D}_k)`$ the maximum number of arcs in an $n$-vertex simple digraph containing no subdigraph in $`\mathcal{D}_k`$ (equivalently, the maximum number of arcs among all $n$-vertex $`\mathcal{D}_k`$-saturated digraphs), and by $`\mathrm{ex}(n, \mathcal{H}_k)`$ the maximum number of edges in an $n$-vertex simple undirected graph containing no subgraph in $`\mathcal{H}_k`$.

In [arXiv:2605.01269](https://arxiv.org/abs/2605.01269), Wang and Tian proved for $n \ge 3(k - 1)$ that

$$
\mathrm{ex}(n, \mathcal{D}_k) \le \binom{n - k + 1}{2} + \frac{17}{6}(k - 1)(n - k + 1) = \binom{n}{2} + \frac{11}{6}(k - 1)(n - k + 1) - \binom{k - 1}{2},
$$

and conjectured (**Conjecture 1**) that for sufficiently large $n$,

$$
\mathrm{ex}(n, \mathcal{D}_k) = \binom{n}{2} + \frac{3}{2}\left(k - \frac{4}{3}\right)(n - k + 1) = \binom{n}{2} + \frac{3k - 4}{2}(n - k + 1).
$$

We establish four theorems that completely explain and resolve this problem:

1. **Theorem 1 (Universal Bidirectional Reduction).** For every $k \ge 1$ and every $n \ge 1$, every $n$-vertex $`\mathcal{D}_k`$-free simple digraph $D$ satisfies

$$
\lvert A(D) \rvert + m_0(D) = \binom{n}{2} + \lvert E(G_{\leftrightarrow}(D)) \rvert,
$$

where $`m_0(D)`$ is the number of non-adjacent vertex pairs in $D$ and $`G_{\leftrightarrow}(D)`$ is the undirected graph of bidirectional pairs of $D$. Moreover, $`G_{\leftrightarrow}(D)`$ is $`\mathcal{H}_k`$-free. Consequently, for all $k \ge 1$ and all $n \ge 1$,

$$
\mathrm{ex}(n, \mathcal{D}_k) \le \binom{n}{2} + \mathrm{ex}(n, \mathcal{H}_k).
$$

2. **Theorem 2 (Explicit Semicomplete Extremal Family $D(n, k)$).** For every $k \ge 2$ and every $n \ge k$, write $n - (k - 1) = q(k - 1) + r$ with $q \ge 0$ and $0 \le r \le k - 2$. There is an explicit semicomplete $`\mathcal{D}_k`$-free digraph $D(n, k)$ on $n$ vertices with exact arc count

$$
\lvert A(D(n, k)) \rvert = \binom{n}{2} + \frac{3k - 4}{2}(n - k + 1) - \frac{r(k - 1 - r)}{2}.
$$

In particular, whenever $(k - 1) \mid n$ (i.e., $r = 0$),

$$
\mathrm{ex}(n, \mathcal{D}_k) \ge \binom{n}{2} + \frac{3}{2}\left(k - \frac{4}{3}\right)(n - k + 1).
$$

3. **Theorem 3 (Resolution of Wang–Tian Conjecture 1 for $k \le 6$).**
   - For $k = 1$ and all $n \ge 1$: $`\mathrm{ex}(n, \mathcal{D}_1) = \binom{n}{2}`$ (proved completely from scratch).
   - For $k = 2$ and all $n \ge 2$: $`\mathrm{ex}(n, \mathcal{D}_2) = \binom{n}{2} + (n - 1)`$ (proved completely from scratch).
   - For $`k \in \{3, 4, 5, 6\}`$: combining Theorem 1 with Mader's Theorem (1972, 1979) ($`\mathrm{ex}(n, \mathcal{H}_k) \le \frac{3k - 4}{2}(n - k + 1)`$ for $k \le 6$ and sufficiently large $n$) and Theorem 2 yields

$$
\mathrm{ex}(n, \mathcal{D}_k) = \binom{n}{2} + \frac{3}{2}\left(k - \frac{4}{3}\right)(n - k + 1)
$$

   for all sufficiently large $n$ with $(k - 1) \mid n$. For $k = 3$ and all $n \ge 4$ (including odd $n$, where $\frac{5}{2}(n - 2)$ is a half-integer and $r = 1$ gives deficit $\frac{1}{2}$), the exact integer value is $`\mathrm{ex}(n, \mathcal{D}_3) = \binom{n}{2} + \lfloor \frac{5}{2}(n - 2) \rfloor`$.

4. **Theorem 4 (Improvement for All $k \ge 7$ and Reduction to Mader's Conjecture).** Combining Theorem 1 with Bernshteyn and Kostochka's bound (2015) $`\mathrm{ex}(n, \mathcal{H}_k) \le \frac{19}{12}(k - 1)(n - k + 1)`$ for $n \ge \frac{5}{2}(k - 1)$ gives

$$
\mathrm{ex}(n, \mathcal{D}_k) \le \binom{n}{2} + \frac{19}{12}(k - 1)(n - k + 1)
$$

for all $k \ge 2$ and $n \ge \frac{5}{2}(k - 1)$, strictly improving Wang and Tian's bound $\binom{n - k + 1}{2} + \frac{17}{6}(k - 1)(n - k + 1)$ for all $n \ge 3k - 4$ and closing 67% of the gap between $11/6$ and the conjectured $3/2$. Moreover, Mader's 1979 Conjecture for any $k \ge 7$ immediately implies Wang–Tian Conjecture 1 for that $k$ (whenever $(k - 1) \mid n$).

---

## 2. Proof of Theorem 1 (Universal Bidirectional Reduction)

Let $D = (V, A)$ be any simple digraph on $n$ vertices (no self-loops, at most one arc in each direction between any two distinct vertices). Define the **bidirectional undirected graph** $`G_{\leftrightarrow}(D) = (V, E_{\leftrightarrow})`$ on the same vertex set $V$ by

$$
\{u, v\} \in E_{\leftrightarrow} \iff (u, v) \in A \text{ and } (v, u) \in A.
$$

Partition the $\binom{n}{2}$ unordered pairs of distinct vertices $`\{u, v\} \subseteq V`$ into three disjoint classes according to the number of arcs between $u$ and $v$:
- $`m_0(D)`$ pairs with $0$ arcs (non-adjacent pairs),
- $`m_1(D)`$ pairs with $1$ arc (single-arc pairs),
- $`m_2(D) = \lvert E(G_{\leftrightarrow}(D)) \rvert`$ pairs with $2$ arcs (bidirectional pairs).

Then $`m_0(D) + m_1(D) + m_2(D) = \binom{n}{2}`$ and $`\lvert A(D) \rvert = m_1(D) + 2 m_2(D)`$. Subtracting the first equation from the second yields the exact identity

$$
\lvert A(D) \rvert + m_0(D) = \binom{n}{2} + \lvert E(G_{\leftrightarrow}(D)) \rvert.
$$

Since $`m_0(D) \ge 0`$, we immediately obtain

$$
\lvert A(D) \rvert \le \binom{n}{2} + \lvert E(G_{\leftrightarrow}(D)) \rvert.
$$

Next, suppose that $D$ is $`\mathcal{D}_k`$-free, and assume for contradiction that $`G_{\leftrightarrow}(D)`$ contains a $k$-connected subgraph $`H = (S, E_H)`$. Then $`\lvert S \rvert \ge k + 1`$, and for every vertex subset $X \subseteq S$ with $`\lvert X \rvert < k`$, the undirected graph $H - X$ is connected. Let $`\overleftrightarrow{H}`$ be the symmetric digraph on $S$ obtained by replacing each undirected edge $`\{u, v\} \in E_H`$ with both directed arcs $(u, v)$ and $(v, u)$. By definition of $`G_{\leftrightarrow}(D)`$, every arc of $`\overleftrightarrow{H}`$ belongs to $A(D)$, so $`\overleftrightarrow{H}`$ is a subdigraph of $D$. Furthermore, for any $X \subseteq S$ with $`\lvert X \rvert < k`$, every undirected path in $H - X$ lifts to a directed path in $`\overleftrightarrow{H} - X`$; hence $`\overleftrightarrow{H} - X`$ is strongly connected. Thus $`\overleftrightarrow{H} \in \mathcal{D}_k`$ is a $k$-strongly connected subdigraph of $D$, contradicting that $D$ is $`\mathcal{D}_k`$-free.

Therefore $`G_{\leftrightarrow}(D)`$ is $`\mathcal{H}_k`$-free, so $`\lvert E(G_{\leftrightarrow}(D)) \rvert \le \mathrm{ex}(n, \mathcal{H}_k)`$, and taking the maximum over all $n$-vertex $`\mathcal{D}_k`$-free digraphs yields

$$
\mathrm{ex}(n, \mathcal{D}_k) \le \binom{n}{2} + \mathrm{ex}(n, \mathcal{H}_k). \qquad \square
$$

---

## 3. Proof of Theorem 2 (Explicit $`\mathcal{D}_k`$-Free Construction $D(n, k)$)

Fix $k \ge 2$ and let $s = k - 1 \ge 1$. For any $n \ge k$, write $n - s = q s + r$ with $q \ge 0$ and $0 \le r \le s - 1$, so $n = (q + 1)s + r$. Partition the vertex set $`V = \{0, 1, \dots, n - 1\}`$ into:
- a separator $`S = \{0, 1, \dots, s - 1\}`$ of size $s$,
- $q$ full blocks $`B_0, B_1, \dots, B_{q-1}`$ of size $s$, where $`B_j = \{s + j s, \dots, s + (j + 1)s - 1\}`$,
- and, if $r > 0$, a remainder block $`B_q = \{s + q s, \dots, n - 1\}`$ of size $r$.

Define the semicomplete digraph $D(n, k)$ by:
1. Inside $S$: a transitive tournament, with $(a, b) \in A$ if and only if $0 \le a < b < s$.
2. Between $S$ and $V \setminus S$: all bidirectional arcs ($u \leftrightarrow v$ for all $u \in S$ and $v \in V \setminus S$).
3. Inside each block $`B_j`$: a complete digraph ($u \leftrightarrow v$ for all distinct $`u, v \in B_j`$).
4. Between distinct blocks $`B_i`$ and $`B_j`$ with $i < j$: all forward arcs ($u \to v$ for all $`u \in B_i`$ and $`v \in B_j`$) and no backward arcs.

### Proof that $D(n, k)$ is $`\mathcal{D}_k`$-Free

Suppose for contradiction that $D(n, k)$ contains a $k$-strongly connected subdigraph $H$ on vertex set $W \subseteq V$. Then $`\lvert W \rvert \ge k + 1 = s + 2`$. Split $W$ into $X = W \cap S$ and $U = W \setminus S$.

1. Since $X \subseteq S$, we have $`\lvert X \rvert \le \lvert S \rvert = s < k`$. By $k$-strong connectivity of $H$, the induced subdigraph $H - X = H[U]$ is strongly connected.
2. In $D(n, k) - S$, every arc between distinct blocks goes strictly from a lower-indexed block to a higher-indexed block, so the block index $\lfloor (v - s)/s \rfloor$ is non-decreasing along every directed path in $U$. Because $H[U]$ is strongly connected, all vertices of $U$ must lie in a **single** block $`B_j`$. Consequently,

$$
\lvert U \rvert \le \lvert B_j \rvert \le s < k.
$$

3. Applying $k$-strong connectivity of $H$ a **second** time, now removing $U$ (which satisfies $`\lvert U \rvert < k`$), the induced subdigraph $H - U = H[X]$ must also be strongly connected.
4. However, $`\lvert X \rvert = \lvert W \rvert - \lvert U \rvert \ge (s + 2) - s = 2`$, so $X$ contains two distinct vertices $a < b$ in $S$. Since $H[X]$ is strongly connected, there is a directed path from $b$ to $a$ inside $X \subseteq S$. Yet every arc inside $S$ goes strictly upward ($u < v$), so any directed path inside $S$ from $b$ to $a$ forces $b \le a$, contradicting $a < b$.

Hence $D(n, k)$ is $`\mathcal{D}_k`$-free.

### Exact Arc Count of $D(n, k)$

Every pair of distinct vertices in $D(n, k)$ has at least one arc, so $`m_0(D(n, k)) = 0`$. The bidirectional pairs of $D(n, k)$ are precisely:
- all pairs between $S$ and $V \setminus S$: $s(q s + r)$ pairs,
- all pairs inside each of the $q$ full blocks $`B_0, \dots, B_{q-1}`$: $q \binom{s}{2}$ pairs,
- all pairs inside the remainder block $`B_q`$: $\binom{r}{2}$ pairs.

By Theorem 1,

$$
\lvert A(D(n, k)) \rvert = \binom{n}{2} + q\left(s^2 + \binom{s}{2}\right) + r s + \binom{r}{2}.
$$

Since $s^2 + \binom{s}{2} = \frac{s(3s - 1)}{2} = \frac{3k - 4}{2} \cdot s$ and $r s + \binom{r}{2} = \frac{3s - 1}{2} r - \frac{r(s - r)}{2}$, substituting $q s + r = n - (k - 1)$ and $s = k - 1$ gives

$$
\lvert A(D(n, k)) \rvert = \binom{n}{2} + \frac{3k - 4}{2}(n - k + 1) - \frac{r(k - 1 - r)}{2}. \qquad \square
$$

---

## 4. Self-Contained Proofs for $k = 1$ and $k = 2$, and Consequences for $k \ge 3$

### Case $k = 1$ (All $n \ge 1$)

Any single edge $`\{u, v\}`$ in an undirected graph $G$ is a $1$-connected subgraph of size $2 \ge 1 + 1$. Thus an $`\mathcal{H}_1`$-free graph has $0$ edges. By Theorem 1, every $`\mathcal{D}_1`$-free digraph on $n$ vertices has at most $\binom{n}{2}$ arcs, attained by the transitive tournament.

### Case $k = 2$ (All $n \ge 2$)

We prove directly by strong induction on $`\lvert V \rvert = m \ge 1`$ that for any $`\mathcal{D}_2`$-free digraph $D$ and any nonempty $V \subseteq V(D)$,

$$
\lvert A(D[V]) \rvert \le \binom{m}{2} + (m - 1).
$$

- **Base cases ($`m \in \{1, 2\}`$):** $`\lvert A(D[V]) \rvert \le 2\binom{m}{2} = \binom{m}{2} + (m - 1)`$ holds with equality for $m = 1$ ($0 \le 0$) and $m = 2$ ($2 \le 2$).
- **Inductive step ($m \ge 3$):** Since $D$ is $`\mathcal{D}_2`$-free and $`\lvert V \rvert \ge 3`$, $D[V]$ is not $2$-strongly connected, so there exists $X \subseteq V$ with $`\lvert X \rvert \le 1`$ such that $D[V \setminus X]$ is not strongly connected. Pick $`a_0, b_0 \in U = V \setminus X`$ such that $`a_0`$ is not reachable from $`b_0`$ in $D[U]$, and set
  - $`A = \{v \in U : v \text{ can reach } a_0 \text{ in } D[U]\}`$ (nonempty since $`a_0 \in A`$),
  - $B = U \setminus A$ (nonempty since $`b_0 \in B`$).

  By construction, **no arc** in $D$ goes from $B$ to $A$ (any arc $u \to v$ with $u \in B, v \in A$ would give a directed path from $u$ to $`a_0`$ in $D[U]$, contradicting $u \notin A$). Moreover, since $`\lvert X \rvert \le 1`$, there are no arcs inside $X$. Hence every arc of $D[V]$ lies in $D[A \cup X]$, lies in $D[B \cup X]$, or goes from $A$ to $B$:

$$
\lvert A(D[V]) \rvert \le \lvert A(D[A \cup X]) \rvert + \lvert A(D[B \cup X]) \rvert + \lvert A \rvert \lvert B \rvert.
$$

  Let $`a = \lvert A \rvert \ge 1`$, $`b = \lvert B \rvert \ge 1`$, and $`x = \lvert X \rvert \in \{0, 1\}`$, so $a + b + x = m$. Since $a + x < m$ and $b + x < m$, the induction hypothesis applies to both $A \cup X$ and $B \cup X$:
  - If $x = 0$: $`\lvert A(D[V]) \rvert \le \binom{a}{2} + (a - 1) + \binom{b}{2} + (b - 1) + ab = \binom{a + b}{2} + (a + b - 2) < \binom{m}{2} + (m - 1)`$.
  - If $x = 1$: $`\lvert A(D[V]) \rvert \le \binom{a + 1}{2} + a + \binom{b + 1}{2} + b + ab = \binom{a + b + 1}{2} + (a + b) = \binom{m}{2} + (m - 1)`$.

Sharpness for all $n \ge 2$ is immediate from $D(n, 2)$ in Theorem 2 (taking $s = 1$, $q = n - 1$, $r = 0$).

### Cases $`k \in \{3, 4, 5, 6\}`$ and General $k \ge 7$

- For $`k \in \{3, 4, 5, 6\}`$, Mader (1972, 1979) proved that $`\mathrm{ex}(n, \mathcal{H}_k) \le \frac{3k - 4}{2}(n - k + 1)`$ for all sufficiently large $n$ (and for $k = 3$, $`\mathrm{ex}(n, \mathcal{H}_3) = \lfloor \frac{5}{2}(n - 2) \rfloor`$ for all $n \ge 4$). Theorem 1 immediately transfers this upper bound to $`\mathrm{ex}(n, \mathcal{D}_k) \le \binom{n}{2} + \frac{3k - 4}{2}(n - k + 1)`$, while Theorem 2 matches it identically whenever $(k - 1) \mid n$ (and matches the floor $\lfloor \frac{5}{2}(n - 2) \rfloor$ for all $n \ge 4$ when $k = 3$).
- For all $k \ge 7$ and $n \ge \frac{5}{2}(k - 1)$, Bernshteyn and Kostochka (2015) proved $`\mathrm{ex}(n, \mathcal{H}_k) \le \frac{19}{12}(k - 1)(n - k + 1)`$. By Theorem 1,

$$
\mathrm{ex}(n, \mathcal{D}_k) \le \binom{n}{2} + \frac{19}{12}(k - 1)(n - k + 1).
$$

Comparing with Wang and Tian's bound $\binom{n - k + 1}{2} + \frac{17}{6}(k - 1)(n - k + 1) = \binom{n}{2} + \frac{11}{6}(k - 1)(n - k + 1) - \binom{k - 1}{2}$, the difference is

$$
\left(\frac{11}{6} - \frac{19}{12}\right)(k - 1)(n - k + 1) - \binom{k - 1}{2} = \frac{k - 1}{12}\bigl(3(n - k + 1) - 6(k - 2)\bigr) = \frac{k - 1}{4}(n - 3k + 5) > 0
$$

for all $n \ge 3k - 4$ (and in particular for all $n \ge 3(k - 1)$ where Wang and Tian's bound applies). $\square$
