# Proof: Vertex-Weighted Graph Burning of Spiders

**Problem Source:** Ali Abdoli Masinan, Ayda Ataiy, Hourieh Mehrabiun, and Mohammad Reza Rahmani, *Vertex-Weighted Graph Burning: Bounds and Algorithms*, `arXiv:2612.02839v1` [cs.DS], submitted December 1, 2026 (Section 5, Open Problem on Spiders; Conjecture 3.3).

**Author:** Rajath Gadagkar

---

## 1. Statement of the Main Result

Let $G = (V, E)$ be a connected graph with positive integer vertex weights $w : V \to \mathbb{Z}_{>0}$ and maximum weight $w_{\max} = \max_{v \in V} w(v)$. In the vertex-weighted graph burning model (Definition 2.1 of Masinan et al.), at each round $t = 1, 2, \dots, B$:
1. Every vertex $v$ activated at an earlier round $a(v)$ transmits fire to all its neighbors at round $a(v) + w(v)$.
2. One chosen source vertex $x_t \in V$ is activated.

Equivalently (Lemma 2.5 of Masinan et al.), $b_w(G) \le B$ if and only if there exist $x_1, \dots, x_B \in V$ such that every $v \in V$ satisfies
$$d_w(x_i, v) \le B - i \quad \text{for some } i \in \{1, \dots, B\},$$
where $d_w(u, v)$ is the minimum sum of vertex weights along a path from $u$ to $v$ excluding the endpoint $v$.

For $W \ge 1$ and $B \ge 0$, define the **exact path burning capacity**
$$\operatorname{cap}_W(B) := \sum_{r=0}^{B-1} \bigl(2\lfloor r/W \rfloor + 1\bigr).$$

**Theorem 1 (Exact Capacity Bound for Vertex-Weighted Spiders).**
*For every spider $T$ of order $n \ge 1$ (a tree with at most one vertex of degree at least $3$, including paths and $K_1$), every vertex-weight function $w : V(T) \to \mathbb{Z}_{>0}$ with $W = \max_{v \in V(T)} w(v)$, and every integer $B \ge 1$ such that $n \le \operatorname{cap}_W(B)$, we have*
$$b_w(T) \le B.$$
*In particular, $b_w(T) \le \min\{B \ge 1 : \operatorname{cap}_{w_{\max}}(B) \ge n\} \le \lceil \sqrt{n w_{\max}} \rceil$, resolving the Section 5 Open Problem of Masinan, Ataiy, Mehrabiun, and Rahmani affirmatively.*

Note that for $W = 1$, $\operatorname{cap}_1(B) = B^2$, so Theorem 1 also recovers the unweighted spider theorem $b(T) \le \lceil \sqrt{n} \rceil$ of Bonato and Lidbetter (2019) via a self-contained four-line off-center shift in the unique $W = 1$ boundary case.

---

## 2. Capacity Formula and Monotonicity

**Lemma 1 (Closed Form and Quadratic Lower Bound).**
*For all integers $W \ge 1$ and $B \ge 0$, write $B = q W + r$ with $0 \le r < W$. Then*
$$\operatorname{cap}_W(B) = W q^2 + r(2q + 1) \quad \text{and} \quad W \cdot \operatorname{cap}_W(B) - B^2 = r(W - r) \ge 0.$$

*Proof.* Partitioning $\{0, \dots, B-1\}$ into $q$ full blocks of length $W$ (with values $1, 3, \dots, 2q - 1$, summing to $W q^2$) plus $r$ terms of value $2q + 1$ gives $\operatorname{cap}_W(B) = W q^2 + r(2q + 1)$. Multiplying by $W$ gives
$$W \cdot \operatorname{cap}_W(B) - B^2 = W^2 q^2 + 2 W q r + W r - (W^2 q^2 + 2 W q r + r^2) = r(W - r) \ge 0. \qquad \square$$

Consequently, $B = \lceil \sqrt{n W} \rceil$ satisfies $B^2 \ge n W$, so $\operatorname{cap}_W(B) \ge n$.

**Lemma 2 (Weight Monotonicity).**
*If $w(v) \le W$ for all $v \in V(T)$, then $d_w(u, v) \le W \cdot \operatorname{dist}_T(u, v)$ for all $u, v \in V(T)$. Hence $b_w(T) \le b_W(T)$, where $b_W(T)$ is the burning number under uniform weight $W$.*

*Proof.* The unique path from $u$ to $v$ in the tree $T$ has $\operatorname{dist}_T(u, v)$ vertices excluding $v$, each of weight at most $W$. $\square$

---

## 3. Single-Active-Layer Lemma

Fix $W \ge 1$, $M \ge 1$, and write $M = W R + s$ with $R = \lfloor M/W \rfloor$ and $0 \le s < W$. For $0 \le i < M$, the $(i+1)$-st remaining ball has radius $\lfloor (M - 1 - i)/W \rfloor$ and path capacity
$$c_i = 2\left\lfloor \frac{M - 1 - i}{W} \right\rfloor + 1.$$
For each integer height $h \ge 2$, define the capacity threshold
$$u_h := M - W \lfloor h/2 \rfloor.$$
Observe that for every $0 \le i < M$ and $h \ge 2$,
$$c_i < h \iff \left\lfloor \frac{M - 1 - i}{W} \right\rfloor < \left\lfloor \frac{h}{2} \right\rfloor \iff M - 1 - i < W \lfloor h/2 \rfloor \iff u_h \le i.$$

Now let $a_0 \ge a_1 \ge \dots \ge a_{t-1} \ge 1$ be a non-increasing sequence of integers with $t \le M$, $a_i \le R$, and
$$\sum_{i=0}^{t-1} a_i + t R \le \operatorname{cap}_W(M) + 2R.$$
Let $d := M - t \ge 0$, and for $h \in \{2, \dots, R\}$ let $w_h := |\{i : a_i \ge h\}|$ be the $h$-th Young-diagram layer width. Since $a$ is non-increasing and every $a_i \le R$:
1. $t \ge w_2 \ge w_3 \ge \dots \ge w_R \ge 0$, so $(h - 1) w_h \le \sum_{j=2}^h w_j \le \sum_{j=2}^R w_j = \sum_{i=0}^{t-1} (a_i - 1)$.
2. Substituting $t = M - d = W R + s - d$ and $\operatorname{cap}_W(M) = W R^2 + s(2R + 1)$ into $\sum_{j=2}^R w_j + t(R + 1) \le \operatorname{cap}_W(M) + 2R$ yields the exact budget bound
$$\sum_{j=2}^R w_j \le B_0 := d(R + 1) + (s + 2 - W) R.$$
3. Double-counting pairs $(i, h)$ with $c_i < h \le a_i$ (using $c_i < h \iff u_h \le i$ and monotonicity of $a$) gives the exact **Young-diagram transpose identity**:
$$D := \sum_{i=0}^{t-1} \max(0, a_i - c_i) = \sum_{h=2}^R \max(0, w_h - u_h).$$

**Lemma 3 (Single-Active-Layer Uniqueness, all $W \ge 1$).**
*Set $q_0 := \lfloor d/W \rfloor + 1$. Then for every $h \in \{2, \dots, R\}$ with $h \ne 2 q_0$, we have $w_h \le u_h$.*

*Proof.*
- If $h < 2 q_0$, then $\lfloor h/2 \rfloor \le q_0 - 1 = \lfloor d/W \rfloor$, so $W \lfloor h/2 \rfloor \le d$, whence $u_h = M - W \lfloor h/2 \rfloor \ge M - d = t \ge w_h$.
- If $h \ge 2 q_0 + 1$, let $q = \lfloor h/2 \rfloor \ge q_0$. We show $(h - 1)(u_h + 1) > B_0$, which forces $w_h \le u_h$ since $(h - 1) w_h \le B_0$. Using $d \le W q_0 - 1$ gives
  $$B_0 \le (W q_0 - 1)(R + 1) + (s + 2 - W)R = W(q_0 - 1)R + (s + 1)R + W q_0 - 1.$$
  - *Subcase $h = 2q + 1$ (odd):* Here $h - 1 = 2q$ and $R \ge 2q + 1$. Using $s + 1 \le W$ on the negative term $(s + 1)(2q - R) \ge W(2q - R)$,
    $$\begin{aligned}
    (h - 1)(u_h + 1) - B_0
    &\ge 2q\bigl(W(R - q) + s + 1\bigr) - \bigl(W(q_0 - 1)R + (s + 1)R + W q_0 - 1\bigr) \\
    &\ge W\bigl((2q - q_0)R - 2q^2 + 2q - q_0\bigr) + 1 \\
    &\ge W\bigl((2q - q_0)(2q + 1) - 2q^2 + 2q - q_0\bigr) + 1 \\
    &= W\bigl(2q(q - q_0) + 4q - 2q_0\bigr) + 1 \ge 2W + 1 > 0.
    \end{aligned}$$
  - *Subcase $h = 2q$ (even):* Here $q \ge q_0 + 1 \ge 2$, $h - 1 = 2q - 1$, and $R \ge 2q$. Using $(s + 1)(2q - 1 - R) \ge W(2q - 1 - R)$,
    $$\begin{aligned}
    (h - 1)(u_h + 1) - B_0
    &\ge (2q - 1)\bigl(W(R - q) + s + 1\bigr) - \bigl(W(q_0 - 1)R + (s + 1)R + W q_0 - 1\bigr) \\
    &\ge W\bigl((2q - q_0 - 1)R - 2q^2 + 3q - q_0 - 1\bigr) + 1 \\
    &\ge W\bigl((2q - q_0 - 1)(2q) - 2q^2 + 3q - q_0 - 1\bigr) + 1 \\
    &= W\bigl((2q + 1)(q - q_0) - 1\bigr) + 1 \ge 2qW + 1 > 0. \qquad \square
    \end{aligned}$$

**Lemma 4 (Deficit Bound).**
*In the above setting, $D \le d = M - t$ holds in all cases except possibly when $W = 1$, $t = M = R \ge 2$, and $a_0 = a_1 = \dots = a_{R-1} = 2$.*

*Proof.* By Lemma 3, $D = \max(0, w_{2 q_0} - u_{2 q_0})$ if $2 q_0 \le R$, and $D = 0 \le d$ otherwise. Assume $2 q_0 \le R$.
- *Case 1: $d \ge W$.* Then $W q_0 = W(\lfloor d/W \rfloor + 1) \le d + W$, so using $w_{2 q_0} \le t = M - d$,
  $$w_{2 q_0} - u_{2 q_0} \le (M - d) - (M - W q_0) = W q_0 - d \le W \le d.$$
- *Case 2: $d < W$ and $2d \ge W$.* Here $q_0 = 1$, so $w_2 - u_2 \le (M - d) - (M - W) = W - d \le d$.
- *Case 3: $2d < W$ and $W \ge 2$.* Here $q_0 = 1$, $h = 2$, $R \ge 2$, and $w_2 \le B_0$. Since $d \le (W - 1)/2$ and $s \le W - 1$, we have $d + s + 2 - 2W \le (1 - W)/2 < 0$, so
  $$\begin{aligned}
  w_2 - u_2 - d &\le B_0 - (W R + s - W) - d \\
  &= (d + s + 2 - 2W) R + (W - s) \\
  &\le 2(d + s + 2 - 2W) + (W - s) \\
  &= 2d + s + 4 - 3W \le (W - 1) + (W - 1) + 4 - 3W = 2 - W \le 0.
  \end{aligned}$$
- *Case 4: $W = 1$ and $d = 0$.* Here $s = 0$, $M = t = R \ge 2$, $q_0 = 1$, $u_2 = R - 1$, and $B_0 = R$. Unless $a_0 = \dots = a_{R-1} = 2$, some $a_i \ne 2$: if $a_i = 1$, then $w_2 \le t - 1 = R - 1 = u_2$; if $a_i \ge 3$, then $w_3 \ge 1$ and $w_2 + w_3 \le B_0 = R$, again giving $w_2 \le R - 1 = u_2$. In both cases $D = 0 = d$. $\square$

---

## 4. Proof of Theorem 1 by Induction on $B$

By Lemma 2, it suffices to prove $b_W(T) \le B$ for uniform weight $W \ge 1$ whenever $n = 1 + \sum_{j=1}^k \ell_j \le \operatorname{cap}_W(B)$. We induct on $B \ge 1$.

- **Base Case $B = 1$:** $\operatorname{cap}_W(1) = 1$, so $n = 1$ ($T = K_1$) and burning the center finishes in $1$ round.
- **Inductive Step $B = M + 1 \ge 2$:** Let $R = \lfloor M/W \rfloor$ and $s = M \bmod W$.
  - **Subcase 0 ($R = 0$):** Then $M < W$, so $\operatorname{cap}_W(B) = B \ge n$. Place one source directly on each vertex of $T$ (padding with the center if $n < B$).
  - **Subcase 1 (Peeling — some leg has $\ell_j \ge 2R + 1$):** Place the round-$1$ source (radius $R$) on leg $j$ at position $\ell_j - R$ (distance $R$ from its leaf). This covers the last $2R + 1$ vertices of leg $j$. Deleting them leaves a spider $T'$ of order $n - (2R + 1) \le \operatorname{cap}_W(B) - (2R + 1) = \operatorname{cap}_W(M)$, which is burned in $M$ rounds by the induction hypothesis.
  - **Subcase 2 (All legs have $\ell_j \le 2R$):** Let the legs of length $> R$ have remaining lengths $a_i = \ell_{j_i} - R \in \{1, \dots, R\}$, sorted $a_0 \ge a_1 \ge \dots \ge a_{t-1} \ge 1$. Since $1 + t(R + 1) \le n \le \operatorname{cap}_W(B)$ and
    $$(M + 1)(R + 1) - (\operatorname{cap}_W(B) - 1) = (W - 1 - s)R + 1 \ge 1,$$
    we have $t(R + 1) < (M + 1)(R + 1)$, so $t \le M$. Moreover, $1 + tR + \sum_{i=0}^{t-1} a_i \le n \le \operatorname{cap}_W(M) + 2R + 1$, giving $\sum_{i=0}^{t-1} a_i + tR \le \operatorname{cap}_W(M) + 2R$.
    - **Subcase 2a (Unique $W = 1$ exception: $W = 1$, $t = M = R \ge 2$, $a_0 = \dots = a_{R-1} = 2$):** Then $1 + R(R+2) = (R+1)^2 = \operatorname{cap}_1(R+1)$, so $T$ has exactly $R$ legs of length $R + 2$ and no other legs. Place the round-$1$ source (radius $R$) at position $1$ on leg $j_0$: it covers the center, positions $1, \dots, R+1$ on leg $j_0$ (leaving only the leaf at position $R + 2$), and positions $1, \dots, R - 1$ on every other leg $j_i$ ($1 \le i \le R - 1$, leaving $3$ vertices $R, R+1, R+2$ on each). Place sources $2, \dots, R$ (radii $R - 1, \dots, 1 \ge 1$, capacities $\ge 3$) at position $R + 1$ on legs $j_1, \dots, j_{R-1}$, and place source $R + 1$ (radius $0$) at the leaf $(j_0, R + 2)$. Every vertex is covered.
    - **Subcase 2b (General Case):** Place the round-$1$ source (radius $R$) at the center $c$, covering $c$ and positions $1, \dots, \min(R, \ell_j)$ on every leg. For each $i \in \{0, \dots, t-1\}$, assign source $i + 2$ (radius $r_i = \lfloor (M - 1 - i)/W \rfloor$, capacity $c_i = 2r_i + 1$) to leg $j_i$ at position $R + 1 + \min(r_i, a_i - 1)$, covering positions $R + 1, \dots, R + \min(c_i, a_i)$. The total number of remaining uncovered vertices across all legs is $D = \sum_{i=0}^{t-1} \max(0, a_i - c_i)$. By Lemma 4, $D \le M - t$, so placing the remaining $M - t$ sources directly on the $D$ uncovered vertices (padding with $c$ if $D < M - t$) covers every vertex of $T$. $\square$
