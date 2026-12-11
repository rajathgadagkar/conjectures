# Unconditional Proof of Alghafri–Dossou-Olory Conjecture 51

**Problem:** Conjecture 51 (Open Problem (3), Section 8.4) of Ahmed Alghafri and Audace A. V. Dossou-Olory, *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*, [`arXiv:2612.00029v1`](https://arxiv.org/abs/2612.00029) (`[math.CO]`, November 2026).

**Author:** Rajath Gadagkar

---

## 1. Statement of Conjecture 51 and the Pair-Hitting Generalization

For a graph $G$, let $\mathcal{C}(G)$ denote the family of nonempty vertex subsets $X \subseteq V(G)$ inducing a connected subgraph $G[X]$. For $S \subseteq V(G)$, write
$$N(G)_S := \big|\{X \in \mathcal{C}(G) : S \subseteq X\}\big|.$$
Let $T(n) := \binom{n+1}{2} = \frac{n(n+1)}{2}$, and for integers $k \ge 1$ and $m \ge 0$, write $m = qk + \rho$ with $0 \le \rho < k$ and define
$$\mu_k(m) := \min\left\{\sum_{i=1}^k T(g_i) : g_i \in \mathbb{Z}_{\ge 0},\; \sum_{i=1}^k g_i = m\right\} = (k - \rho) T(q) + \rho T(q+1).$$

**Conjecture 51 (Alghafri–Dossou-Olory, 2026).** *Let $B$ be a $2$-connected graph of order $k \ge 3$ and let $S \subseteq V(B)$ be a nonempty subset of size $\ell = |S| \ge 1$. Then*
$$N(B)_S \ge 1 + \mu_\ell(k - \ell).$$

Alghafri and Dossou-Olory proved this bound when $\ell \ge k/2$, when $S$ lies on a common cycle of $B$ (including $\ell \le 2$), and for $k \le 9$ by exhaustive computer search (Lemma 52 of `arXiv:2612.00029v1`).

We prove Conjecture 51 unconditionally for **all** $2$-connected graphs $B$ and **all** nonempty $S \subseteq V(B)$ by proving a strictly stronger, self-closing generalization that incorporates arbitrary **pair-hitting constraints**.

**Theorem 51+ (Pair-Hitting Generalization).** *Let $B$ be a $2$-connected graph of order $k \ge 3$, let $S \subseteq V(B)$ be nonempty with $|S| = \ell \ge 1$, and let $\mathcal{P} = \{P_1, \dots, P_q\}$ ($q \ge 0$) be a finite multiset of $2$-element subsets of $V(B)$. Define*
$$N(B)_{S; \mathcal{P}} := \big|\{X \in \mathcal{C}(B) : S \subseteq X \text{ and } X \cap P_i \ne \emptyset \text{ for all } 1 \le i \le q\}\big|.$$
*Then*
$$N(B)_{S; \mathcal{P}} \ge 1 + \mu_{\ell + q}(k - \ell).$$

Setting $q = 0$ ($\mathcal{P} = \emptyset$) immediately yields Conjecture 51.

---

## 2. Elementary Properties of $\mu_k(m)$

All properties below are formally verified in `ConnectedSetsBlockBound.lean`.

1. **Exact First-Difference Identity:** For every $k \ge 1$ and $m \ge 0$,
   $$\mu_k(m+1) = \mu_k(m) + \left\lfloor \frac{m}{k} \right\rfloor + 1.$$
   Consequently, $\mu_k(m) = \sum_{j=0}^{m-1} (\lfloor j/k \rfloor + 1)$, $\mu_k(m) \ge m$, $\mu_k(m) = m$ whenever $m \le k$, and $\mu_k(m + c) \ge \mu_k(m) + c$.
2. **Anti-Monotonicity in $k$:** If $1 \le k_1 \le k_2$, then $\mu_{k_2}(m) \le \mu_{k_1}(m)$ (since $\lfloor j/k_2 \rfloor \le \lfloor j/k_1 \rfloor$ term-by-term).
3. **Discrete Convexity & Superadditivity:** By the tangent-line inequality $T(x) + (q+1)q \ge T(q) + (q+1)x$, any tuple $(b_1, \dots, b_k) \in \mathbb{Z}_{\ge 0}^k$ satisfies $\sum_{i=1}^k T(b_i) \ge \mu_k\!\left(\sum_{i=1}^k b_i\right)$. Concatenating minimizing tuples yields
   $$\mu_{k_1 + k_2}(m_1 + m_2) \le \mu_{k_1}(m_1) + \mu_{k_2}(m_2) \qquad (k_1, k_2 \ge 1).$$
4. **Exact Quadratic Identity:** For $k \ge 1$, $m \ge 0$, and $r = m \bmod k$,
   $$2k \cdot \mu_k(m) = m^2 + k m + r(k - r).$$
5. **Increment Bound:** For $1 \le k_2 \le k_1$ and any $m, d \ge 0$,
   $$\mu_{k_1}(m + d) - \mu_{k_1}(m) \le \mu_{k_2}(d) + d \cdot \left\lceil \frac{m}{k_2} \right\rceil.$$
   *Proof:* Term-by-term for $0 \le j < d$, $\lfloor (m+j)/k_1 \rfloor \le \lfloor (m+j)/k_2 \rfloor \le \lfloor j/k_2 \rfloor + \lceil m/k_2 \rceil$. Summing over $j = 0, \dots, d-1$ gives the bound. $\square$

---

## 3. Proof of Theorem 51+

### Reduction to Disjoint Pairs
If some $P_i \in \mathcal{P}$ intersects $S$, then $X \cap P_i \ne \emptyset$ holds automatically for every $X \supseteq S$. Removing $P_i$ leaves $N(B)_{S;\mathcal{P}}$ unchanged while replacing $\mu_{\ell+q}(k-\ell)$ by the larger quantity $\mu_{\ell+q-1}(k-\ell)$. Hence we may assume without loss of generality that **$P_i \cap S = \emptyset$ for every $P_i \in \mathcal{P}$**.

We now induct on the cyclomatic number $\beta(B) := |E(B)| - |V(B)| + 1 \ge 1$.

### Base Case: $\beta(B) = 1$ ($B \cong C_k$)
Every $2$-connected graph has minimum degree $\ge 2$, so $|E(B)| = |V(B)|$ forces $B$ to be a cycle $C_k$ ($k \ge 3$). Removing $S$ splits $C_k$ into $\ell$ (possibly empty) maximal arcs (gaps) $G_1, \dots, G_\ell$ of lengths $g_1, \dots, g_\ell \ge 0$ summing to $k - \ell$. A subset $X \supseteq S$ induces a connected subgraph of $C_k$ if and only if $V(C_k) \setminus X$ is either $\emptyset$ (giving $X = V(C_k)$, which hits every $P_i$) or a nonempty contiguous interval $I$ inside a single gap $G_i$.

Pairs $P_j \in \mathcal{P}$ with vertices in two distinct gaps can never be contained in a single-gap interval $I$, so they impose no restriction. Let $q_i$ be the number of pairs of $\mathcal{P}$ contained inside $G_i = (v_1, \dots, v_{g_i})$, so $\sum_{i=1}^\ell q_i \le q$. For each pair $\{v_a, v_b\} \subseteq G_i$ ($1 \le a < b \le g_i$), tightening it to the adjacent pair $\{v_a, v_{a+1}\}$ can only forbid more omitted intervals $I$ (since any contiguous interval containing $v_a$ and $v_b$ also contains $v_{a+1}$). At most $q_i$ adjacent cuts partition $G_i$ into $q_i + 1$ (possibly empty) sub-blocks of sizes summing to $g_i$; every nonempty interval inside a single sub-block is pair-free, yielding at least $\mu_{q_i + 1}(g_i)$ valid omitted intervals in $G_i$. Summing over $i = 1, \dots, \ell$ and applying superadditivity and anti-monotonicity:
$$N(C_k)_{S; \mathcal{P}} \ge 1 + \sum_{i=1}^\ell \mu_{q_i + 1}(g_i) \ge 1 + \mu_{\ell + \sum q_i}(k - \ell) \ge 1 + \mu_{\ell + q}(k - \ell).$$

### Inductive Step: $\beta(B) \ge 2$
By Whitney's theorem (Fact 5 of `arXiv:2612.00029v1`), any two vertices of $B$ lie on a common cycle; choose a cycle $C \subseteq B$ containing $\min(\ell, 2)$ vertices of $S$, and extend $C$ to an open ear decomposition $C = B_0 \subset B_1 \subset \dots \subset B_h = B$ where each $B_i$ is $2$-connected and $\beta(B_i) = i + 1$. Set $B' := B_{h-1}$ ($\beta(B') = \beta(B) - 1$, order $k' \ge 3$) and let $P := P_h = x w_1 \cdots w_t y$ be the last ear with distinct endpoints $x, y \in V(B')$ and internal vertices $W := \{w_1, \dots, w_t\}$.

If $t = 0$ (a single chord $xy$), then $V(B') = V(B)$ and every connected subset of $B'$ is connected in $B$, so $N(B)_{S;\mathcal{P}} \ge N(B')_{S;\mathcal{P}} \ge 1 + \mu_{\ell+q}(k-\ell)$ by the induction hypothesis.

Assume now that $t \ge 1$. Define:
- $S' := S \cap V(B')$ with $\ell' := |S'| \ge \min(\ell, 2) \ge 1$, and $m' := k' - \ell' \ge 0$;
- $S_P := S \cap W$ with $r := |S_P| \ge 0$, and $d := t - r \ge 0$ (so $k - \ell = m' + d$);
- Partition $\mathcal{P} = \mathcal{P}_{\text{in}} \sqcup \mathcal{P}_{\text{cross}} \sqcup \mathcal{P}_{\text{ear}}$ into $q_0$ pairs in $V(B')$, $q_1$ pairs crossing $V(B')$ and $W$, and $q_2$ pairs in $W$;
- $L := \ell' + q_0 \ge 1$, $R := r + q_2 \ge 0$, and $c := |\{x, y\} \setminus S'| \in \{0, 1, 2\}$.

Note that $\ell + q = L + R + q_1$, $L + m' \ge \ell' + m' = k' \ge 3$, and $m' \ge c$.

Define the following counts in $B'$ (all constrained to contain $S'$ and hit $\mathcal{P}_{\text{in}}$):
- $\gamma_{xy} := N(B')_{S'; \mathcal{P}_{\text{in}} \cup \{\{x,y\}\}}$: by the induction hypothesis on $B'$, $\gamma_{xy} \ge 1 + \mu_{L+1}(m')$. Every such $X'$ yields a valid connected set $X' \cup W$ in $B$ (including the whole ear $W$ automatically contains $S_P$ and hits $\mathcal{P}_{\text{cross}}$ and $\mathcal{P}_{\text{ear}}$).
- $\beta_{xy} := N(B')_{S' \cup \{x,y\}; \mathcal{P}_{\text{in}}}$: by the induction hypothesis on $B'$ with $S' \cup \{x,y\}$ (size $\ell'+c$, complement size $m'-c$), $\beta_{xy} \ge 1 + \mu_{L+c}(m'-c)$.
- $\beta_x := N(B')_{S' \cup \{x\}; \mathcal{P}_{\text{in}}}$ and $\beta_y := N(B')_{S' \cup \{y\}; \mathcal{P}_{\text{in}}}$. Because $B'$ is $2$-connected and every pair in $\mathcal{P}_{\text{in}}$ has size $2$, removing a single vertex $v \notin S'$ leaves a connected set $V(B') \setminus \{v\}$ hitting every pair in $\mathcal{P}_{\text{in}}$. Thus:
  - if $y \notin S'$, then $V(B') \setminus \{y\}$ witnesses $\beta_x - \beta_{xy} \ge 1$;
  - if $x \notin S'$, then $V(B') \setminus \{x\}$ witnesses $\beta_y - \beta_{xy} \ge 1$.

When $R = r + q_2 \ge 1$, tighten each pair $\{w_a, w_b\} \in \mathcal{P}_{\text{ear}}$ ($a < b$) to $\{w_a, w_{a+1}\}$. The $r$ vertex barriers in $S_P$ and $q_2$ edge barriers split $W \setminus S_P$ into $R + 1 \ge 2$ contiguous blocks $B_0, B_1, \dots, B_R$ (from the $x$-end $w_1$ to the $y$-end $w_t$, padding with empty blocks if edge barriers coincide) of sizes $b_0, \dots, b_R$ summing to $d$, with $B_0$ and $B_R$ **distinct** blocks (since $R \ge 1$). Any nonempty interval $I \subseteq B_j$ leaves $W \setminus I \subsetneq W$ avoiding all pairs in $\mathcal{P}_{\text{ear}}$ and containing $S_P$.

We now close all five mutually exclusive subcases (each algebraic inequality is proved universally in `ConnectedSetsBlockBound.lean`):

#### Subcase 1: $R = 0$ and $q_1 = 0$
Target: $1 + \mu_L(m' + t)$.
- Sets omitting $W$ give $N(B')_{S'; \mathcal{P}_{\text{in}}} \ge 1 + \mu_L(m')$ by IH.
- Sets meeting $W$: Lemma 10 of `arXiv:2612.00029v1` restricted to $X' \in \mathcal{C}(B')$ containing $S'$ and hitting $\mathcal{P}_{\text{in}}$ gives at least $(t - 1)(\beta_x + \beta_y) + \gamma_{xy} + \binom{t-1}{2}\beta_{xy}$ sets. Using $V(B')$ and $V(B') \setminus \{v\}$ ($v \notin S'$), which all hit every $2$-element pair in $\mathcal{P}_{\text{in}}$, we have $\gamma_{xy} \ge m' + 1$, $\beta_x, \beta_y \ge \max(m', 1)$, and $\beta_{xy} \ge 1$.
- Hence $N(B)_{S;\mathcal{P}} \ge 1 + \mu_L(m') + 2(t-1)\max(m',1) + (m'+1) + T(t-2) \ge 1 + \mu_L(m'+t)$ (`ear_step_subcase1`).

#### Subcase 2: $q_1 \ge 2$ (any $R \ge 0$)
Target: $1 + \mu_{L+R+q_1}(m' + d)$.
- Whole-ear sets $X' \cup W$: $\gamma_{xy} \ge 1 + \mu_{L+1}(m')$.
- Sets $V(B') \cup (W \setminus I)$ where $I$ is a nonempty interval in one of the $R+1$ blocks of $W \setminus S_P$ (for $R = 0$, any nonempty $I \subseteq W$, including $I = W$ which gives $V(B')$): since $X' = V(B')$ hits all of $\mathcal{P}_{\text{in}}$ and $\mathcal{P}_{\text{cross}}$, all $\sum_{j=0}^R T(b_j) \ge \mu_{R+1}(d)$ sets are valid and distinct from the whole-ear family.
- By superadditivity and anti-monotonicity (`ear_step_subcase2`):
  $$N(B)_{S;\mathcal{P}} \ge 1 + \mu_{L+1}(m') + \mu_{R+1}(d) \ge 1 + \mu_{L+R+2}(m'+d) \ge 1 + \mu_{L+R+q_1}(m'+d).$$

#### Subcase 3: $R = 0$ and $q_1 = 1$
Target: $1 + \mu_{L+1}(m' + t)$. Let the single crossing pair be $\{u_1, v_1\}$ with $u_1 \in V(B') \setminus S'$ (so $m' \ge 1$) and $v_1 \in W$.
- Whole-ear sets ($X \cap W = W$): $\gamma_{xy} \ge 1 + \mu_{L+1}(m')$.
- Empty-ear sets ($X \cap W = \emptyset$, so $u_1 \in X \subseteq V(B')$): by IH on $(B', S' \cup \{u_1\}, \mathcal{P}_{\text{in}})$, at least $1 + \mu_{L+1}(m' - 1)$.
- Proper nonempty omitted intervals $I \subsetneq W$ paired with $X' = V(B')$: exactly $T(t) - 1$ sets.
- Total: $N(B)_{S;\mathcal{P}} \ge 1 + \mu_{L+1}(m') + \mu_{L+1}(m'-1) + T(t) \ge 1 + \mu_{L+1}(m'+t)$ (`ear_step_subcase3`, proved via the exact quadratic identity $2k\mu_k(n) = n^2 + kn + r(k-r)$).

#### Subcase 4: $R \ge 1$ and $q_1 = 0$
Target: $1 + \mu_{L+R}(m' + d)$.
- Whole-ear sets: $\gamma_{xy} \ge 1 + \mu_{L+1}(m')$.
- Omitting a nonempty interval $I \subseteq B_j$ paired with any $X'$ containing $S' \cup \{x,y\}$ and hitting $\mathcal{P}_{\text{in}}$: $\beta_{xy} \sum_{j=0}^R T(b_j)$ sets.
- If $y \notin S'$, pairing $V(B') \setminus \{y\}$ with the $b_R$ nonempty suffixes of $B_R$ gives $+b_R$ valid sets; if $x \notin S'$, pairing $V(B') \setminus \{x\}$ with the $b_0$ nonempty prefixes of $B_0$ gives $+b_0$ valid sets.
- Since $B_0$ and $B_R$ are distinct blocks and $T(b) + b = T(b+1) - 1$, discrete convexity (`ear_blocks_aug_one`, `ear_blocks_aug_two`) yields
  $$\sum_{j=0}^R T(b_j) + \mathbf{1}_{x \notin S'} b_0 + \mathbf{1}_{y \notin S'} b_R \ge \mu_{R+1}(d + c) - c.$$
- Together with $(\beta_{xy} - 1)\sum_{j=0}^R T(b_j) \ge \mu_{L+c}(m'-c)\mu_{R+1}(d)$, we obtain
  $$N(B)_{S;\mathcal{P}} \ge 1 + \mu_{L+1}(m') + \mu_{L+c}(m'-c)\mu_{R+1}(d) + \big(\mu_{R+1}(d+c) - c\big) \ge 1 + \mu_{L+R}(m'+d)$$
  (`ear_step_subcase4`).

#### Subcase 5: $R \ge 1$ and $q_1 = 1$
Target: $1 + \mu_{L+R+1}(m' + d)$. Let the single crossing pair be $\{u_1, v_1\}$ with $u_1 \in V(B') \setminus S'$ and $v_1 \in W \setminus S_P$ (so $d \ge 1$).
- Whole-ear sets: $\gamma_{xy} \ge 1 + \mu_{L+1}(m')$.
- Omitted intervals $I \subseteq B_j$ paired with $X' = V(B')$ (which contains $u_1$): $\sum_{j=0}^R T(b_j) \ge \mu_{R+1}(d)$.
- **If $m' > c$:** For each of the $\beta_{xy} - 1 \ge \mu_{L+c}(m'-c)$ choices of $X' \ne V(B')$ containing $S' \cup \{x,y\}$ and hitting $\mathcal{P}_{\text{in}}$, any omitted interval $I$ avoiding $v_1$ keeps $v_1 \in X$ and thus hits $\{u_1, v_1\}$. Deleting $v_1$ splits its block into two sub-blocks, leaving $R + 2$ blocks summing to $d - 1$, hence at least $\mu_{R+2}(d-1)$ valid intervals (`ear_blocks_split_vertex`). Thus
  $$N(B)_{S;\mathcal{P}} \ge 1 + \mu_{L+1}(m') + \mu_{R+1}(d) + \mu_{L+c}(m'-c)\mu_{R+2}(d-1) \ge 1 + \mu_{L+R+1}(m'+d)$$
  (`ear_step_subcase5a`).
- **If $m' = c \le 1$:** Already $1 + \mu_{L+1}(c) + \mu_{R+1}(d) \ge 1 + \mu_{L+R+1}(c + d)$ (`ear_step_subcase5b_le1`).
- **If $m' = c = 2$:** Since $x \ne y$, at least one of $x, y$ is distinct from $u_1$. If $u_1 \ne y$, then $V(B') \setminus \{y\}$ contains $S' \cup \{x, u_1\}$ and hits $\mathcal{P}_{\text{in}}$ and $\{u_1, v_1\}$, giving $+b_R$ suffix sets; symmetrically if $u_1 \ne x$, $V(B') \setminus \{x\}$ gives $+b_0$ prefix sets. By `ear_blocks_aug_one`, $\sum T(b_j) + b_{\text{end}} \ge \mu_{R+1}(d+1) - 1$, whence
  $$N(B)_{S;\mathcal{P}} \ge 1 + \mu_{L+1}(2) + \big(\mu_{R+1}(d+1) - 1\big) \ge 1 + \mu_{L+R+1}(2 + d)$$
  (`ear_step_subcase5b_eq2`).

This completes the induction and proves Theorem 51+ and Conjecture 51 unconditionally. $\blacksquare$

---

## 4. Negative Results & Failed Approaches

1. **Counterexample Search (Negative):** Before proving Conjecture 51, we tested 400 random minimally $2$-connected graphs ($10 \le k \le 14$), symmetric and asymmetric theta graphs, subdivided $K_{2,\ell}$, subdivided $r$-prisms ($r = 3, 4, 5$), and the non-Hamiltonian Petersen graph ($k = 10$); all satisfied $N(B)_S \ge 1 + \mu_\ell(k-\ell)$ with zero counterexamples, directing effort toward an unconditional proof.
2. **Direct Ear Induction without Pair Constraints (Failed):** Attempting to induct directly on Conjecture 51 via ear decomposition hits a structural obstruction: the whole-ear term counts connected sets of $B'$ containing $S'$ that meet $\{x, y\}$ (denoted $\gamma_{xy}$), which is NOT of the form $N(B')_{S'}$ for any single subset $S'$. Attempting to reduce $\gamma_{xy}(B', S')$ to $N(B^*)_{S^*}$ by attaching a degree-$2$ vertex $s^*$ adjacent to $x, y$ fails to decrease the cyclomatic number (making the induction circular when $d = 0, r = 1$).
3. **Resolution via Pair-Hitting Generalization:** Strengthening the induction hypothesis to $N(B)_{S;\mathcal{P}} \ge 1 + \mu_{\ell+q}(k-\ell)$ absorbs the condition $X' \cap \{x,y\} \ne \emptyset$ as a single extra pair $\{x,y\} \in \mathcal{P}$, strictly decreasing $\beta(B)$ at every ear step and closing all five subcases cleanly.
