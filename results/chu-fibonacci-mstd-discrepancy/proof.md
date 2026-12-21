# Resolution of Chu's Questions 3.3 and 3.4 (Asymptotics) on MSTD Sets and Fibonacci Numbers

**Author:** Rajath Gadagkar  
**Source Preprint:** Hùng Việt Chu, *When Undergraduates Become Discoverers: Finite Reduction, MSTD Sets, and Fibonacci Numbers*, [arXiv:2612.25432v1](https://arxiv.org/abs/2612.25432) [math.NT], December 15, 2026.

---

## 1. Problem Statement & Main Results

Let $\mathcal{F} = \{0, 1, 2, 3, 5, 8, \dots\}$ be the set of Fibonacci numbers ($F_0 = 0, F_1 = 1, F_{n+2} = F_{n+1} + F_n$), and write $f_i = F_{i+1}$ for $i \ge 1$ ($f_1 = 1, f_2 = 2, f_3 = 3, \dots$). A finite nonempty set $A \subset \mathbb{Z}$ is **MSTD** (*more sums than differences*, or *sum-dominant*) if $|A + A| > |A - A|$.

In Theorem 1.4 of `arXiv:2612.25432v1`, Chu proved that for every sequence $(A_n)$ of MSTD sets with $|A_n| \to \infty$,
$$\liminf_{n \to \infty} \frac{|A_n \setminus \mathcal{F}|}{|A_n|} \ge 1 - \alpha_0 = 0.4030317168\ldots,$$
where $\alpha_0 = 0.5969682832\ldots$ is the unique root in $(0, 1)$ of $\alpha^2(2 - \alpha) = \frac{1}{2}$. In Section 3, Chu posed two open questions:

- **Question 3.3:** Determine $\beta(\mathcal{F}) := \inf_{(A_n)} \liminf_{n \to \infty} \frac{|A_n \setminus \mathcal{F}|}{|A_n|}$ over all sequences of MSTD sets with $|A_n| \to \infty$. *Is $\beta(\mathcal{F}) = 1 - \alpha_0$?*
- **Question 3.4:** What is the largest possible number of Fibonacci numbers in an MSTD set containing exactly three wildcards? More generally, for each integer $r \ge 3$, determine $M(r) := \max \{ |A \cap \mathcal{F}| : A \text{ is MSTD and } |A \setminus \mathcal{F}| = r \}$, whenever the collection of such sets is nonempty. *How does $M(r)$ grow as $r \to \infty$?*

We resolve **Question 3.3 in the negative** and establish the **exact asymptotic growth order of $M(r)$ in Question 3.4** (noting that the exact finite value $M(3)$ remains open):

1. **Theorem 1 (Negative Answer to Question 3.3):** Let $\alpha_1 = 0.5790747159\ldots$ be the unique root in $(0, 1)$ of
   $$\alpha^2(13 - 7\alpha) = 3.$$
   Then
   $$\beta(\mathcal{F}) \ge 1 - \alpha_1 = 0.4209252841\ldots > 0.4030317168\ldots = 1 - \alpha_0.$$
   In particular, $\beta(\mathcal{F}) \neq 1 - \alpha_0$ (with strict rational separation $\alpha_1 < 0.58 < 0.59 < \alpha_0$).

2. **Theorem 2 (Asymptotic Growth in Question 3.4):** As $r \to \infty$, $M(r) = \Theta(r)$. Specifically:
   - **Asymptotic & non-asymptotic upper bounds:**
     $$\limsup_{r \to \infty} \frac{M(r)}{r} \le \frac{\alpha_1}{1 - \alpha_1} = 1.3757185364\ldots$$
     (tightening Chu's $\frac{\alpha_0}{1 - \alpha_0} = 1.4811943041\ldots$), and unconditionally $M(r) \le 3r + 10$ for every $r \ge 3$ ($|A \cap (\mathcal{F} \setminus \{0\})| \le 3r + 6$ when $0 \notin A$).
   - **Explicit linear lower bound:** For every integer $r \ge 10^{10} \cdot 8^{18}$, $M(r) \ge \lfloor r / 10^{10} \rfloor$, and asymptotically
     $$\liminf_{r \to \infty} \frac{M(r)}{r} \ge \sqrt{1 + \frac{26^{18} - 2 \cdot 25^{18}}{2 \cdot 8^{36}}} - 1 \approx 2.894 \times 10^{-10}.$$

---

## 2. Proof of Theorem 1 (Negative Answer to Question 3.3)

### Lemma A (Positive Fibonacci Sum-Summand Multiplicity $\le 3$)

*For every integer $s$, there are at most $3$ distinct elements $a \in \mathcal{F} \setminus \{0\}$ such that $s - a \in \mathcal{F} \setminus \{0\}$.*

**Proof.** Suppose $f_i + f_j = f_k + f_\ell$ with $1 \le i \le j$, $1 \le k \le \ell$, and $j < \ell$.
- If $i < j$, then $i \le j - 1$, so $f_i + f_j \le f_{j-1} + f_j = f_{j+1} \le f_\ell < f_k + f_\ell$ (since $f_k \ge 1$), a contradiction. Hence $i = j$.
- If $\ell \ge j + 2$, then $f_\ell \ge f_{j+2} = f_{j+1} + f_j > 2 f_j = f_i + f_j$, a contradiction. Hence $\ell = j + 1$.

Thus, across all ordered pairs $(u, v)$ with $1 \le u \le v$ and $f_u + f_v = s$, there are at most two distinct values of $v$:
- If all pairs share the same larger index $v$, then $f_u = s - f_v$ is unique, so there is at most $1$ unordered pair $\{f_u, f_v\}$, contributing at most $2$ distinct summands.
- If two pairs have distinct larger indices $v_1 < v_2$, then $v_2 = v_1 + 1$, the pair with larger index $v_1$ must be the double $(v_1, v_1)$ (contributing $1$ summand $f_{v_1}$), and the pair with larger index $v_2$ is uniquely determined as $(u_2, v_1 + 1)$ (contributing at most $2$ summands $f_{u_2}, f_{v_1+1}$).

In every case, at most $1 + 2 = 3$ distinct summands $a \in \mathcal{F} \setminus \{0\}$ satisfy $s - a \in \mathcal{F} \setminus \{0\}$. (This bound is tight: $4 = 2+2 = 1+3$, $6 = 3+3 = 1+5$, $10 = 5+5 = 2+8$, etc.) $\square$

### Lemma B (Symmetry-Collision Trade-Off)

*Let $B, W \subset \mathbb{Z}$ be finite disjoint sets such that every integer $s$ has at most $c \ge 1$ elements $a \in B$ with $s - a \in B$. Set $A = B \cup W$, $k = |A|$, $U = (W - B) \setminus (B - B)$, and $Q = \{\{x, y\} \subseteq W : x + y \in B + B\}$ (unordered pairs, allowing $x = y$). If $A$ is MSTD, then*
$$2c |B - B| + (2c + 1)|U| + 2c \le 2c \binom{k + 1}{2}.$$
*In particular, for $B \subseteq \mathcal{F} \setminus \{0\}$ ($c = 3$),*
$$6 |B - B| + 7 |U| + 6 \le 6 \binom{k + 1}{2}.$$

**Proof.** We establish four elementary inequalities:
1. **Sumset collision:** Every unordered pair $\{x, y\} \in Q$ produces a sum $x + y \in B + B$ that is already achieved by an unordered pair in $B$ (which lies outside $Q$ since $B \cap W = \emptyset$). Deleting $Q$ from the $\binom{k+1}{2}$ unordered pairs of $A$ still covers all of $A + A$, so
   $$|A + A| + |Q| \le \binom{k + 1}{2}.$$
2. **Symmetry-collision bound:** Let $U_{\mathrm{sym}} = U \cap (-U)$. For each $d \in U_{\mathrm{sym}}$, both $d \in W - B$ and $-d \in W - B$, so we may write $d = x - a$ and $-d = y - b$ with $x, y \in W$ and $a, b \in B$. Adding gives $x + y = a + b \in B + B$, so $\{x, y\} \in Q$. For a fixed $\{x, y\} \in Q$, setting $s = x + y$, there are at most $c$ choices for $a \in B$ with $s - a \in B$, and at most $2$ choices for $x \in \{x, y\}$, determining $d = x - a$ in at most $2c$ ways. Hence
   $$|U \cap (-U)| \le 2c |Q|.$$
3. **First difference bound:** Since $B - B$ and $U$ are disjoint subsets of $A - A$,
   $$|B - B| + |U| \le |A - A|.$$
4. **Second difference bound:** Because $B - B$ is symmetric ($-(B - B) = B - B$), both $U$ and $-U$ are disjoint from $B - B$ and contained in $A - A$. Since $|U \cup (-U)| = 2|U| - |U \cap (-U)|$,
   $$|B - B| + 2|U| \le |A - A| + |U \cap (-U)|.$$

Because $A$ is MSTD, $|A - A| + 1 \le |A + A|$, so $|A - A| + 1 + |Q| \le \binom{k+1}{2}$. Taking $(2c - 1)$ times inequality (3) plus $1$ times inequality (4) gives
$$2c |B - B| + (2c + 1)|U| \le 2c |A - A| + |U \cap (-U)| \le 2c |A - A| + 2c |Q| \le 2c \left(\binom{k + 1}{2} - 1\right).$$
Rearranging yields $2c |B - B| + (2c + 1)|U| + 2c \le 2c \binom{k + 1}{2}$. Setting $c = 3$ via Lemma A gives $6|B - B| + 7|U| + 6 \le 6\binom{k+1}{2}$. $\square$

### Completion of Theorem 1

Let $(A_n)$ be any sequence of MSTD sets with $k_n = |A_n| \to \infty$, and pass to a subsequence so that $\alpha := \lim_{n \to \infty} |A_n \cap \mathcal{F}| / k_n$ exists. Let $B_n = (A_n \cap \mathcal{F}) \setminus \{0\}$ and $W_n = A_n \setminus B_n$ (so $|B_n| = |A_n \cap \mathcal{F}| - O(1) = (\alpha + o(1)) k_n$ and $|W_n| = (1 - \alpha + o(1)) k_n$).

By Chu's Proposition 2.1 and Theorem 1.4 (`arXiv:2612.25432v1`), we have $|B_n - B_n| \ge |B_n|^2 - 3|B_n| + 3 = (\alpha^2 + o(1)) k_n^2$, and the cross-differences $U_n = (W_n - B_n) \setminus (B_n - B_n)$ satisfy
$$\liminf_{n \to \infty} \frac{|U_n|}{k_n^2} \ge (1 - \alpha)\alpha^2.$$
(Indeed, Chu's proof of Theorem 1.4 bounds $|A_n - A_n| \ge |B_n - B_n| + |U_n|$ and shows that for each $w \in W_n$, almost all differences $w - b$ ($b \in B_n$) lie outside $B_n - B_n$ and have bounded overlap across $w \in W_n$, giving $|U_n| \ge (1 - \alpha)\alpha^2 k_n^2 - o(k_n^2)$.)

Dividing Lemma B ($6|B_n - B_n| + 7|U_n| + 6 \le 6\binom{k_n + 1}{2}$) by $k_n^2$ and taking $\liminf_{n \to \infty}$ yields
$$6\alpha^2 + 7(1 - \alpha)\alpha^2 \le 3 \iff \alpha^2(13 - 7\alpha) \le 3.$$
On $[0, 1]$, $g(\alpha) = \alpha^2(13 - 7\alpha)$ has derivative $g'(\alpha) = \alpha(26 - 21\alpha) > 0$ for $\alpha \in (0, 1)$, with $g(0) = 0$ and $g(1) = 6 > 3$, so $g(\alpha) = 3$ has a unique root $\alpha_1 = 0.5790747159\ldots \in (0, 1)$, and $\alpha \le \alpha_1$. Exact integer evaluation gives
$$g(58/100) = \frac{58^2(1300 - 7 \cdot 58)}{10^6} = \frac{3{,}007{,}416}{10^6} > 3, \qquad f_0(59/100) = \frac{59^2(200 - 59)}{10^6} = \frac{490{,}821}{10^6} < \frac{1}{2},$$
where $f_0(\alpha) = \alpha^2(2 - \alpha)$ is strictly increasing on $(0, 1)$. Thus $\alpha_1 < 0.58 < 0.59 < \alpha_0$, and
$$\beta(\mathcal{F}) \ge 1 - \alpha_1 = 0.4209252841\ldots > 0.4030317168\ldots = 1 - \alpha_0.$$
Hence $\beta(\mathcal{F}) \neq 1 - \alpha_0$, answering Question 3.3 in the negative. $\square$

---

## 3. Proof of Theorem 2 ($M(r) = \Theta(r)$ for Question 3.4)

### Upper Bounds

1. **Asymptotic upper bound:** If $(A_r)$ is a sequence of MSTD sets with $|A_r \setminus \mathcal{F}| = r$ and $|A_r \cap \mathcal{F}| = M(r)$, then $|A_r| = M(r) + r \to \infty$. By Theorem 1,
   $$\liminf_{r \to \infty} \frac{r}{M(r) + r} \ge 1 - \alpha_1 \implies \limsup_{r \to \infty} \frac{M(r)}{r} \le \frac{\alpha_1}{1 - \alpha_1} = 1.3757185364\ldots.$$
2. **Non-asymptotic linear upper bound:** For any MSTD set $A$ with $|A \cap \mathcal{F}| = m$ and $|A \setminus \mathcal{F}| = r$, let $B = (A \cap \mathcal{F}) \setminus \{0\}$ of size $m' \in \{m - 1, m\}$. Applying $|B - B| \ge m'^2 - 3m' + 3$ gives
   $$m^2 - 5m + 7 \le (m - 1)^2 - 3(m - 1) + 3 \le |B - B| \le |A - A| < |A + A| \le \frac{(m + r)(m + r + 1)}{2}$$
   (and $m^2 - 3m + 3$ when $0 \notin A$). Multiplying by $2$ yields $m^2 - (2r + 11)m + 14 < r^2 + r$. If $m \ge 3r + 11$, then $m(m - 2r - 11) \ge (3r + 11)r = 3r^2 + 11r > r^2 + r - 14$, a contradiction. Thus $M(r) \le 3r + 10$ unconditionally for every $r \ge 3$ (and $|A \cap (\mathcal{F} \setminus \{0\})| \le 3r + 6$ when $0 \notin A$).

### Explicit Linear Lower Bound

1. **Base-$M$ Tensor Product Lemma:** If $X, Y \subset \mathbb{Z}$ are finite sets with $X \subseteq [0, R]$ and $M > 2R$, then $X + M \cdot Y := \{x + My : x \in X, y \in Y\}$ satisfies
   $$|X + M \cdot Y| = |X| |Y|, \qquad |(X + M \cdot Y) + (X + M \cdot Y)| = |X + X| |Y + Y|, \qquad |(X + M \cdot Y) - (X + M \cdot Y)| = |X - X| |Y - Y|.$$
   *Proof:* For $s_1, s_2 \in X + X \subseteq [0, 2R]$ (or $d_1, d_2 \in X - X \subseteq [-R, R]$), $|s_1 - s_2| \le 2R < M$, so $s_1 + M t_1 = s_2 + M t_2$ forces $s_1 = s_2$ and $t_1 = t_2$. $\square$

2. **$18$-fold Tensor Power of Hegarty's Set:** Hegarty's MSTD set $H = \{0, 2, 3, 4, 7, 11, 12, 14\} \subseteq [0, 14]$ has $|H| = 8$, $|H + H| = 26$, $|H - H| = 25$. Iterating the Base-$29$ Tensor Product Lemma $k = 18$ times produces $H_0 = \bigoplus_{j=0}^{17} 29^j H \subseteq [0, (29^{18} - 1)/2]$ with
   $$h_0 = |H_0| = 8^{18} = 18{,}014{,}398{,}509{,}481{,}984,$$
   $$s_0 = |H_0 + H_0| = 26^{18} = 29{,}479{,}510{,}200{,}013{,}918{,}864{,}408{,}576,$$
   $$d_0 = |H_0 - H_0| = 25^{18} = 14{,}551{,}915{,}228{,}366{,}851{,}806{,}640{,}625.$$
   Because $(26/25)^{18} = 2.0258165\ldots > 2$ (and $k = 18$ is minimal since $(26/25)^{17} < 2$), we obtain a strictly positive doubling gap
   $$\delta_0 := s_0 - 2 d_0 = 375{,}679{,}743{,}280{,}215{,}251{,}127{,}326 > 0.$$

3. **Sidon Scaling:** Let $S_q = \{3^0, 3^1, \dots, 3^{q-1}\}$ ($q \ge 1$). Because $2 \cdot 3^{j-1} < 3^j$, every unordered pair in $S_q$ has a distinct sum, so $|S_q + S_q| = \frac{q(q+1)}{2}$, while $|S_q - S_q| \le q(q-1) + 1 = q^2 - q + 1$. Setting $M = 29^{18} > 2 \cdot \frac{29^{18} - 1}{2}$, the tensor product $W_q = H_0 + M \cdot S_q$ has $|W_q| = q h_0$ and
   $$2(|W_q + W_q| - |W_q - W_q|) \ge q(q+1) s_0 - 2(q^2 - q + 1) d_0 \ge q^2(s_0 - 2d_0) = \delta_0 q^2.$$

4. **Negative Shift, Padding, and Adjoining Fibonacci Numbers:** Given any $r \ge 10^{10} h_0$, write $r = q h_0 + \rho$ with $q = \lfloor r / h_0 \rfloor \ge 10^{10}$ and $0 \le \rho < h_0$, and set $m = \lfloor r / 10^{10} \rfloor$.
   - Translate $W_q$ by $-T$ ($T = \max(W_q) + 1$) into $W_q^{\mathrm{neg}} \subset \mathbb{Z}_{< 0}$, preserving $|W_q^{\mathrm{neg}} + W_q^{\mathrm{neg}}|$ and $|W_q^{\mathrm{neg}} - W_q^{\mathrm{neg}}|$.
   - Append $\rho$ distinct negative integers $P$ strictly below $\min(W_q^{\mathrm{neg}})$ so that $W = W_q^{\mathrm{neg}} \cup P \subset \mathbb{Z}_{< 0}$ has $|W| = r$ and $W \cap \mathcal{F} = \emptyset$.
   - Let $B = \{f_1, \dots, f_m\} \subset \mathcal{F} \setminus \{0\}$ and $A = W \cup B$. Then $|A \cap \mathcal{F}| = m$ and $|A \setminus \mathcal{F}| = r$.
   - Writing $A = W_q^{\mathrm{neg}} \cup (P \cup B)$ with $E = |P \cup B| = \rho + m$, adjoining $P \cup B$ cannot shrink the sumset ($|A + A| \ge |W_q + W_q|$) and increases the difference set by at most $E^2 + 2 q h_0 E$.
   - Since $K E \le 41 q h_0$ for $K = 20 \cdot 10^{10}$ and $(3362 + 164 K) h_0^2 < K^2 \delta_0$, we obtain
     $$2(E^2 + 2 q h_0 E) < \delta_0 q^2 \le 2(|W_q + W_q| - |W_q - W_q|),$$
     whence $|A - A| < |A + A|$ and $A$ is MSTD.

Therefore $M(r) \ge \lfloor r / 10^{10} \rfloor$ for all $r \ge 10^{10} \cdot 8^{18}$ (and letting $r \to \infty$ with $m = \lfloor c r \rfloor$ works for any $0 < c < \sqrt{1 + \delta_0 / (2 h_0^2)} - 1 \approx 2.894 \times 10^{-10}$). Combining upper and lower bounds establishes $M(r) = \Theta(r)$. $\square$
