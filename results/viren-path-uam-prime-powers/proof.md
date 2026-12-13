# Uniform Average Mixing on Paths $P_{p^k - 1}$ for All Odd Prime Powers $p^k$

**Author:** Rajath Gadagkar  
**Target Problem:** Shourya Viren, *Uniform Average Mixing on Paths: Computer-Assisted Certificates and Classification up to 63 Vertices*, [`arXiv:2612.12347`](https://arxiv.org/abs/2612.12347) (`[quant-ph]`, December 2026), Conjecture 1.5 (the infinite two-parameter family of all odd prime powers $q = p^k$, $p \ge 3$ prime, $k \ge 1$).

---

## Main Theorem

**Theorem 1 (Uniform Average Mixing for All Odd Prime Powers).**
*For every odd prime $p \ge 3$ and every integer $k \ge 1$, the path $P_{p^k - 1}$ admits uniform average mixing (UAM): there exists a finite-support probability measure $\mu = \sum_{j=1}^m p_j \delta_{t_j}$ on $\mathbb{R}$ (with $m \le |\mathcal{F}_{p^k}| + 1$, where $\mathcal{F}_{p^k}$ is the set of distinct positive Bohr frequencies of $P_{p^k-1}$), as well as a compactly supported $C^\infty$ probability density on $\mathbb{R}$, such that*
$$\int_{\mathbb{R}} M(t)\,d\mu(t) = \frac{1}{p^k - 1} J,$$
*where $M(t) = U(t) \circ \overline{U(t)}$ is the mixing matrix of the continuous-time quantum walk $U(t) = e^{itA}$ on $P_{p^k - 1}$ and $J$ is the all-ones matrix.*

This unconditionally resolves Conjecture 1.5 of Viren (`arXiv:2612.12347`) for the entire infinite two-parameter family of odd prime powers $q = p^k$ ($k = 1$ recovers Kang's prime case; $k \ge 2$ settles $q = 9, 25, 27, 49, 81, 121, 125, 169, 243, \dots$ analytically without computer assistance).

---

## Proof

Let $q = p^k$ ($p \ge 3$ prime, $k \ge 1$), $n = q - 1$, and $M = (q - 1)/2$.

### Step 1: Reduction to Target Coherences

The adjacency matrix $A$ of $P_n$ has eigenvalues $\theta_r = 2\cos(r\pi/q)$ and orthonormal eigenvectors
$$v_r(u) = \sqrt{\frac{2}{q}} \sin\!\left(\frac{r u \pi}{q}\right), \qquad 1 \le r, u \le n.$$
Its mixing matrix satisfies
$$M_{uw}(t) = |U_{uw}(t)|^2 = \sum_{r=1}^n v_r(u)^2 v_r(w)^2 + 2 \sum_{1 \le r < s \le n} v_r(u) v_r(w) v_s(u) v_s(w) \cos((\theta_r - \theta_s)t).$$

**Lemma 1 (Target Coherence Sufficiency).**
*If a probability measure $\mu$ on $\mathbb{R}$ satisfies*
$$\int_{\mathbb{R}} \cos((\theta_r - \theta_s)t)\,d\mu(t) = c_{rs} := \begin{cases} 0 & \text{if } s - r \text{ is odd}, \\ -\dfrac{1}{n} & \text{if } s - r \text{ is even}, \end{cases} \qquad (1 \le r < s \le n),$$
*then $\int_{\mathbb{R}} M(t)\,d\mu(t) = \frac{1}{n} J$.*

*Proof.* Set $A_+(u, w) = \sum_{r \text{ even}} v_r(u) v_r(w)$ and $A_-(u, w) = \sum_{r \text{ odd}} v_r(u) v_r(w)$. By orthonormality, $A_+ + A_- = \delta_{uw}$, and by path reversal $v_r(q - u) = (-1)^{r - 1} v_r(u)$, $A_- - A_+ = \delta_{u, q - w}$. Substituting $c_{rs}$ into $\int M_{uw}(t)\,d\mu(t)$ yields
$$\int_{\mathbb{R}} M_{uw}(t)\,d\mu(t) = \left(1 + \frac{1}{n}\right)\sum_{r=1}^n v_r(u)^2 v_r(w)^2 - \frac{1}{n}\left(A_+(u, w)^2 + A_-(u, w)^2\right).$$
Using $v_r(u)^2 = \frac{1}{q}(1 - \cos(2ru\pi/q))$ and orthogonality of cosines over $r \in \{0, \dots, q-1\}$,
$$\sum_{r=1}^n v_r(u)^2 v_r(w)^2 = \frac{1}{q}\left(1 + \frac{1}{2}(\delta_{uw} + \delta_{u, q-w})\right).$$
Since $q$ is odd, $u = w$ and $u = q - w$ never hold simultaneously.
- If $u \notin \{w, q - w\}$: $A_+ = A_- = 0$, giving $\frac{q}{n}\cdot\frac{1}{q} = \frac{1}{n}$.
- If $u = w$ or $u = q - w$: $A_+^2 + A_-^2 = \frac{1}{2}$, giving $\frac{q}{n}\cdot\frac{3}{2q} - \frac{1}{n}\cdot\frac{1}{2} = \frac{1}{n}$. $\square$

---

### Step 2: Exact Torus Structure of $G_{p^k}$ and Parity Separation

Since $\theta_{q-r} = -\theta_r$ and $q$ is odd, the map $r \mapsto q - r$ bijects the $M = (q-1)/2$ odd indices $\mathcal{O}_q = \{1, 3, \dots, q-2\}$ onto the $M$ even indices. Writing $\phi_r = t\theta_r \bmod 2\pi$, we have $\phi_{q-r} = -\phi_r$, so the Kronecker closure
$$G_q = \overline{\{t(\theta_r)_{r \in \mathcal{O}_q} \bmod 2\pi : t \in \mathbb{R}\}} \subset \mathbb{T}^M$$
determines all $n$ phases via $\phi_{q-r} = -\phi_r$. Crucially, **parity separates sums and differences**:
- Every **even-parity** pair ($s - r$ even, $1 \le r < s \le n$) has $\phi_r - \phi_s = \pm(x_i - x_j)$ for two distinct odd-index variables $x_i, x_j$ ($i \ne j$).
- Every **odd-parity** pair ($s - r$ odd, $1 \le r < s \le n$) has $\phi_r - \phi_s = \pm(x_i + x_j)$ for two odd-index variables $x_i, x_j$ (possibly $i = j$, i.e., $2x_i$).

Now let $H_p := \{(v_1, \dots, v_p) \in \mathbb{T}^p : \sum_{j=1}^p v_j \equiv 0 \pmod{2\pi}\}$, and define
$$B_0 := \frac{p - 1}{2}, \qquad B := \frac{p^{k-1} - 1}{2}, \qquad M = B_0 + pB.$$

**Lemma 2 (Exact Torus Decomposition).**
*The $M$ odd indices $\mathcal{O}_{p^k}$ partition into $B_0$ multiples of $p^{k-1}$ (giving free phases $\gamma_1, \dots, \gamma_{B_0}$) and $B$ disjoint orbits of size $p$ under $r \mapsto \operatorname{fold}((r + 2 t p^{k-1}) \bmod 2p^k)$ (where $\operatorname{fold}(v) = v$ if $v < p^k$ and $2p^k - v$ if $v > p^k$), giving phase blocks $u_1, \dots, u_B \in \mathbb{T}^p$. With these coordinates,*
$$G_{p^k} = \mathbb{T}^{B_0} \times (H_p)^B$$
*with zero additional linear or torsion relations.*

*Proof.*
1. **Disjoint size-$p$ zero-sum blocks (all $+1$ signs):** Adding $2 t p^{k-1} \pmod{2p^k}$ and folding via $2p^k - v$ preserves oddness and non-divisibility by $p^{k-1}$. For each orbit $\{r_{b,1}, \dots, r_{b,p}\}$ generated by $r_0 \in \mathcal{O}_{p^k}$ with $p^{k-1} \nmid r_0$, $\cos((2p^k - v)\pi/p^k) = +\cos(v\pi/p^k)$, so
   $$\sum_{j=1}^p \theta_{r_{b,j}} = 2\sum_{t=0}^{p-1} \cos\!\left(\frac{r_0 \pi}{p^k} + \frac{2\pi t}{p}\right) = 0.$$
   Hence every orbit gives an all-ones integer relation $\mathbf{e}_b \in \Lambda := \{\mathbf{n} \in \mathbb{Z}^M : \sum_{r \in \mathcal{O}_{p^k}} n_r \theta_r = 0\}$, forcing $u_b \in H_p$.
2. **Exact $\mathbb{Q}$-dimension:** Let $K^+ = \mathbb{Q}(\zeta_{2p^k})^+ = \mathbb{Q}(\theta_1)$, which has degree $[K^+ : \mathbb{Q}] = \varphi(2p^k)/2 = p^{k-1}(p-1)/2 = B_0 + (p-1)B$. The $B_0$ free odd indices $r = (2a-1)p^{k-1}$ ($1 \le a \le B_0$) satisfy
   $$\sum_{a=1}^{B_0} \theta_{(2a-1)p^{k-1}} = \sum_{a=1}^{(p-1)/2} 2\cos\!\left(\frac{(2a-1)\pi}{p}\right) = +1,$$
   because $\sum_{a=1}^p e^{i(2a-1)\pi/p} = 0$ and the middle term $a = (p+1)/2$ is $e^{i\pi} = -1$. Thus $1 \in \operatorname{span}_{\mathbb{Q}}\{\theta_r : r \in \mathcal{O}_{p^k}\}$. By the Chebyshev product identity $2\cos\alpha\cos\beta = \cos(\alpha+\beta)+\cos(\alpha-\beta)$, every power $\theta_1^m$ lies in $\operatorname{span}_{\mathbb{Q}}\{\theta_r : r \in \mathcal{O}_{p^k}\}$, so $\operatorname{span}_{\mathbb{Q}}\{\theta_r : r \in \mathcal{O}_{p^k}\} = K^+$ has $\mathbb{Q}$-dimension $B_0 + (p-1)B$. Therefore $\operatorname{rank}_{\mathbb{Z}}(\Lambda) = M - (B_0 + (p-1)B) = B$.
3. **Zero torsion (saturation of $\Lambda$):** Any $\mathbf{n} \in \Lambda \subset \mathbb{Z}^M$ lies in $\operatorname{span}_{\mathbb{Q}}\{\mathbf{e}_1, \dots, \mathbf{e}_B\}$, so $\mathbf{n} = \sum_{b=1}^B c_b \mathbf{e}_b$ with $c_b \in \mathbb{Q}$. Because the blocks have pairwise disjoint supports and all-$+1$ entries, evaluating $\mathbf{n}$ on any coordinate of block $b$ gives $c_b \in \mathbb{Z}$. Thus $\Lambda = \bigoplus_{b=1}^B \mathbb{Z}\mathbf{e}_b$. By Kronecker's theorem, $G_{p^k} = \Lambda^\perp = \mathbb{T}^{B_0} \times (H_p)^B$. $\square$

---

### Step 3: Universal Odd-Parity Annihilation and the Four Component Measures

**Lemma 3 (Diagonal Shift Annihilation).**
*For any Borel probability measure $\nu$ on $G_{p^k}$, let $\widetilde{\nu}$ be obtained by drawing $\mathbf{x} \sim \nu$ and independently $m \sim \operatorname{Unif}\{0, 1, \dots, p-1\}$ and setting $\widetilde{x}_i = x_i + \frac{2\pi m}{p}$. Then $\widetilde{\nu}$ is supported on $G_{p^k}$, preserves $\mathbb{E}[\cos(x_i - x_j)]$ for every even-parity pair, and satisfies $\mathbb{E}_{\widetilde{\nu}}[\cos(x_i + x_j)] = 0$ for every odd-parity pair.*

*Proof.* For each block $b$, $\sum_{j=1}^p (u_{b,j} + \frac{2\pi m}{p}) \equiv \sum_{j=1}^p u_{b,j} + 2\pi m \equiv 0 \pmod{2\pi}$, so $\widetilde{\mathbf{x}} \in G_{p^k}$. Clearly $\widetilde{x}_i - \widetilde{x}_j = x_i - x_j$. For any sum, $\widetilde{x}_i + \widetilde{x}_j = x_i + x_j + \frac{4\pi m}{p}$; since $p \ge 3$ is odd, $\gcd(2, p) = 1$, so $\frac{1}{p}\sum_{m=0}^{p-1} e^{i 4\pi m/p} = 0$. $\square$

The even-parity pairs $x_i - x_j$ ($i \ne j$) partition into four disjoint classes:
- **Class 1 (within-block):** $u_{b,j} - u_{b,j'}$ ($j \ne j'$),
- **Class 2 (cross-block):** $u_{b,j} - u_{b',j'}$ ($b \ne b'$),
- **Class 3 (block-to-free):** $u_{b,j} - \gamma_a$,
- **Class 4 (free-to-free):** $\gamma_a - \gamma_{a'}$ ($a \ne a'$).

Notice that because $p \ge 3$, if $v \sim \mathrm{Haar}(H_p)$, any two distinct coordinates $(v_m, v_{m'})$ are independent uniform on $\mathbb{T}$, so $\mathbb{E}[\cos(v_m - v_{m'} + \alpha)] = 0$ for any constant $\alpha$.

We construct four explicit probability measures $\nu_1, \nu_2, \nu_3, \nu_4$ on $G_{p^k}$ (each post-processed by Lemma 3 to kill all odd-parity sums), each yielding a negative constant on its own class and **exact $0$** on the other three even classes:

1. **Measure $\nu_1$ (Class 1, for $k \ge 2$):** Draw each $u_b$ independently as a uniform random permutation of $\{0, \frac{2\pi}{p}, \dots, \frac{2\pi(p-1)}{p}\}$ (which sums to $\pi(p-1) \equiv 0 \pmod{2\pi}$ since $p$ is odd, so $u_b \in H_p$), and $\gamma_a \sim \mathrm{Unif}(\mathbb{T})$ independently.
   - Class 1: $\mathbb{E}[\cos(u_{b,j} - u_{b,j'})] = \frac{1}{p(p-1)}(|\sum_{r=0}^{p-1} e^{2\pi i r/p}|^2 - p) = -\frac{1}{p-1}$.
   - Classes 2, 3, 4: independent variables, with $\gamma_a$ uniform and $u_b$ mean-zero ($\sum_r e^{2\pi i r/p} = 0$), so exact $0$.
   - Required weight for $-\frac{1}{2M}$: $w_1 = \frac{p - 1}{2M}$.

2. **Measure $\nu_4$ (Class 4, when $B_0 \ge 2$, i.e. $p \ge 5$):** Draw $(\gamma_1, \dots, \gamma_{B_0})$ as a uniform permutation of $\{0, \frac{2\pi}{B_0}, \dots, \frac{2\pi(B_0 - 1)}{B_0}\}$, and $u_b \sim \mathrm{Haar}(H_p)$ independently.
   - Class 4: $-\frac{1}{B_0 - 1}$; Classes 1, 2, 3: exact $0$.
   - Required weight: $w_4 = \frac{B_0 - 1}{2M}$ (and $w_4 = 0$ when $B_0 = 1$).

3. **Measure $\nu_3$ (Class 3, for $k \ge 2$):** Since $k \ge 2$, $B = \frac{p^{k-1}-1}{2} \ge \frac{p-1}{2} = B_0$. Draw $u_1, \dots, u_B \sim \mathrm{Haar}(H_p)$ independently, pick a uniform random injection $\sigma : \{1, \dots, B_0\} \hookrightarrow \{1, \dots, B\}$, and for each $a$ pick an independent uniform $j_a \in \{1, \dots, p\}$ and set $\gamma_a = u_{\sigma(a), j_a} + \pi$.
   - Class 1 & 2: $u_b \sim \mathrm{Haar}(H_p)$ independently ($p \ge 3$) $\implies$ exact $0$.
   - Class 4: $\sigma$ is injective, so $\sigma(a) \ne \sigma(a')$ come from independent blocks $\implies$ exact $0$.
   - Class 3: $\Pr[\sigma(a) = b \text{ and } j_a = j] = \frac{1}{pB}$, on which $u_{b,j} - \gamma_a = -\pi$ ($\cos = -1$); otherwise $u_{b,j} - u_{\sigma(a), j_a}$ is uniform on $\mathbb{T}$ ($\cos$ mean $0$). Total: $-\frac{1}{pB}$.
   - Required weight: $w_3 = \frac{pB}{2M}$.

4. **Measure $\nu_2$ (Class 2, when $B \ge 2$):**
   - **Subcase 4a ($B \ge 3$, i.e. all $k \ge 2$ except $q \in \{9, 25\}$):** Let $(c_1, \dots, c_p) \in \mathbb{Z}^p$ be $(+1, -1, \dots, +1, -1, +1, +1, -2)$ (specifically $\frac{p-3}{2}$ pairs $(+1, -1)$ followed by $(+1, +1, -2)$). Then $\sum_{m=1}^p c_m = 0$ and every $c_m \in \{-2, -1, 1\}$, so $B \nmid c_m$ for all $m$. Draw $v \sim \mathrm{Haar}(H_p)$, a uniform permutation $\sigma \in S_B$ setting $\alpha_b = \frac{2\pi \sigma(b)}{B}$, and independent uniform permutations $\pi_1, \dots, \pi_B \in S_p$, and set
     $$u_{b, j} = v_{\pi_b(j)} + c_{\pi_b(j)} \alpha_b, \qquad \gamma_a \sim \mathrm{Unif}(\mathbb{T}).$$
     Then $\sum_j u_{b,j} = \sum_m v_m + \alpha_b \sum_m c_m \equiv 0 \pmod{2\pi}$, so $u_b \in H_p$.
     - Class 1 ($b = b', j \ne j'$): $v_{\pi_b(j)} - v_{\pi_b(j')}$ is uniform on $\mathbb{T}$ ($p \ge 3$) $\implies$ exact $0$.
     - Classes 3 & 4: $\gamma_a$ independent uniform $\implies$ exact $0$.
     - Class 2 ($b \ne b'$): if $\pi_b(j) \ne \pi_{b'}(j')$, $v_{\pi_b(j)} - v_{\pi_{b'}(j')}$ is uniform on $\mathbb{T}$ (mean $0$). If $\pi_b(j) = \pi_{b'}(j') = m$ (probability $\frac{1}{p}$), $v_m$ cancels leaving $c_m(\alpha_b - \alpha_{b'})$; since $B \nmid c_m$, $\mathbb{E}[\cos(c_m(\alpha_b - \alpha_{b'}))] = -\frac{1}{B-1}$. Total: $-\frac{1}{p(B-1)}$.
     - Required weight: $w_2 = \frac{p(B - 1)}{2M}$.
   - **Subcase 4b ($B = 2$, i.e. $q = 25, p = 5, k = 2$):** Draw $v \sim \mathrm{Haar}(H_5)$ and independent uniform $\pi_1, \pi_2 \in S_5$; set $u_{1, j} = v_{\pi_1(j)}$ and $u_{2, j} = v_{\pi_2(j)} + d_{\pi_2(j)}$ with $d = (\pi, \pi, \pi, \pi, 0)$ (sums to $4\pi \equiv 0 \pmod{2\pi}$, so $u_2 \in H_5$).
     - Classes 1, 3, 4: exact $0$.
     - Class 2: $\Pr[\pi_1(j) = \pi_2(j') = m] = \frac{1}{25}$, giving $\frac{1}{25}\sum_{m=1}^5 \cos(-d_m) = -\frac{3}{25}$.
     - Required weight: $w_2 = \frac{1/24}{3/25} = \frac{25}{72}$.

---

### Step 4: Strictly Positive Haar Slack for Every Odd Prime Power

Form the mixture $\nu = w_0 \mu_{\mathrm{Haar}(G_{p^k})} + \sum_{i=1}^4 w_i \widetilde{\nu}_i$, where $w_0 = 1 - \sum_{i=1}^4 w_i$:
- **$k = 1$ ($q = p \ge 3$ prime):** $B = 0, B_0 = M = (p-1)/2$. Only Class 4 exists (empty for $p = 3$), so $w_4 = \frac{p-3}{2(p-1)}$ and $w_0 = \frac{p+1}{2(p-1)} > \frac{1}{2} > 0$.
- **$q = 25$ ($p = 5, k = 2$):** $w_1 + w_2 + w_3 + w_4 = \frac{1}{6} + \frac{25}{72} + \frac{5}{12} + \frac{1}{24} = \frac{35}{36}$, so $w_0 = \frac{1}{36} > 0$.
- **All other $k \ge 2$ ($p \ge 3$ prime, $(p, k) \ne (5, 2)$):** Using $2M = p^k - 1 = 2B_0 + 2pB$,
  $$w_1 + w_2 + w_3 + w_4 = \frac{(p - 1) + p(B - 1) + pB + (B_0 - 1)}{p^k - 1} = \frac{2pB + B_0 - 2}{2pB + 2B_0} = 1 - \frac{B_0 + 2}{p^k - 1},$$
  giving strictly positive Haar slack
  $$w_0 = \frac{B_0 + 2}{p^k - 1} = \frac{p + 3}{2(p^k - 1)} > 0.$$
  (Note that $w_2 = 0$ at $q = 9$ and $w_4 = 0$ at $p = 3$ agree with the same formula.)

In every case, $\nu$ is a Borel probability measure on $G_{p^k}$ with $w_0 \in (0, 1]$ and $\mathbb{E}_\nu[\cos(\phi_r - \phi_s)] = c_{rs}$ for all $1 \le r < s \le n$.

---

### Step 5: Interior-Point Bridge to Finite-Support and Smooth Time Measures on $\mathbb{R}$

Let $\mathcal{F}_q = \{\Delta_{rs} : 1 \le r < s \le n\}$ be the set of distinct positive Bohr frequencies of $P_n$, let $d = |\mathcal{F}_q|$, and define $\gamma : \mathbb{R} \to \mathbb{R}^d$ by $\gamma(t) = (\cos(\omega t))_{\omega \in \mathcal{F}_q}$ and $K = \overline{\operatorname{conv}(\gamma(\mathbb{R}))}$.

1. **Well-definedness on $G_q$:** By Kronecker's theorem, whenever $\Delta_{rs} = \Delta_{r's'}$, $\phi_r - \phi_s \equiv \phi_{r'} - \phi_{s'} \pmod{2\pi}$ everywhere on $G_q$. Hence $\widetilde{\gamma}(\phi) = (\cos(\phi_r - \phi_s))_{\omega = \Delta_{rs} \in \mathcal{F}_q}$ is well-defined and continuous on $G_q$ with $\widetilde{\gamma}(G_q) = \overline{\gamma(\mathbb{R})}$. In particular, our measure $\nu$ assigns $\mathbf{c} = (c(\omega))_{\omega \in \mathcal{F}_q} = (1 - w_0)\mathbf{y} + w_0 \cdot \mathbf{0}$ where $\mathbf{y} \in K$ (this also immediately certifies that $P_{p^k - 1}$ has no parity collisions).
2. **$\mathbf{0} \in \operatorname{int}(K)$:** Suppose not. By the Separating Hyperplane Theorem, there exists $\mathbf{a} \in \mathbb{R}^d \setminus \{\mathbf{0}\}$ such that $f(t) := \sum_{\omega \in \mathcal{F}_q} a_\omega \cos(\omega t) \le 0$ for all $t \in \mathbb{R}$. Then for all $T > 0$,
   $$\int_0^T |f(t)|\,dt = -\int_0^T f(t)\,dt = -\sum_{\omega \in \mathcal{F}_q} \frac{a_\omega \sin(\omega T)}{\omega} \le \sum_{\omega \in \mathcal{F}_q} \frac{|a_\omega|}{\omega} =: C < \infty.$$
   With $A := \sum_\omega |a_\omega|$, we obtain $\frac{1}{T}\int_0^T f(t)^2\,dt \le \frac{AC}{T} \to 0$ as $T \to \infty$. On the other hand, orthogonality of distinct positive cosines gives $\lim_{T \to \infty} \frac{1}{T}\int_0^T f(t)^2\,dt = \frac{1}{2}\sum_{\omega \in \mathcal{F}_q} a_\omega^2 > 0$, a contradiction.
3. **Exact finite-support and $C^\infty$ measures on $\mathbb{R}$:** Since $\mathbf{0} \in \operatorname{int}(K)$, $\mathbf{y} \in K$, and $w_0 \in (0, 1]$, convexity gives $\mathbf{c} = (1 - w_0)\mathbf{y} + w_0 \cdot \mathbf{0} \in \operatorname{int}(K) = \operatorname{int}(\operatorname{conv}(\gamma(\mathbb{R})))$.
   - By Carathéodory's theorem, $\mathbf{c}$ is a convex combination of at most $d + 1$ points $\gamma(t_1), \dots, \gamma(t_m)$, giving an exact finite-support probability measure $\mu = \sum_{j=1}^m p_j \delta_{t_j}$ on $\mathbb{R}$.
   - Likewise, $\mathbf{c}$ lies in the interior of a $d$-simplex $\operatorname{conv}\{\gamma(t_0), \dots, \gamma(t_d)\}$. Convolving each $\delta_{t_j}$ with a sufficiently narrow compactly supported $C^\infty$ mollifier $\rho_\varepsilon$ perturbs the vertices continuously by $O(\varepsilon)$, keeping $\mathbf{c}$ inside the perturbed simplex and yielding a compactly supported $C^\infty$ probability density on $\mathbb{R}$ realizing UAM. $\square$
