# Resolution of Question 4 on Sumset Multiplicity Limits

**Author:** Rajath Gadagkar  
**Source Preprint:** S. A. Awan, S. J. Miller, L. Nguyen, S. Senger, and E. Wong, *Gaps in the Most Frequent Sizes of Integer Sumsets*, [`arXiv:2611.07303v2`](https://arxiv.org/abs/2611.07303) (November 9, 2026), Proposition 5.7 & Question 4.

---

## 1. Problem Statement

Let $k \ge 3$, $h \ge 2$, and set $m := h + 1 \ge 3$. For $q \ge k$ and $s \in \mathbb{Z}$, define

$$
\mathcal{X}_{m, k} = \left\{\mathbf{x} = (x_1, \dots, x_k) \in \mathbb{Z}_{\ge 0}^k : \sum_{i=1}^k x_i = m\right\},
$$

and

$$
\nu_q(s) = \left\lvert \left\{(\mathbf{x}, A) \in \mathcal{X}_{m, k} \times \binom{[q]}{k} : \mathbf{x} \cdot \vec{A} = s\right\} \right\rvert,
$$

where $\vec{A} = (a_1, \dots, a_k)$ lists the elements of $A \in \binom{[q]}{k}$ in increasing order.

**Question 4 (Awan–Miller–Nguyen–Senger–Wong, Section 5.2):**
> Can the function $\nu_q$ from Proposition 5.7 be determined explicitly? In particular, does $\lim_{q \to \infty} q^{-(k-1)} \nu_q(\lfloor \sigma q \rfloor)$ exist for every $\sigma \in (0, h + 1)$? If so, is the resulting function piecewise polynomial?

---

## 2. Main Theorem

We resolve all three parts of Question 4 completely:

1. **Explicit Generating Function & GCD-Layer Decomposition:** Writing $X_j(\mathbf{x}) = \sum_{i=j}^k x_i$ for $1 \le j \le k$ and $X_{k+1}(\mathbf{x}) = 0$,

$$
\sum_{q \ge k} \sum_{s \ge 0} \nu_q(s)\, z^{q+1} w^s = \sum_{\mathbf{x} \in \mathcal{X}_{m, k}} \prod_{j=1}^{k+1} \frac{z w^{X_j(\mathbf{x})}}{1 - z w^{X_j(\mathbf{x})}}.
$$

Decomposing by $d = \gcd(x_1, \dots, x_k) \mid m$ gives $\nu_q(s) = \sum_{d \mid m} \nu_q^{(d)}(s)$, where $\nu_q^{(d)}(s) = 0$ whenever $d \nmid s$, and the top layer ($d = m$) evaluates **identically** to

$$
\nu_q^{(m)}(s) = \begin{cases} \binom{q - 1}{k - 1}, & \text{if } m \mid s \text{ and } 1 \le s/m \le q, \\ 0, & \text{otherwise.} \end{cases}
$$

2. **Negative Answer to Unconditional Limit Existence:** For **every** real $\sigma \in (0, m)$, every $h \ge 2$, and every $k \ge 3$, the unconditional limit $\lim_{q \to \infty} q^{-(k-1)} \nu_q(\lfloor \sigma q \rfloor)$ **does not exist**. In fact,

$$
\limsup_{q \to \infty} q^{-(k-1)} \nu_q(\lfloor \sigma q \rfloor) - \liminf_{q \to \infty} q^{-(k-1)} \nu_q(\lfloor \sigma q \rfloor) \ge \frac{1}{(k - 1)!} > 0.
$$

3. **Affirmative Answer Along Residue Classes (Piecewise Polynomiality):** For every divisor $g \mid m$ and every $\sigma \in (0, m)$, along any sequence $q \to \infty$ with $\gcd(\lfloor \sigma q \rfloor, m) = g$ (in particular, along any fixed residue class modulo $m$), the limit **exists** and equals the continuous, symmetric **piecewise polynomial** of degree $k - 1$ (with knots at $1, \dots, m - 1$):

$$
F_g(\sigma) = \sum_{d \mid g} L_d(\sigma), \qquad L_d(\sigma) = \sum_{\substack{\mathbf{x} \in \mathcal{X}_{m, k} \\ \gcd(\mathbf{x}) = d}} \frac{d}{k!}\, M\bigl(\sigma;\; X_1(\mathbf{x}), \dots, X_k(\mathbf{x}), 0\bigr),
$$

where $M(\sigma; y_1, \dots, y_{k+1})$ is the Curry–Schoenberg B-spline of degree $k - 1$.

---

## 3. Complete Proof

### Step 1: Positive-Gap Summation by Parts and Generating Function

Every $A = \{a_1 < \dots < a_k\} \in \binom{[q]}{k}$ corresponds bijectively to positive integer gaps $(t_1, \dots, t_{k+1}) \in \mathbb{Z}_{\ge 1}^{k+1}$ with $t_1 = a_1$, $t_j = a_j - a_{j-1}$ ($2 \le j \le k$), $t_{k+1} = q + 1 - a_k$, so $\sum_{j=1}^{k+1} t_j = q + 1$ and $a_i = \sum_{j=1}^i t_j$. Summation by parts yields

$$
\mathbf{x} \cdot \vec{A} = \sum_{i=1}^k x_i \sum_{j=1}^i t_j = \sum_{j=1}^k \left(\sum_{i=j}^k x_i\right) t_j = \sum_{j=1}^{k+1} X_j(\mathbf{x}) t_j.
$$

Summing $z^{\sum t_j} w^{\sum X_j(\mathbf{x}) t_j}$ over independent $t_j \ge 1$ produces the exact rational generating function above.

### Step 2: Exact Evaluation of the Top-GCD Layer

If $d = \gcd(x_1, \dots, x_k)$, then $d \mid \sum_{i=1}^k x_i = m$ and $d \mid \mathbf{x} \cdot \vec{A}$, so $\nu_q^{(d)}(s) = 0$ whenever $d \nmid s$. For $d = m$, the vectors $\mathbf{x} \in \mathcal{X}_{m, k}$ with $\gcd(\mathbf{x}) = m$ are precisely the $k$ coordinate vectors $m \mathbf{e}_1, \dots, m \mathbf{e}_k$. When $s = m r$ with $1 \le r \le q$, choosing $A \in \binom{[q]}{k}$ with $a_i = r$ leaves $\binom{r-1}{i-1}$ choices below $r$ and $\binom{q-r}{k-i}$ choices above $r$. By Vandermonde's identity,

$$
\nu_q^{(m)}(mr) = \sum_{i=1}^k \binom{r-1}{i-1} \binom{q-r}{k-i} = \binom{q - 1}{k - 1},
$$

independent of $r \in \{1, \dots, q\}$.

### Step 3: Universal Oscillation for Every $\sigma \in (0, m)$

Write $s_q := \lfloor \sigma q \rfloor$. We show both $m \mid s_q$ (with $1 \le s_q/m \le q$) and $m \nmid s_q$ occur infinitely often:

- **Infinitely many multiples of $m$:** Note that $m \mid s_q \iff \{(\sigma/m) q\} \in [0, 1/m)$. If $\sigma = a/b \in \mathbb{Q}$ ($1 \le a < mb$), taking $q = t b m$ ($t \ge 1$) gives $s_q = t a m$, divisible by $m$ with $1 \le t a < q$. If $\sigma \notin \mathbb{Q}$, then $\sigma/m \notin \mathbb{Q}$, so $\{(\sigma/m) q\}$ is dense in $[0, 1)$ by Kronecker's theorem and enters $[0, 1/m)$ infinitely often.
- **Infinitely many non-multiples of $m$:** Consecutive differences $\Delta_q = s_{q+1} - s_q$ lie in $\{\lfloor \sigma \rfloor, \lfloor \sigma \rfloor + 1\}$. Suppose $m \mid s_q$ for all $q \ge Q$, so $m \mid \Delta_q$ for all $q \ge Q$. Since $0 < \sigma < m$:
  - If $1 \le \lfloor \sigma \rfloor \le m - 2$, then $\Delta_q \in [1, m - 1]$ is never divisible by $m$.
  - If $\lfloor \sigma \rfloor = 0$, then $\Delta_q \in \{0, 1\}$ forces $\Delta_q = 0$ for all $q \ge Q$, contradicting $s_q \to \infty$.
  - If $\lfloor \sigma \rfloor = m - 1$, then $\Delta_q \in \{m - 1, m\}$ forces $\Delta_q = m$ for all $q \ge Q$, contradicting $s_{Q+n} \le \sigma(Q+n)$ with $\sigma < m$.

Thus along a subsequence with $m \mid s_q$, the normalized count converges to $F_m(\sigma)$, while along a subsequence with $\gcd(s_q, m) = g' < m$, it converges to $F_{g'}(\sigma)$. Because $L_d(\sigma) \ge 0$ for every $d \mid m$ and $L_m(\sigma) = \lim_{q \to \infty} q^{-(k-1)}\binom{q-1}{k-1} = \frac{1}{(k-1)!}$,

$$
\limsup_{q \to \infty} q^{-(k-1)} \nu_q(s_q) - \liminf_{q \to \infty} q^{-(k-1)} \nu_q(s_q) \ge F_m(\sigma) - F_{g'}(\sigma) \ge \frac{1}{(k-1)!} > 0.
$$

### Step 4: Residue-Class Convergence to Curry–Schoenberg B-Splines

Fix $\mathbf{x} \in \mathcal{X}_{m, k}$ with $d = \gcd(\mathbf{x})$ and set $\tilde{X}_j = X_j(\mathbf{x})/d$, so $\gcd(\tilde{X}_1, \dots, \tilde{X}_k) = 1$. When $d \mid s$, the constraint matrix

$$
B = \begin{pmatrix} 1 & 1 & \cdots & 1 & 1 \\ \tilde{X}_1 & \tilde{X}_2 & \cdots & \tilde{X}_k & 0 \end{pmatrix}
$$

has $2 \times 2$ minors generating $\mathbb{Z}$, so $B : \mathbb{Z}^{k+1} \to \mathbb{Z}^2$ is surjective. Counting positive integer solutions $\mathbf{t} \in \mathbb{Z}_{\ge 1}^{k+1}$ to $\sum t_j = q + 1$ and $\sum \tilde{X}_j t_j = s/d$ therefore equals $q^{k-1} \cdot \frac{d}{k!} M(s/(q+1); X_1(\mathbf{x}), \dots, X_k(\mathbf{x}), 0) + O(q^{k-2})$, where $M(\sigma; y_1, \dots, y_{k+1})$ is the Curry–Schoenberg B-spline of degree $k - 1$ (the pushforward density of the uniform probability measure on the standard $k$-simplex $\Delta_k$ under $\mathbf{u} \mapsto \sum y_j u_j$).

Each B-spline $M(\sigma; X_1, \dots, X_k, 0)$ is a continuous piecewise polynomial of degree $k - 1$ on $(0, m)$ with knots contained in $\{1, \dots, m - 1\}$. Summing over $\mathbf{x}$ with $d \mid g$ yields $F_g(\sigma) = \sum_{d \mid g} L_d(\sigma)$. Reversing $\mathbf{x} \mapsto (x_k, \dots, x_1)$ reflects the knots $y_j \mapsto m - y_j$, proving $L_d(m - \sigma) = L_d(\sigma)$. Finally, integrating over $\sigma \in [0, m]$ and averaging over all $m$ residue classes gives

$$
\frac{1}{m}\sum_{r=0}^{m-1} \int_0^m F_{\gcd(r, m)}(\sigma)\,d\sigma = \frac{1}{m} \sum_{d \mid m} \frac{m}{d} \cdot \frac{d}{k!}\,\lvert \{\mathbf{x} : \gcd(\mathbf{x}) = d\} \rvert = \frac{1}{k!}\binom{m + k - 1}{k - 1}.
$$

---

## 4. Explicit Closed Forms

### Case $(h = 2, k = 3, m = 3)$

The $|\mathcal{X}_{3, 3}| = 10$ compositions split into $3$ with $\gcd = 3$ and $7$ with $\gcd = 1$, giving $L_3(\sigma) = \frac{1}{2}$ and

$$
L_1(\sigma) = \begin{cases} \frac{1}{2}\sigma + \frac{1}{12}\sigma^2, & 0 \le \sigma \le 1, \\ \frac{1}{4} + \frac{1}{2}\sigma - \frac{1}{6}\sigma^2, & 1 \le \sigma \le 2, \\ \frac{9}{4} - \sigma + \frac{1}{12}\sigma^2, & 2 \le \sigma \le 3. \end{cases}
$$

Thus $F_1(\sigma) = L_1(\sigma)$ ($3 \nmid s$) and $F_3(\sigma) = L_1(\sigma) + \frac{1}{2}$ ($3 \mid s$).

### Case $(h = 3, k = 3, m = 4)$ — Three-Branch Split for Composite $m$

The $|\mathcal{X}_{4, 3}| = 15$ compositions split into $3$ with $\gcd = 4$, $3$ with $\gcd = 2$, and $9$ with $\gcd = 1$, giving $L_4(\sigma) = \frac{1}{2}$, $L_2(\sigma) = \frac{1}{4}\min(\sigma, 4 - \sigma)$, and

$$
L_1(\sigma) = \begin{cases} \frac{1}{3}\sigma + \frac{1}{8}\sigma^2, & 0 \le \sigma \le 1, \\ \frac{1}{12} + \frac{1}{2}\sigma - \frac{1}{8}\sigma^2, & 1 \le \sigma \le 3, \\ \frac{10}{3} - \frac{4}{3}\sigma + \frac{1}{8}\sigma^2, & 3 \le \sigma \le 4. \end{cases}
$$

At $\sigma = 1$, the three residue-class limits are $F_1(1) = \frac{11}{24}$ (odd $s$), $F_2(1) = \frac{17}{24}$ ($s \equiv 2 \pmod 4$), and $F_4(1) = \frac{29}{24}$ ($4 \mid s$).
