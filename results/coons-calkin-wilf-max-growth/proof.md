# Proof: Exact Maximal Order of $b_{\ell^2-2,\ell}(n)$ and Resolution of Calkin–Wilf Open Problem CW2

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Target:** Open Problem CW2 (Calkin–Wilf, 1998) and the Limit-Inferior Monotonicity Question in Michael Coons, [*The Calkin–Wilf problems on $\ell$-ary partition functions*](https://arxiv.org/abs/2611.08109) (`arXiv:2611.08109v1`, November 5, 2026), Sections 1 and 3.

---

## 1. Problem Statement & Main Results

For integers $\ell \ge 2$ and $k \ge 0$, let $b_{k,\ell}(n)$ be the number of partitions of $n$ into powers of $\ell$ with each part appearing at most $k$ times:

$$
B_{k,\ell}(z) = \sum_{n \ge 0} b_{k,\ell}(n) z^n = \prod_{j \ge 0} \bigl(1 + z^{\ell^j} + z^{2\ell^j} + \dots + z^{k\ell^j}\bigr).
$$

From the $\ell$-Mahler functional equation $B_{k,\ell}(z) = (1 + z + \dots + z^k) B_{k,\ell}(z^\ell)$, we have $b_{k,\ell}(0) = 1$ and, for every $n \ge 1$,

$$
b_{k,\ell}(n) = \sum_{j = \max(0,\, \lceil (n - k)/\ell \rceil)}^{\lfloor n/\ell \rfloor} b_{k,\ell}(j).
$$

Coons (`arXiv:2611.08109v1`) resolved five of the eight remaining Calkin–Wilf problems (CW1, CW3, CW4, CW5, CW8) and highlighted two open questions in Section 3:
1. **Calkin–Wilf CW2:** Is $k = \ell^2 - 1$ the first time $b_{k,\ell}(n)$ achieves linear maximum growth?
2. **Limit-Inferior Monotonicity (Section 3):** Is $\liminf_{n\to\infty} \frac{\log b_{k,\ell}(n)}{\log n} < \liminf_{n\to\infty} \frac{\log b_{k+1,\ell}(n)}{\log n}$ for all $k \ge \ell - 1$?

### Theorem 1 (Exact Finite-Interval Maximum & Affirmative Resolution of CW2)
Fix any integer $\ell \ge 2$. Define the generalized Fibonacci sequence $(A_\ell(m))_{m \ge 0}$ by

$$
A_\ell(0) = 1, \qquad A_\ell(1) = \ell, \qquad A_\ell(m+2) = (\ell - 1)\bigl(A_\ell(m+1) + A_\ell(m)\bigr) \quad (m \ge 0),
$$

and the alternating-digit sequence $(q_m)_{m \ge 0}$ by $q_0 = 0$, $q_1 = \ell - 1$, and

$$
q_{m+1} = \begin{cases} \ell q_m + (\ell - 2) & \text{if } m \text{ is odd}, \\ \ell q_m + (\ell - 1) & \text{if } m \text{ is even}. \end{cases}
$$

Then for every $m \ge 0$:
1. **Exact Finite-Interval Maximum:** $\max_{0 \le n < \ell^{m+1}} b_{\ell^2 - 2, \ell}(n) = A_\ell(m)$, attained exactly at $n_m = \ell q_m < \ell^{m+1}$.
2. **Explicit Rational Exponential Sublinearity:** $(\ell + 1)^m A_\ell(m) \le 2 (\ell^2 + \ell - 1)^m$, where $\ell^2 + \ell - 1 < \ell(\ell + 1)$.
3. **Exact Maximal Order:** With $\rho_\ell = \frac{\ell - 1 + \sqrt{\ell^2 + 2\ell - 3}}{2} \in (\ell - 1, \ell)$,

$$
\limsup_{n \to \infty} \frac{\log b_{\ell^2 - 2, \ell}(n)}{\log n} = \log_\ell \rho_\ell < 1.
$$

   By monotonicity in $k$, every $k \le \ell^2 - 2$ satisfies $b_{k,\ell}(n) \le b_{\ell^2 - 2, \ell}(n) = O(n^{\log_\ell \rho_\ell}) = o(n)$, whereas $b_{\ell^2 - 1, \ell}(n) = \lfloor n/\ell \rfloor + 1 = \Theta(n)$. Hence **CW2 holds affirmatively for every $\ell \ge 2$**.

### Theorem 2 (Refutation of Strict Limit-Inferior Monotonicity)
For every $\ell \ge 2$, every $\ell - 1 \le k \le 2\ell - 2$, and every $m \ge 0$,

$$
b_{k,\ell}(\ell^m - 1) = 1.
$$

Consequently, $\liminf_{n \to \infty} \frac{\log b_{k,\ell}(n)}{\log n} = 0$ across the entire plateau $k \in [\ell - 1, 2\ell - 2]$, refuting strict monotonicity of the limit inferior for every base $\ell \ge 2$.

---

## 2. Proof of Theorem 1

### Step 1: Block-Constancy and Exact Transitions for $k = \ell^2 - 2$
Write $b(n) := b_{\ell^2 - 2, \ell}(n)$. For $n = \ell q + r$ with $0 \le r \le \ell - 1$, we have $\lfloor n/\ell \rfloor = q$. Checking the lower index condition $n \le j\ell + \ell^2 - 2$:
- For $0 \le r \le \ell - 2$: $\ell q + r \le (j + \ell)\ell - 2 \iff q + 1 \le j + \ell \iff j \ge q + 1 - \ell$.
- For $r = \ell - 1$: $\ell q + \ell - 1 \le (j + \ell)\ell - 2 \iff q + 2 \le j + \ell \iff j \ge q + 2 - \ell$.

Thus $b(\ell q + r)$ is **constant** across $r \in \{0, 1, \dots, \ell - 2\}$. Set

$$
x(q) := b(\ell q), \qquad y(q) := b(\ell q + \ell - 1).
$$

For $0 \le j < \ell$ we have $b(j) = 1$, hence $x(r) = r + 1$ ($0 \le r < \ell$) and $y(r) = r + 1$ ($0 \le r \le \ell - 2$). Splitting the summation window of length $\ell$ (for $x$) or $\ell - 1$ (for $y$) at multiples of $\ell$ gives the exact transition identities for all $q \ge 0$:

$$
\begin{aligned}
x(\ell(q+1) + r) &= (r + 1) x(q+1) + (\ell - 2 - r) x(q) + y(q) & (0 \le r \le \ell - 2), \\
x(\ell q + \ell - 1) &= (\ell - 1) x(q) + y(q), \\
y(\ell(q+1) + r) &= (r + 1) x(q+1) + (\ell - 3 - r) x(q) + y(q) & (0 \le r \le \ell - 3), \\
y(\ell q + \ell - 2) &= (\ell - 1) x(q), \\
y(\ell q + \ell - 1) &= (\ell - 2) x(q) + y(q).
\end{aligned}
$$

### Step 2: Upper Bound by Induction on $m$
Set $B_\ell(0) = 1$ and $B_\ell(m+1) = (\ell - 1) A_\ell(m)$, so $A_\ell(m+1) = (\ell - 1) A_\ell(m) + B_\ell(m)$ and $B_\ell(m) \le A_\ell(m)$. We prove by induction on $m$ that for all $0 \le q < \ell^m$,

$$
x(q) \le A_\ell(m) \qquad \text{and} \qquad y(q) \le B_\ell(m).
$$

- **Base ($m = 0$):** $q = 0$, $x(0) = y(0) = 1 = A_\ell(0) = B_\ell(0)$.
- **Step ($m \to m + 1$):** For $q' = \ell q + r < \ell^{m+1}$ ($q < \ell^m$, $0 \le r < \ell$):
  - If $q = 0$ and $r \le \ell - 2$, then $x(r) = y(r) = r + 1 \le \ell - 1 \le B_\ell(m+1) \le A_\ell(m+1)$.
  - Otherwise, by the transition identities, $x(\ell q + r)$ is a sum of $\ell - 1$ values of $x$ and one value of $y$ at indices $< \ell^m$, so $x(q') \le (\ell - 1) A_\ell(m) + B_\ell(m) = A_\ell(m+1)$.
  - For $y(\ell q + r)$: when $r = \ell - 2$, $y(\ell q + \ell - 2) = (\ell - 1) x(q) \le (\ell - 1) A_\ell(m) = B_\ell(m+1)$; for all other $r$, $y(\ell q + r) \le (\ell - 2) A_\ell(m) + B_\ell(m) \le (\ell - 1) A_\ell(m) = B_\ell(m+1)$ since $B_\ell(m) \le A_\ell(m)$.

Therefore, for every $n = \ell q + r < \ell^{m+1}$, $b(n) \in \{x(q), y(q)\} \le A_\ell(m)$.

### Step 3: Exact Attainment at Alternating-Digit Indices
We prove by induction on $m \ge 1$ that $x(q_m) = A_\ell(m)$, together with $y(q_m - 1) = B_\ell(m)$ for odd $m$ and $y(q_m) = B_\ell(m)$ for even $m$:
- **Base ($m = 1$, odd):** $q_1 = \ell - 1$, $x(\ell - 1) = \ell = A_\ell(1)$, $y(\ell - 2) = \ell - 1 = B_\ell(1)$.
- **Odd $m \to$ Even $m+1$ ($q_{m+1} = \ell q_m + (\ell - 2)$):**

$$
x(q_{m+1}) = (\ell - 1) x(q_m) + y(q_m - 1) = (\ell - 1) A_\ell(m) + B_\ell(m) = A_\ell(m+1),
$$

$$
y(q_{m+1}) = (\ell - 1) x(q_m) = (\ell - 1) A_\ell(m) = B_\ell(m+1).
$$

- **Even $m \to$ Odd $m+1$ ($q_{m+1} = \ell q_m + (\ell - 1)$):**

$$
x(q_{m+1}) = (\ell - 1) x(q_m) + y(q_m) = (\ell - 1) A_\ell(m) + B_\ell(m) = A_\ell(m+1),
$$

$$
y(q_{m+1} - 1) = y(\ell q_m + \ell - 2) = (\ell - 1) x(q_m) = B_\ell(m+1).
$$

### Step 4: Algebraic Sublinearity Certificate & Exact Maximal Order
Let $P = \ell^2 + \ell - 1$ and $Q = \ell + 1$, so $P < \ell Q$. Direct expansion yields the exact identity

$$
P^2 - (\ell - 1) Q (P + Q) = (\ell^2 + \ell - 1)^2 - (\ell - 1)(\ell + 1)(\ell^2 + 2\ell) = 1.
$$

By strong induction on $m$: $Q^0 A_\ell(0) = 1 \le 2$, $Q^1 A_\ell(1) = \ell^2 + \ell \le 2(\ell^2 + \ell - 1)$, and

$$
Q^{m+2} A_\ell(m+2) = (\ell - 1) Q \cdot Q^{m+1} A_\ell(m+1) + (\ell - 1) Q^2 \cdot Q^m A_\ell(m) \le 2 P^m (\ell - 1) Q (P + Q) \le 2 P^{m+2}.
$$

Moreover, the characteristic polynomial $t^2 - (\ell - 1)t - (\ell - 1)$ of $A_\ell(m)$ has dominant root $\rho_\ell = \frac{\ell - 1 + \sqrt{\ell^2 + 2\ell - 3}}{2} \in (\ell - 1, \ell)$ and conjugate root $\bar{\rho}_\ell \in (-1, 0)$, so $A_\ell(m) = \Theta(\rho_\ell^m)$. Combining Steps 2 and 3 gives $\limsup_{n\to\infty} \frac{\log b_{\ell^2-2,\ell}(n)}{\log n} = \log_\ell \rho_\ell < 1$.

---

## 3. Proof of Theorem 2

Fix $\ell \ge 2$ and $\ell - 1 \le k \le 2\ell - 2$. We induct on $m$ to prove $b_{k,\ell}(\ell^m - 1) = 1$.
- **Base ($m = 0$):** $b_{k,\ell}(0) = 1$.
- **Step ($m \to m + 1$):** Since $\ell^{m+1} - 1 = \ell(\ell^m - 1) + (\ell - 1)$, we have $\lfloor (\ell^{m+1} - 1)/\ell \rfloor = \ell^m - 1$. Every $j \le \ell^m - 2$ satisfies

$$
j\ell + k \le (\ell^m - 2)\ell + (2\ell - 2) = \ell^{m+1} - 2 < \ell^{m+1} - 1,
$$

  while $j = \ell^m - 1$ satisfies $(\ell^m - 1)\ell + k \ge \ell^{m+1} - 1$. Thus the recurrence reduces to the single term $b_{k,\ell}(\ell^{m+1} - 1) = b_{k,\ell}(\ell^m - 1) = 1$.

Hence $\liminf_{n\to\infty} \frac{\log b_{k,\ell}(n)}{\log n} = 0$ for every $k \in [\ell - 1, 2\ell - 2]$.
