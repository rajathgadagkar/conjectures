# Complete Proof of Ashburn's Conjecture 15

**Author:** Rajath Gadagkar  
**Target:** Conjecture 15 of Alex Ashburn, *On three conjectures of Kimberling concerning the array $\lfloor k \varphi^n \rfloor$*, [arXiv:2610.05776v1](https://arxiv.org/abs/2610.05776) (October 5, 2026).

## 1. Notation and Preliminaries

Let $\varphi = \frac{1+\sqrt{5}}{2}$ and $\psi = \frac{1-\sqrt{5}}{2} = -\varphi^{-1}$. Let $(F_n)_{n \ge 0}$ and $(L_n)_{n \ge 0}$ denote the Fibonacci and Lucas sequences ($F_0 = 0, F_1 = 1$, $L_0 = 2, L_1 = 1$). For every integer $m \ge 0$:

$$
\varphi^m = \frac{L_m + F_m \sqrt{5}}{2}, \qquad \psi^m = \frac{L_m - F_m \sqrt{5}}{2} = (-1)^m \varphi^{-m}, \qquad \varphi^m + \psi^m = L_m.
$$

For $m \ge 1$, $F_m \ge 1$, so $k \varphi^m$ is irrational for every integer $k \ge 1$. Hence for each $m \ge 1$, the $m$-th row $R_m = \{\lfloor k \varphi^m \rfloor : k \ge 1\}$ satisfies

$$
N \in R_m \iff \exists k \in \mathbb{Z}_{\ge 1} \text{ such that } N < k \varphi^m < N + 1.
$$

Let $\mathcal{M}(N) = \{m \ge 1 : N \in R_m\}$ and $a(N) = \lvert \mathcal{M}(N) \rvert$.

## 2. Disjointness of Consecutive Rows

**Lemma 1 (Corollary 8(1) of Ashburn).** *For every integer $m \ge 1$, $R_m \cap R_{m+1} = \emptyset$.*

**Proof.** Suppose $N \in R_m \cap R_{m+1}$, so there exist integers $k, \ell \ge 1$ with

$$
N < k \varphi^m < N + 1 \qquad \text{and} \qquad N < \ell \varphi^{m+1} < N + 1.
$$

Recall the Fibonacci identity $F_{m+1} \varphi + F_m = \varphi^{m+1}$, which divides by $\varphi^{m+1}$ to give $F_{m+1} \varphi^{-m} + F_m \varphi^{-(m+1)} = 1$. Since $F_{m+1} \varphi^{-m} > 0$ and $F_m \varphi^{-(m+1)} > 0$, multiplying the first inequality by $F_{m+1} \varphi^{-m}$ and the second by $F_m \varphi^{-(m+1)}$ and adding yields

$$
N < k F_{m+1} + \ell F_m < N + 1.
$$

This is impossible because $k F_{m+1} + \ell F_m$ is an integer. $\square$

## 3. The Pairwise Intersection Theorem

**Theorem 2 (Pairwise Intersection Theorem).** *For all integers $1 \le i < j$ and $N \ge 1$, if $N \in R_i \cap R_j$, then*

$$
N \ge L_{2i+1}.
$$

**Proof.** Suppose for contradiction that $N \in R_i \cap R_j$ with $1 \le i < j$ and $N < L_{2i+1}$. Choose integers $k_i, k_j \ge 1$ such that

$$
N < k_i \varphi^i < N + 1 \qquad \text{and} \qquad N < k_j \varphi^j < N + 1.
$$

**Step 1 (Conjugate bounds).** Since $2i+1$ is odd, $L_{2i+1} = \varphi^{2i+1} - \varphi^{-(2i+1)} < \varphi^{2i+1}$. Because $N \le L_{2i+1} - 1$, we have $N + 1 \le L_{2i+1} < \varphi^{2i+1}$. Therefore:
- $k_i \varphi^i < \varphi^{2i+1} \implies k_i < \varphi^{i+1} \implies 0 < k_i \varphi^{-i} < \varphi < 2$,
- $k_j \varphi^j < \varphi^{2i+1} \implies k_j < \varphi^{2i+1-j} \implies 0 < k_j \varphi^{-j} < \varphi^{2i+1-2j} \le \varphi^{-1} < 1$, where $2i + 1 - 2j \le -1$ since $j \ge i + 1$.

**Step 2 (Exact location of $N$).** Writing $k \varphi^m = k L_m - (-1)^m k \varphi^{-m}$:
- For $j$: since $0 < k_j \varphi^{-j} < \varphi^{-1} < 1$,
  - if $j$ is odd, then $k_j \varphi^j = k_j L_j + k_j \varphi^{-j} \in (k_j L_j, k_j L_j + \varphi^{-1})$, so $N = k_j L_j$;
  - if $j$ is even, then $k_j \varphi^j = k_j L_j - k_j \varphi^{-j} \in (k_j L_j - \varphi^{-1}, k_j L_j)$, so $N = k_j L_j - 1$.
  In both cases, $k_j L_j - N \in \{0, 1\}$.
- For $i$: since $0 < k_i \varphi^{-i} < \varphi < 2$,
  - if $i$ is odd, $k_i \varphi^i \in (k_i L_i, k_i L_i + 2)$, so $k_i L_i - N \in \{-1, 0\}$;
  - if $i$ is even, $k_i \varphi^i \in (k_i L_i - 2, k_i L_i)$, so $k_i L_i - N \in \{1, 2\}$.
  In both cases, $-1 \le k_i L_i - N \le 2$.

**Step 3 (Parity and size of the difference in $\mathbb{Z}[\sqrt{5}]$).** Define integers

$$
t = k_i L_i - k_j L_j, \qquad u = k_i F_i - k_j F_j.
$$

Then $2(k_i \varphi^i - k_j \varphi^j) = t + u \sqrt{5}$. From Step 2, $t = (k_i L_i - N) - (k_j L_j - N) \in \{-2, -1, 0, 1, 2\}$. Since $L_m \equiv F_m \pmod{2}$ for every $m$, we have $t \equiv u \pmod{2}$. Furthermore, because both $k_i \varphi^i$ and $k_j \varphi^j$ lie in $(N, N+1)$, their difference lies in $(-1, 1)$, so

$$
-2 < t + u \sqrt{5} < 2.
$$

Finally, $(t, u) \ne (0, 0)$: otherwise $k_i L_i = k_j L_j$ and $k_i F_i = k_j F_j$, giving $k_i(L_i F_j - F_i L_j) = 0$; by the Lucas-Fibonacci cross-product identity $L_i F_j - F_i L_j = 2(-1)^i F_{j-i} \ne 0$ (as $j > i$), contradicting $k_i \ge 1$.

**Step 4 (Elimination of all five values of $t$).**
- **$t = 0$:** $-2 < u \sqrt{5} < 2 \implies 5 u^2 < 4 \implies u = 0$, contradicting $(t, u) \ne (0, 0)$.
- **$t = 2$:** $-4 < u \sqrt{5} < 0 \implies u < 0$ and $5 u^2 < 16 \implies u = -1$, contradicting $u \equiv t \equiv 0 \pmod{2}$.
- **$t = -2$:** $0 < u \sqrt{5} < 4 \implies u > 0$ and $5 u^2 < 16 \implies u = 1$, contradicting $u \equiv t \equiv 0 \pmod{2}$.
- **$t = 1$:** $-3 < u \sqrt{5} < 1 \implies u \le 0$ and $5 u^2 < 9 \implies u \in \{0, -1\}$; since $u \equiv 1 \pmod{2}$, we must have $u = -1$. Thus $k_i \varphi^i - k_j \varphi^j = \frac{1 - \sqrt{5}}{2} = -\varphi^{-1}$, and taking the Galois conjugate gives $(-1)^i k_i \varphi^{-i} - (-1)^j k_j \varphi^{-j} = \varphi$.
  - If $j$ is even, then $(-1)^i k_i \varphi^{-i} = \varphi + k_j \varphi^{-j} > \varphi$, contradicting $k_i \varphi^{-i} < \varphi$.
  - If $j$ is odd, then $N = k_j L_j$ and $k_j \varphi^j = N + k_j \varphi^{-j} < N + \varphi^{-1}$, whence $k_i \varphi^i = k_j \varphi^j - \varphi^{-1} < N$, contradicting $N < k_i \varphi^i$.
- **$t = -1$:** $-1 < u \sqrt{5} < 3 \implies u \ge 0$ and $5 u^2 < 9 \implies u \in \{0, 1\}$; since $u \equiv 1 \pmod{2}$, we must have $u = 1$. Thus $k_i \varphi^i - k_j \varphi^j = \frac{-1 + \sqrt{5}}{2} = \varphi^{-1}$, and taking the Galois conjugate gives $(-1)^i k_i \varphi^{-i} - (-1)^j k_j \varphi^{-j} = -\varphi$.
  - If $j$ is odd, then $(-1)^i k_i \varphi^{-i} = -\varphi - k_j \varphi^{-j} < -\varphi$, contradicting $k_i \varphi^{-i} < \varphi$.
  - If $j$ is even, then $N = k_j L_j - 1$ and $k_j \varphi^j = N + 1 - k_j \varphi^{-j} > N + 1 - \varphi^{-1}$, whence $k_i \varphi^i = k_j \varphi^j + \varphi^{-1} > N + 1$, contradicting $k_i \varphi^i < N + 1$.

Every case leads to a contradiction, so $N \ge L_{2i+1}$. $\square$

## 4. Exact Occurrence Set of Odd Lucas Numbers

**Proposition 3 (Proposition 10 of Ashburn).** *For every odd integer $m \ge 3$,*

$$
\mathcal{M}(L_m) = \{i \text{ odd} : 1 \le i \le (m-1)/2\} \cup \{m\}.
$$

**Proof.**
1. **$i = m$:** Since $m \ge 3$ is odd, $1 \cdot \varphi^m = L_m + \varphi^{-m} \in (L_m, L_m + 1)$, so $L_m \in R_m$.
2. **Odd $i$ with $1 \le i \le (m-1)/2$:** Here $m - i$ is even and $m - 2i \ge 1$. Taking $k = L_{m-i} \ge 1$,

$$
L_{m-i} \varphi^i = (\varphi^{m-i} + \varphi^{-(m-i)}) \varphi^i = \varphi^m + \varphi^{-(m-2i)} = L_m + \varphi^{-m} + \varphi^{-(m-2i)}.
$$

Since $0 < \varphi^{-m} + \varphi^{-(m-2i)} \le \varphi^{-3} + \varphi^{-1} = 1 - \varphi^{-4} < 1$, we have $L_m < L_{m-i} \varphi^i < L_m + 1$, so $L_m \in R_i$.
3. **$i > m$:** Since $m \ge 3$, $\varphi^i \ge \varphi^{m+1} = \varphi^m + \varphi^{m-1} > L_m + \varphi^2 > L_m + 1$, so $k \varphi^i > L_m + 1$ for all $k \ge 1$; hence $L_m \notin R_i$.
4. **$(m-1)/2 < i < m$:** If $L_m \in R_i$, then $L_m \in R_i \cap R_m$, so Theorem 2 gives $L_m \ge L_{2i+1}$, forcing $m \ge 2i + 1$, a contradiction.
5. **Even $i$ with $2 \le i \le (m-1)/2$:** Here $m - i$ is odd and $1 \le m - 2i < m$, so

$$
L_{m-i} \varphi^i = (\varphi^{m-i} - \varphi^{-(m-i)}) \varphi^i = L_m + \varphi^{-m} - \varphi^{-(m-2i)} < L_m,
$$

while

$$
(L_{m-i} + 1)\varphi^i = L_m + \varphi^{-m} + (\varphi^i - \varphi^{-(m-2i)}) > L_m + (\varphi^2 - \varphi^{-1}) = L_m + 2 > L_m + 1.
$$

Thus no integer $k$ satisfies $L_m < k \varphi^i < L_m + 1$, so $L_m \notin R_i$. $\square$

## 5. Proof of Ashburn's Conjecture 15

**Theorem 4 (Ashburn's Conjecture 15).** *For every integer $v \ge 2$, the least positive integer $N$ with $a(N) = v$ (and indeed with $a(N) \ge v$) is $L_{4v-5}$.*

**Proof.** Let $v \ge 2$. By Proposition 3 with $m = 4v - 5$ (which is odd and $\ge 3$),

$$
\mathcal{M}(L_{4v-5}) = \{1, 3, 5, \dots, 2v - 3\} \cup \{4v - 5\},
$$

which has cardinality $(v - 1) + 1 = v$; thus $a(L_{4v-5}) = v$.

Now let $N \ge 1$ be any integer with $a(N) \ge v$, and let $m_1 < m_2 < \dots < m_v$ be $v$ elements of $\mathcal{M}(N)$. Since $m_1 \ge 1$ and $m_{r+1} \ge m_r + 2$ for each $1 \le r < v$ by Lemma 1, induction gives $m_r \ge 2r - 1$ for all $1 \le r \le v$. In particular, $m_{v-1} \ge 2(v-1) - 1 = 2v - 3$. Since $N \in R_{m_{v-1}} \cap R_{m_v}$ with $1 \le m_{v-1} < m_v$, Theorem 2 gives

$$
N \ge L_{2 m_{v-1} + 1} \ge L_{2(2v - 3) + 1} = L_{4v - 5}. \qquad \square
$$
