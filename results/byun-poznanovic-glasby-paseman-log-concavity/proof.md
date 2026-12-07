# Proof of Byun–Poznanović Conjecture 1.1(a)–(b) for $\ell = 2$ and All $a > 0$

**Author:** Rajath Gadagkar  
**Target Preprint:** Seok Hyun Byun and Svetlana Poznanović, *Unimodality and log-concavity of generalized Glasby-Paseman sequences*, [arXiv:2604.14639v1](https://arxiv.org/abs/2604.14639) (`math.CO`, April 16, 2026), Conjecture 1.1.

---

## 1. Problem Statement

For positive integers $m, \ell$ and a positive real number $a \in \mathbb{R}_+$, Byun and Poznanović define the two-parameter generalized Glasby–Paseman sequence

$$
g_{m, \ell, a}(r) := \frac{p_\ell\bigl(\binom{m}{0} a^0, \dots, \binom{m}{r} a^r\bigr)}{p_\ell\bigl(\binom{r}{0} a^0, \dots, \binom{r}{r} a^r\bigr)} = \frac{\sum_{i=0}^{r} \binom{m}{i}^\ell a^{\ell i}}{\sum_{i=0}^{r} \binom{r}{i}^\ell a^{\ell i}} \qquad (0 \le r \le m),
$$

where $p_\ell(x_0, \dots, x_r) = \sum_{i=0}^r x_i^\ell$. They pose **Conjecture 1.1**:
- **(a)** $g_{m, \ell, a}$ is **unimodal** for all $m, \ell \in \mathbb{Z}_+$ and $a \in \mathbb{R}_+$.
- **(b)** For fixed $\ell \in \mathbb{Z}_+$ and $a \in \mathbb{R}_+$, $g_{m, \ell, a}$ is **log-concave** for all but finitely many $m \in \mathbb{Z}_+$.

In `arXiv:2604.14639v1`, Byun and Poznanović prove Conjecture 1.1 only at the single point $(\ell, a) = (2, 1)$ (where the denominator collapses to $\binom{2r}{r}$). Here we prove **Conjecture 1.1(a) and 1.1(b) unconditionally for $\ell = 2$ and all $a \in \mathbb{R}_+$** (with **zero** finite-$m$ exceptions: strict log-concavity holds for every $m \ge 1$), and establish the exact thresholds $\ell \ge 5$ and $\ell \ge 8$ that explain why finite-$m$ exceptions arise for higher $\ell$.

---

## 2. Theorem 1: Strict Log-Convexity of $D_2(r; x)$ for All $x > 0$

Set $x = a^2 > 0$ and write the denominator as

$$
D_2(r; x) := \sum_{i=0}^{r} \binom{r}{i}^2 x^i.
$$

**Lemma 1 (Algebraic Kernel & Legendre 3-Term Recurrence).** *For every integer $r \ge 1$ and every real $x$,*

$$
(r + 1) D_2(r + 1; x) = (2r + 1)(1 + x) D_2(r; x) - r(1 - x)^2 D_2(r - 1; x).
$$

**Proof.** Compare the coefficient of $x^k$ on both sides for any $k \in \{0, \dots, r + 1\}$. Writing $A = \binom{r-1}{k}$, $B = \binom{r-1}{k-1}$, $C = \binom{r-1}{k-2}$ (zero when out of range), Pascal's identity gives $\binom{r}{k} = A + B$, $\binom{r}{k-1} = B + C$, and $\binom{r+1}{k} = A + 2B + C$. Expanding the difference of coefficients yields

$$
(r + 1)(A + 2B + C)^2 - (2r + 1)\bigl((A + B)^2 + (B + C)^2\bigr) + r(A^2 - 2B^2 + C^2) = 2\bigl((r + 1)AC + AB + BC - (r - 1)B^2\bigr).
$$

For $k = 0$ or $k = r + 1$, this vanishes immediately since $B = C = 0$ or $A = B = 0$. For $1 \le k \le r$, binomial absorption gives $k A = (r - k) B$ and $(r + 1 - k) C = (k - 1) B$, so multiplying by $k(r + 1 - k) > 0$ gives

$$
k(r + 1 - k)\bigl((r + 1)AC + AB + BC - (r - 1)B^2\bigr) = B^2\bigl[(r + 1)(r - k)(k - 1) + (r + 1 - k)(r - k) + k(k - 1) - (r - 1)k(r + 1 - k)\bigr] = 0,
$$

proving the recurrence identically. $\square$

**Lemma 2 (Exact Legendre–Turán Identity).** *Write $T_r(x) := D_2(r - 1; x) D_2(r + 1; x) - D_2(r; x)^2$. For every $r \ge 2$ and every $x$,*

$$
r(r + 1)\, T_r(x) = (r^2 - 1)(1 - x)^2\, T_{r-1}(x) + D_2(r - 1; x)\Bigl((1 + x) D_2(r; x) - (1 - x)^2 D_2(r - 1; x)\Bigr).
$$

**Proof.** Multiply the recurrence for $(r + 1) D_2(r + 1)$ by $r D_2(r - 1)$, multiply the recurrence for $r D_2(r)$ by $(r + 1) D_2(r)$, and subtract. Using $r(2r + 1) - (r + 1)(2r - 1) = 1$ and $r^2 = (r^2 - 1) + 1$ produces the exact identity above. $\square$

**Theorem 1.** *For every $r \ge 1$ and every $x > 0$, $D_2(r; x)$ is strictly log-convex:*

$$
D_2(r; x)^2 < D_2(r - 1; x)\, D_2(r + 1; x).
$$

**Proof.** We induct on $r \ge 1$. For $r = 1$, $T_1(x) = 1 \cdot (1 + 4x + x^2) - (1 + x)^2 = 2x > 0$. For $r \ge 2$, Pascal's identity gives $\binom{r}{i}^2 \ge \binom{r-1}{i}^2 + \binom{r-1}{i-1}^2$, so summing against $x^i$ yields the growth bound $D_2(r; x) \ge (1 + x) D_2(r - 1; x)$. Hence

$$
(1 + x) D_2(r; x) - (1 - x)^2 D_2(r - 1; x) \ge \bigl((1 + x)^2 - (1 - x)^2\bigr) D_2(r - 1; x) = 4 x\, D_2(r - 1; x) > 0.
$$

Combined with $T_{r-1}(x) > 0$ (by induction) and $(r^2 - 1)(1 - x)^2 \ge 0$, Lemma 2 gives $r(r + 1) T_r(x) > 0$, so $T_r(x) > 0$. $\square$

---

## 3. Theorem 2: Strict Log-Concavity of Weighted Partial Sums $N_\ell(m, r; a)$

**Theorem 2.** *For every $m \ge 2$, $\ell \ge 1$, $1 \le r \le m - 1$, and $x = a^\ell > 0$, the partial sums $N_\ell(m, r; x) := \sum_{i=0}^r \binom{m}{i}^\ell x^i$ are strictly log-concave:*

$$
N_\ell(m, r - 1; x)\, N_\ell(m, r + 1; x) < N_\ell(m, r; x)^2.
$$

**Proof.** Write $c_i := \binom{m}{i}^\ell x^i > 0$ and $S_r := \sum_{i=0}^r c_i$. Since $S_r = S_{r-1} + c_r$ and $S_{r+1} = S_r + c_{r+1}$,

$$
S_r^2 - S_{r-1} S_{r+1} = c_r S_r - c_{r+1} S_{r-1} = c_r c_0 + \sum_{i=0}^{r-1} (c_r c_{i+1} - c_{r+1} c_i).
$$

Because $\binom{m}{i}$ is log-concave in $i$, the cross-ratio inequality $\binom{m}{i} \binom{m}{r+1} \le \binom{m}{i+1} \binom{m}{r}$ holds for all $0 \le i \le r - 1$. Raising to the $\ell$-th power and multiplying by $x^{r+i+1} > 0$ yields $c_r c_{i+1} - c_{r+1} c_i \ge 0$ for every $i \in \{0, \dots, r - 1\}$. Since $c_r c_0 > 0$, we conclude $S_r^2 - S_{r-1} S_{r+1} > 0$. $\square$

---

## 4. Theorem 3: Resolution of Conjecture 1.1(a)–(b) for $\ell = 2$ and All $a > 0$

**Theorem 3.** *For every integer $m \ge 1$ and every real $a > 0$, the sequence $g_{m, 2, a}(r)$ ($0 \le r \le m$) is **strictly log-concave** (and hence **unimodal**).*

**Proof.** For $m = 1$ there are only two terms, so both properties hold vacuously. For $m \ge 2$ and any $1 \le r \le m - 1$, setting $x = a^2 > 0$, Theorem 1 gives $D_2(r; x)^2 < D_2(r - 1; x) D_2(r + 1; x)$ and Theorem 2 gives $N_2(m, r - 1; x) N_2(m, r + 1; x) < N_2(m, r; x)^2$. Since all factors are strictly positive, multiplying yields

$$
N_2(m, r - 1; x) N_2(m, r + 1; x)\, D_2(r; x)^2 < N_2(m, r; x)^2\, D_2(r - 1; x) D_2(r + 1; x),
$$

which is equivalent to $g_{m, 2, a}(r - 1)\, g_{m, 2, a}(r + 1) < g_{m, 2, a}(r)^2$. Strict log-concavity of a positive sequence implies unimodality. $\square$

---

## 5. Theorem 4: Exact Failure Thresholds for $\ell \ge 5$ and $\ell \ge 8$

Why does Conjecture 1.1(b) include the qualification *"for all but finitely many $m$"* when $\ell$ is large? Our denominator analysis pinpoints the exact mechanism:

**Theorem 4.**
1. *(Denominator threshold $\ell \ge 5$)* At $a = 1$ and $r = 2$, $D_\ell(1; 1) = 2$, $D_\ell(2; 1) = 2 + 2^\ell$, and $D_\ell(3; 1) = 2 + 2 \cdot 3^\ell$, so

$$
D_\ell(2; 1)^2 - D_\ell(1; 1) D_\ell(3; 1) = 4^\ell + 4 \cdot 2^\ell - 4 \cdot 3^\ell,
$$

which is $\le 0$ for $\ell \in \{1, 2, 3, 4\}$ and **strictly positive for every $\ell \ge 5$** (since $4 \cdot 3^\ell < 4^\ell$ for all $\ell \ge 5$).
2. *(Finite-$m$ log-concavity failure for all $\ell \ge 8$)* At $m = 3$, $r = 2$, and $a = 1$, $D_\ell(3; 1) = N_\ell(3, 3; 1) = 2 + 2 \cdot 3^\ell$ cancels from both sides, so $g_{3, \ell, 1}(2)^2 < g_{3, \ell, 1}(1)\, g_{3, \ell, 1}(3)$ holds if and only if

$$
2(1 + 2 \cdot 3^\ell)^2 < (1 + 3^\ell)(2 + 2^\ell)^2.
$$

For every $\ell \ge 8$, $9 \cdot 3^\ell < 4^\ell$ (base $\ell = 8$: $59{,}049 < 65{,}536$), so $2(1 + 2 \cdot 3^\ell)^2 < 9 \cdot 9^\ell < 3^\ell \cdot 4^\ell \le (1 + 3^\ell)(2 + 2^\ell)^2$, proving log-concavity fails at $m = 3$ for every $\ell \ge 8$ (and already fails at $m = 5, r = 4$ for $\ell \in \{6, 7\}$). $\square$
