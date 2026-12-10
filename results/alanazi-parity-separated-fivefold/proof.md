# Proof of Conjecture 10.3 (First Part) of Alanazi–Kalita–Mahanta–Saikia

**Source:** Abdulaziz M. Alanazi, Gitartha Kalita, Pankaj Jyoti Mahanta, and Manjil P. Saikia, *Inequalities and Parity Biases involving Partitions with Parts Separated by Parity*, `arXiv:2611.38934v1` (November 28, 2026), Conjecture 10.3 (first part).

**Author:** Rajath Gadagkar

---

## Theorem Statement

In **Convention (A)** (non-unitary partitions with all parts $\ge 2$):
- $`Q_{eu}^{od,\mathrm{(A)}}(n)`$ is the set of partitions of $n$ into parts $\ge 2$ whose even parts are unrestricted, whose odd parts are distinct and strictly larger than all even parts, and where pure-even partitions are included; its size is $`q_{eu}^{od}(n)`$.
- $`Q_{od}^{eu,\mathrm{(A)}}(n)`$ is the set of partitions of $n$ into parts $\ge 2$ whose odd parts are distinct ($\ge 3$), whose even parts are unrestricted and strictly larger than all odd parts, and which contain at least one odd part; its size is $`q_{od}^{eu}(n)`$.

**Theorem.** *In Convention (A), for every integer $m \ge 1$,*

$$q_{eu}^{od}(2m) > 5\,q_{od}^{eu}(2m).$$

---

## Step 1: Reduction via Theorem 1.7 and Remark 10.4

Let $P(m)$ be the set of unrestricted partitions of $m$ ($|P(m)| = p(m)$) and $`P_2(m)`$ be the set of partitions of $m$ with all parts $\ge 2$ ($`|P_2(m)| = p_2(m) = p(m) - p(m-1)`$ for $m \ge 1$).

By Theorem 1.7 and Remark 10.4 of Alanazi–Kalita–Mahanta–Saikia (`arXiv:2611.38934v1`), the pure-even partitions of $2m$ contribute $p(m)$ to $`q_{eu}^{od}(2m)`$, while the staircase transfer embeds $`Q_{od}^{eu,\mathrm{(A)}}(2m)`$ into the subset of $`Q_{eu}^{od,\mathrm{(A)}}(2m)`$ containing at least one odd part:

$$q_{eu}^{od}(2m) \ge q_{od}^{eu}(2m) + p(m) \qquad (m \ge 1).$$

Therefore, to prove $`q_{eu}^{od}(2m) > 5\,q_{od}^{eu}(2m)`$, it suffices to prove

$$4\,q_{od}^{eu}(2m) < p(m) \qquad \text{for all } m \ge 1.$$

Furthermore, since $`p(m) = p(m - 1) + p_2(m)`$, combining $`q_{od}^{eu}(2m) \le p_2(m)`$ with $`3\,p_2(m) < p(m - 1)`$ immediately gives

$$4\,q_{od}^{eu}(2m) \le 4\,p_2(m) = 3\,p_2(m) + p_2(m) < p(m - 1) + p_2(m) = p(m).$$

---

## Step 2: Explicit Injection $`\Psi_1 : Q_{od}^{eu,\mathrm{(A)}}(2m) \hookrightarrow P_2(m)`$ (All $m \ge 1$)

Every partition in $`Q_{od}^{eu,\mathrm{(A)}}(2m)`$ has an even number $2r \ge 2$ of distinct odd parts $`2a_1 + 1 > \dots > 2a_{2r} + 1 \ge 3`$ and $\ell \ge 0$ even parts $`2b_1 \ge \dots \ge 2b_\ell > 2a_1 + 1`$. Thus $`Q_{od}^{eu,\mathrm{(A)}}(2m)`$ is in exact bijection with pairs $(\mathbf{b}, \mathbf{a})$ where

$$\mathbf{a} = (a_1 > \dots > a_{2r} \ge 1), \qquad \mathbf{b} = (b_1 \ge \dots \ge b_\ell > a_1), \qquad \sum_{j=1}^\ell b_j + \sum_{i=1}^{2r} a_i + r = m.$$

We define $`\Psi_1(\mathbf{b}, \mathbf{a}) \in P_2(m)`$ as follows (writing $\,\|\,$ for concatenation and $`m_2(\lambda)`$ for the multiplicity of $2$):

1. **Case $r = 1$** ($`a_1 > a_2 \ge 1`$, $`\min(\mathbf{b}) \ge a_1 + 1`$):
   $$\Psi_1(\mathbf{b}, (a_1, a_2)) = \mathbf{b} \,\|\, (a_1, a_2 + 1).$$
   Here $`m_2 \in \{0, 1, 2\}`$: $`m_2 = 2`$ iff $`(a_1, a_2) = (2, 1)`$; $`m_2 = 1`$ iff $`a_2 = 1, a_1 \ge 3`$ (with $`\lambda_{L-2} > \lambda_{L-1}`$ whenever $L \ge 3$); and $`m_2 = 0`$ iff $`a_2 \ge 2`$ (where the last part has multiplicity at most $2$ since $`\min(\mathbf{b}) > a_1 \ge a_2 + 1`$).

2. **Case $r \ge 2$:** Set $`d_i = a_i - (2r - i)`$ for $`1 \le i \le 2r`$, so $`d_1 \ge \dots \ge d_{2r} \ge 1`$ and $`\sum a_i + r = \sum d_i + 2r^2`$. Let $`s = \#\{i : d_i \ge 2\} \in \{0, \dots, 2r\}`$. Note $`\min(\mathbf{b}) \ge a_1 + 1 = d_1 + 2r \ge d_1 + 4`$.
   - **Subcase $s = 0$** ($`\mathbf{a} = (2r, \dots, 1)`$):
     $$\Psi_1(\mathbf{b}, \mathbf{a}) = \mathbf{b} \,\|\, ((2r)^{r+1}).$$
     Sum: $`\sum b_j + 2r(r+1) = m`$. Here $`m_2 = 0`$ and the smallest part is even ($2r \ge 4$) with exact multiplicity $r + 1 \ge 3$.
   - **Subcase $r = 2, s = 4$** ($`d_1 \ge d_2 \ge d_3 \ge d_4 \ge 2`$, target tail sum $`d_1 + d_2 + d_3 + d_4 + 8`$):
     - $`d_4 \ge 3`$: $`\mathbf{b} \,\|\, (d_1, d_2, d_3, d_4, 3, 3, 2)`$ ($`m_2 = 1`$, ends in $3, 3, 2$).
     - $`d_4 = 2, d_3 \ge 3`$: $`\mathbf{b} \,\|\, (d_1 + 1, d_2, d_3, 3, 3, 3)`$ ($`m_2 = 0`$, ends in $3, 3, 3$).
     - $`d_4 = d_3 = 2, d_2 \ge 3`$: $`\mathbf{b} \,\|\, (d_1 + 1, d_2 + 1, 4, 4, 2)`$ ($`m_2 = 1`$, ends in $4, 4, 2$).
     - $`d_4 = d_3 = d_2 = 2, d_1 \ge 3`$: $`\mathbf{b} \,\|\, (d_1 + 2, 5, 5, 2)`$ ($`m_2 = 1`$, ends in $5, 5, 2$).
     - $`d = (2, 2, 2, 2)`$: $`\mathbf{b} \,\|\, (4, 4, 4, 4)`$ ($`m_2 = 0`$, exact multiplicity $4$ of $4$).
   - **All other $r \ge 2, s \ge 1$** ($r = 2, s \in \{1, 2, 3\}$ or $r \ge 3, 1 \le s \le 2r$):
     $$\Psi_1(\mathbf{b}, \mathbf{a}) = \mathbf{b} \,\|\, (d_1 + 1, \dots, d_s + 1, 2^{r^2 + r - s}).$$
     Sum: $`\sum_{i=1}^s (d_i + 1) + 2(r^2 + r - s) = \sum_{i=1}^{2r} d_i + 2r^2 = \sum_{i=1}^{2r} a_i + r`$. Here $`m_2 = r^2 + r - s`$ lies in $`\{3, 4, 5\}`$ for $r = 2$ and in $`[r^2 - r, r^2 + r - 1]`$ for $r \ge 3$. Since $`r^2 + r - 1 < (r+1)^2 - (r+1)`$ for all $r \ge 2$, these intervals are strictly disjoint across all $r \ge 2$ and disjoint from $`\{0, 1, 2\}`$.

Every branch has a mutually exclusive signature determined by $`m_2`$ and the final parts, yielding an explicit left-inverse $`\Psi_1^{-1}`$. Hence $`q_{od}^{eu}(2m) \le p_2(m)`$ for all $m \ge 1$.

---

## Step 3: Three-Copy Injection $`\Gamma : \{0, 1, 2\} \times P_2(m) \hookrightarrow P(m - 1)`$ (All $m \ge 66$)

Decompose $P(m - 1)$ into three disjoint regions by $`k = m_1(\mu)`$ and the largest part $> 1$:
- $`A_0(m) = \{\mu \in P(m - 1) : m_1(\mu) \le 1\}`$
- $`A_1(m) = \{\mu \in P(m - 1) : m_1(\mu) \ge 2,\, \max(\mu_{>1}) \le m_1(\mu) + 1\}`$
- $`S(m) = \{\nu \,\|\, (1^k) \in P(m - 1) : k \ge 2,\, \nu \in P_2(m - 1 - k),\, \nu_1 \ge k + 2\}`$

We define $\Gamma(c, \lambda)$ for $`c \in \{0, 1, 2\}`$ and $`\lambda = (\lambda_1 \ge \dots \ge \lambda_\ell \ge 2) \in P_2(m)`$:
- **Copy 0:** $`\Gamma(0, \lambda) = (\lambda_1, \dots, \lambda_{\ell - 1}, \lambda_\ell - 1)`$, a bijection onto $`A_0(m)`$.
- **Copy 1:** For $`\lambda \ne (2^{m/2})`$, $`\Gamma(1, \lambda) = (\lambda_2, \dots, \lambda_\ell, 1^{\lambda_1 - 1})`$, a bijection onto $`A_1(m)`$. For even $m$ and $`\lambda = (2^{m/2})`$, map to $`(m - 16, 2, 2, 1^{11}) \in S(m)`$.
- **Copy 2:** Write $`t = m_2(\lambda)`$ and $`\lambda' = (\lambda_1 \ge \dots \ge \lambda_L)`$ for the parts $\ge 3$. Define $`\Psi_2 : P_2(m) \hookrightarrow S(m)`$ with 11 main branches **B1–B11** (landing in $k \le 6$ or $m_2 \le 1$) and 8 small parametric families **F1–F8** encoded into $`k \in \{7, 8, 9, 10\}`$ and $`m_2(\nu) \in \{2, 3, 4\}`$:
  - **B1** ($`t = 0, \lambda_1 > \lambda_\ell`$): $`(\lambda_\ell - 1, \lambda_{<\ell})`$
  - **B2** ($`t = 2, \lambda_1 \ge 4`$): $`(2, \mathrm{sort}(\lambda'_{<L} \,\|\, (\lambda'_L - 1, 2)))`$
  - **B3** ($`t \ge 3, \lambda_1 \ge 5`$): $`(3, \lambda_{<\ell-1})`$
  - **B4** ($`t = 1, \lambda'_L \ge 5, \lambda_1 > \lambda'_L`$): $`(\lambda'_L - 1, \lambda'_{<L} \,\|\, (2))`$
  - **B5** ($`t = 1, \lambda'_L = 3, \lambda'_{L-1} \in \{3, 4\}, \lambda_1 \ge 6`$): $`(4, \lambda'_{<L})`$
  - **B6** ($`t = 1, \lambda'_L = 3, \lambda'_{L-1} \ge 7`$): $`(5, \mathrm{sort}(\lambda'_{<L-1} \,\|\, (\lambda'_{L-1} - 4, 3)))`$
  - **B7** ($`t = 1, \lambda'_L = 3, \lambda'_{L-1} = 5, \lambda_1 \ge 7`$): $`(5, \lambda'_{<L-1} \,\|\, (2, 2))`$
  - **B8** ($`t = 1, \lambda'_L = 3, \lambda'_{L-1} = 6, \lambda_1 \ge 7`$): $`(5, \lambda'_{<L-1} \,\|\, (3, 2))`$
  - **B9** ($`t = 1, \lambda'_L = 4, \lambda'_{L-1} \in \{4, 5\}, \lambda_1 \ge 7`$): $`(5, \lambda'_{<L})`$
  - **B10** ($`t = 1, \lambda'_L = 4, \lambda'_{L-1} \ge 7, (\lambda_1 \ge 8 \text{ or } L = 2)`$): $`(6, \mathrm{sort}(\lambda'_{<L-1} \,\|\, (\lambda'_{L-1} - 4, 3)))`$
  - **B11** ($`t = 1, \lambda'_L = 4, \lambda'_{L-1} = 6, \lambda_1 \ge 8`$): $`(6, \lambda'_{<L-1} \,\|\, (3, 2))`$
  - **Single-parameter families F1+F2 ($k = 7$), F4 ($k = 8$), F7 ($k = 9$), F8 ($k = 10$):** mapped to $`(k, (m - k - u - 12, u + 3, 2, 2, 2, 2))`$ ($`m_2 = 4`$).
  - **Two-parameter families F3 ($k = 7$), F5 ($k = 8$), F6 ($k = 9$):** mapped to $`(k, (m - k - u - v - 11, u + 3, v + 3, 2, 2))`$ ($`m_2 = 2`$) when $u \ge v$, or $`(k, (m - k - u - v - 13, v + 3, u + 3, 2, 2, 2))`$ ($`m_2 = 3`$) when $u < v$.

All part-ordering and $S(m)$-membership inequalities ($`p_1 \ge \max(u, v) + 3`$ and $`p_1 \ge k + 2`$) hold unconditionally for all $m \ge 66$ (the tightest threshold is F1, requiring $2(m/3) + 22 \le m \iff m \ge 66$). The partition $`(m - 17, 2, 2, 1^{12}) \in S(m)`$ has $(k, m_2) = (12, 2)$ and is strictly outside $`\mathrm{im}(\Gamma)`$, proving $`3\,p_2(m) < p(m - 1)`$ for every $m \ge 66$.

---

## Step 4: Finite Range $1 \le m \le 65$

Exact dynamic programming verifies $`4\,q_{od}^{eu}(2m) < p(m)`$ and $`q_{eu}^{od}(2m) > 5\,q_{od}^{eu}(2m)`$ for every $1 \le m \le 65$ (and checked through $m = 200$ in `verify.py`). Combining Steps 1–4 establishes $`q_{eu}^{od}(2m) > 5\,q_{od}^{eu}(2m)`$ for all $m \ge 1$.
