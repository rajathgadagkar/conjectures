# Affirmative Resolution of Open Problem 5.1 of Gaiser and Zavhorodko (`arXiv:2612.02949v1`)

## Problem Statement

Let $\mathbb{N} = \{1, 2, \dots\}$ and $[a, b] = \{x \in \mathbb{N} : a \le x \le b\}$. For integers $k, \ell \ge 2$, define the equations
$$\mathcal{L}_k : x_1 + x_2 + \dots + x_k = x_{k+1}, \qquad \mathcal{U}_\ell : \frac{1}{x_1} + \frac{1}{x_2} + \dots + \frac{1}{x_\ell} = \frac{1}{x_{\ell+1}},$$
where variables need not be distinct. The off-diagonal Rado number $f(\mathcal{L}_k, \mathcal{U}_\ell)$ is the least positive integer $n$ such that every 2-coloring $\Delta : [1, n] \to \{R, B\}$ yields either a monochromatic Red solution to $\mathcal{L}_k$ or a monochromatic Blue solution to $\mathcal{U}_\ell$.

In *Off-diagonal Rado numbers for equations with unit fractions* (`arXiv:2612.02949v1`, December 2026), Collier Gaiser and Mykyta Zavhorodko proved $f(\mathcal{L}_k, \mathcal{U}_\ell) \ge k\ell + k - 1$ for $k \le \ell$ (Theorem 4.1) and $f(\mathcal{L}_k, \mathcal{U}_\ell) \le 3k\ell$ for $k \ge 4$ and $\ell \ge k^2$ (Theorem 4.4), and posed:

> **Open Problem 5.1.** *Let $k \in \mathbb{N} \setminus \{1\}$. Is it true that $f(\mathcal{L}_k, \mathcal{U}_\ell) \le (k+1)\ell$ for all sufficiently large $\ell$?*

## Main Theorem

**Theorem.** *For every integer $k \ge 2$ and every integer $\ell \ge k^3 + 12k^2 + 10$,*
$$f(\mathcal{L}_k, \mathcal{U}_\ell) \le (k+1)\ell.$$

Combined with Theorem 4.1 of Gaiser and Zavhorodko, this pins down the asymptotic growth for every fixed $k \ge 2$ to the narrow strip
$$k\ell + k - 1 \le f(\mathcal{L}_k, \mathcal{U}_\ell) \le (k+1)\ell \qquad (\ell \ge k^3 + 12k^2 + 10).$$

---

## Proof

Fix $k \ge 2$ and $\ell \ge k^3 + 12k^2 + 10$, set $N = (k+1)\ell$, and suppose for contradiction that $\Delta : [1, N] \to \{R, B\}$ avoids both a Red $\mathcal{L}_k$ and a Blue $\mathcal{U}_\ell$.

### Section 1: Four Elementary Unit-Fraction Lemmas

All Blue $\mathcal{U}_\ell$ obstructions used in the proof have at most two distinct denominators on the left-hand side:

1. **1-Term Identity.** For any $b \ge 1$ with $b\ell \le N$, $\frac{\ell}{b\ell} = \frac{1}{b}$, so $b$ and $b\ell$ cannot both be Blue.
2. **Symmetric Shift Lemma.** Suppose $b \in B$ ($b \ge 1$), $1 \le m < \ell$, $m \equiv \ell \pmod 2$, and $b(\ell + m) \le N$. Then
   $$\frac{(\ell - m)/2}{b(\ell - m)} + \frac{(\ell + m)/2}{b(\ell + m)} = \frac{1}{2b} + \frac{1}{2b} = \frac{1}{b},$$
   so $b(\ell - m)$ and $b(\ell + m)$ cannot both be Blue. In particular, if there exist $k - 1$ Red integers $r_1, \dots, r_{k-1} \in [1, N]$ summing to $b m$, then $b\ell \in R$ (from $b \in B$) forces both $b(\ell - m) \in B$ and $b(\ell + m) \in B$ via $\mathcal{L}_k$, a contradiction.
3. **Unified 2-Term Identity.** For any positive integers $q, v, u, a$ with $u a < \ell$, $q v (u+v) a \le N$, and $q(u+v)(\ell - u a) \le N$:
   $$\frac{u a}{q v (u+v) a} + \frac{\ell - u a}{q (u+v) (\ell - u a)} = \frac{u}{q v (u+v)} + \frac{v}{q v (u+v)} = \frac{1}{q v}.$$
   Hence if $q v \in B$, then $q v (u+v) a$ and $q(u+v)(\ell - u a)$ cannot both be Blue. Key specializations:
   - $(q, v, u) = (1, 1, 1)$: if $1 \in B$, then $2a$ and $2(\ell - a)$ cannot both be Blue.
   - $(q, v, u) = (1, 1, 2)$: if $1 \in B$, then $3a$ and $3(\ell - 2a)$ cannot both be Blue.
   - $(q, v, u) = (1, 2, 1)$: if $2 \in B$, then $6a$ and $3(\ell - a)$ cannot both be Blue.
   - $(q, v, u) = (1, 3, 1)$: if $3 \in B$, then $12a$ and $4(\ell - a)$ cannot both be Blue.
   - $(q, v, u) = (3, 1, 1)$: if $3 \in B$, then $6a$ and $6(\ell - a)$ cannot both be Blue.
4. **Doubling Identity and Even-Straddle Lemma ($1 \in R$, $2 \in B$).** For any integer $x$ with $\ell < x < 2\ell$ and $2x \le N$:
   $$\frac{x - \ell}{x} + \frac{2\ell - x}{2x} = \frac{2(x-\ell) + (2\ell - x)}{2x} = \frac{x}{2x} = \frac{1}{2},$$
   so if $2 \in B$, then $x$ and $2x$ cannot both be Blue. Consequently (**Even-Straddle Lemma**): if $1 \in R$, $2 \in B$, and $R_0 \in [2\ell + k + 1, N - (k-1)]$ satisfies $R_0 + (k-1) < 4\ell$ and $R_0 \equiv k - 1 \pmod 2$, then $R_0 \in B$. Indeed, if $R_0 \in R$, then $(k-1)\cdot 1$ forces $R_0 - (k-1)$ and $R_0 + (k-1)$ to be both even and Blue; setting $x_1 = (R_0 - (k-1))/2$ and $x_2 = (R_0 + (k-1))/2$ gives $\ell < x_1 < x_2 < 2\ell$, so the Doubling Identity forces $x_1, x_2 \in R$, yielding the Red $\mathcal{L}_k$ solution $(k-1)\cdot 1 + x_1 = x_2$, a contradiction.

---

### Section 2: Case 1 ($\Delta(1) = B$)

From $1 \in B$, the 1-Term Identity gives $\ell \in R$, whence $k\ell \in B$ (via $k \cdot \ell$), so $k \in R$ (1-Term Identity), and $k^2 \in B$ (via $k \cdot k$).

- **Subcase 1A ($\ell$ even).** Since $m = (k-1)k$ is even and $1 \le m < k^2 < \ell$, the Symmetric Shift Lemma at $b = 1$ using $k-1$ copies of $k \in R$ gives an immediate contradiction.

- **Subcase 1B ($\ell$ odd, $k$ odd).** For any even $r \in [1, \ell - k^2]$, the sum $m = (k-2)k + r$ of $k-2$ copies of $k$ and $r$ is odd and satisfies $1 \le m < \ell$. By the Symmetric Shift Lemma at $b = 1$, every even integer in $[1, \ell - k^2]$ is Blue. In particular, $2 \in B$ (so $2\ell \in R$) and $2a = (k-1)k \in B$ where $a = (k-1)k/2$. By the Unified 2-Term Identity $(q, v, u) = (1, 1, 1)$, $2(\ell - a) \in R$. Then $(k-1)k + 2(\ell - a) = 2\ell$ is a Red $\mathcal{L}_k$, a contradiction.

- **Subcase 1C ($\ell$ odd, $k$ even).** By the same Symmetric Shift argument with $m = (k-2)k + r$, every **odd** integer in $[1, \ell - k^2]$ is Blue. In particular, $3 \in B$ (so $3\ell \in R$), and for every odd $a \ge 1$ with $3a \le \ell - k^2$, $3a \in B$ forces $3(\ell - 2a) \in R$ via $(q, v, u) = (1, 1, 2)$.

  We next produce $r_0 \in R$ with $1 \le r_0 \le 2k^2$ and $6 \mid (k-1)r_0$:
  - If $6 \mid (k-1)k$ (i.e., $k \equiv 0, 4 \pmod 6$), take $r_0 = k \in R$.
  - Otherwise $k \equiv 2 \pmod 6$. Since $k^2 \in B$ is even, $m_1 = \ell - k^2$ is odd, so the Symmetric Shift Lemma at $b = 1$ forces $2\ell - k^2 \in R$. Subtracting $(k-1)k$ via $\mathcal{L}_k$ gives $2\ell - (2k^2 - k) \in B$. Setting $r_0 = 2k^2 - k$ (which is even, so $m_2 = \ell - r_0$ is odd), a second Symmetric Shift at $b = 1$ forces $r_0 \in R$. Since $k \equiv 2 \pmod 6$, $r_0 = k(2k-1) \equiv 0 \pmod 6$, so $6 \mid (k-1)r_0$.

  Now write $S = (k-1)r_0 = 6q$ (note $S \le 2k^3$, so $3(q+1) + k^2 \le k^3 + k^2 + 3 \le \ell$).
  - If $q$ is odd, then $3(\ell - 2q) \in R$ and $(k-1)r_0 + 3(\ell - 2q) = 3\ell$ is a Red $\mathcal{L}_k$.
  - If $q$ is even, set $a = q + 1$ (odd); then $3(\ell - 2) \in R$ and $3(\ell - 2a) \in R$, and $(k-1)r_0 + 3(\ell - 2a) = 3(\ell - 2)$ is a Red $\mathcal{L}_k$.

---

### Section 3: Case 2 ($\Delta(1) = R$)

Since $1 \in R$, we have $k = k \cdot 1 \in B$. Let $b = \min\{x \ge 1 : \Delta(x) = B\}$; then $2 \le b \le k$ and $\{1, 2, \dots, b-1\} \subseteq R$.

#### Subcase 2A: $b \ge 3$

Because $\{1, 2, \dots, b-1\} \subseteq R$, sums of $k - 1$ elements from $[1, b-1]$ cover every integer in the interval $[k-1, (k-1)(b-1)]$. If this interval contains a multiple $b m$ with $m \ge 1$ and $m \equiv \ell \pmod 2$, then $m < k$, $b m \le k^2 < \ell$, and $b(\ell + m) \le k\ell + \ell = (k+1)\ell$, so the Symmetric Shift Lemma at $b$ yields an immediate contradiction.

Let $m_1 = \lceil (k-1)/b \rceil \ge 1$. If $b(m_1 + 1) \le (k-1)(b-1)$, then one of $m_1, m_1 + 1$ has the same parity as $\ell$ and lies in the interval, closing the proof. Otherwise $(k-1)(b-1) < b(m_1 + 1) \le k + 2b - 2$, which forces either $(b = 4, k = 4)$ or $(b = 3, k \in \{3, 4, 5, 6\})$:
- For $(k, b) \in \{(4, 4), (4, 3), (6, 3)\}$, the interval $[k-1, (k-1)(b-1)]$ explicitly contains both an even and an odd multiple of $b$ (namely $m \in \{1, 2\}$ for $k = 4$, and $m \in \{2, 3\}$ for $(6, 3)$), so Symmetric Shift still closes both parities of $\ell$.
- **$(k, b) = (3, 3)$ ($1, 2 \in R$, $3 \in B$, $N = 4\ell$):** Using $(q, v, u) = (1, 3, 1)$ at $b = 3$ (so $12a$ and $4(\ell - a)$ cannot both be Blue):
  1. $1 + 1 + 2 = 4 \in B \implies 4\ell \in R$.
  2. $2 + 2 + 4(\ell - 1) = 4\ell \implies 4(\ell - 1) \in B \implies 12 \in R$.
  3. $12 + 12 + 12 = 36 \in B \implies 4(\ell - 3) \in R$.
  4. $2 + 2 + 4(\ell - 3) = 4(\ell - 2) \in B \implies 24 \in R$, and $2 + 2 + 4(\ell - 4) = 4(\ell - 3) \implies 4(\ell - 4) \in B \implies 48 \in R$.
  5. Then $12 + 12 + 24 = 48$ is a Red $\mathcal{L}_3$, contradiction.
- **$(k, b) = (5, 3)$ ($1, 2 \in R$, $3 \in B$, $N = 6\ell$):**
  1. $1 + 1 + 1 + 1 + 2 = 6 \in B \implies 6\ell \in R$.
  2. $1 + 1 + 2 + 2 + 6(\ell - 1) = 6\ell \implies 6(\ell - 1) \in B$.
  3. Then $\frac{1}{6} + \frac{\ell - 1}{6(\ell - 1)} = \frac{1}{3}$ is a Blue $\mathcal{U}_\ell$, contradiction.

#### Subcase 2B: $b = 2$ ($1 \in R$, $2 \in B$)

By the Symmetric Shift Lemma at $b = 2$ with $(k - 2)$ copies of $1$ plus $r$, every integer $r \in [1, \ell - k]$ satisfying $k - 2 + r \equiv 2\ell \pmod 4$ is Blue. Furthermore, by the Unified 2-Term Identity $(q, v, u) = (1, 2, 1)$, for every $1 \le a < \ell$ with $6a \le N$, $6a$ and $3(\ell - a)$ cannot both be Blue.

- **If $k$ is even:** Choose $p_0 \in \{0, 1\}$ with $k - 2 + 6p_0 \equiv 2\ell \pmod 4$. Then for every $a \ge 1$ with $a \equiv p_0 \pmod 2$ and $6a + k \le \ell$, we have $6a \in B$ and hence $3(\ell - a) \in R$.
  - If $\ell - p_0$ is odd, pick $a \in \{k, k + 1\}$ with $a \equiv p_0 \pmod 2$. Then $R_0 = 3(\ell - a) \in R$ is odd and lies in $[2\ell + k + 1, 3\ell - (k-1)]$, contradicting the Even-Straddle Lemma.
  - If $\ell - p_0$ is even, pick $a_0 \in \{k, k + 1\}$ with $a_0 \not\equiv p_0 \pmod 2$ (so $\ell - a_0$ is odd) and $a_1 \in \{1, 2\}$ with $a_1 \equiv p_0 \pmod 2$. By the Even-Straddle Lemma, $3(\ell - a_0) \in B$, forcing $6a_0 \in R$. Setting $a_2 = a_1 + 2(k-1)a_0$, we have $a_2 \equiv p_0 \pmod 2$ and $6a_2 + k \le 12k^2 + k + 12 \le \ell$, so both $3(\ell - a_1) \in R$ and $3(\ell - a_2) \in R$. Then $(k-1)(6a_0) + 3(\ell - a_2) = 3(\ell - a_1)$ is a Red $\mathcal{L}_k$, a contradiction.

- **If $k$ is odd (so $k \ge 3$ and $4\ell \le N$):**
  - If $(k - 1)/2 \equiv \ell \pmod 2$, then the Symmetric Shift Lemma at $b = 2$ with $m = (k-1)/2$ using $k - 1$ copies of $1 \in R$ gives an immediate contradiction.
  - Otherwise $(k-1)/2 \not\equiv \ell \pmod 2$.
    - If $\ell$ is even, then $k - 2 + 3 = k + 1 \equiv 2\ell \pmod 4$ forces $3 \in B$, hence $3\ell \in R$. Since $3\ell$ is even and $3\ell + (k-1) < 4\ell \le N$, this contradicts the Even-Straddle Lemma.
    - If $\ell$ is odd, then both $3(\ell - 1)$ and $3(\ell - k)$ are even and lie in $[2\ell + k + 1, 4\ell - (k-1)]$, so the Even-Straddle Lemma forces $3(\ell - 1) \in B$ and $3(\ell - k) \in B$. By $(q, v, u) = (1, 2, 1)$, this forces $6 \in R$ and $6k \in R$, yielding the Red $\mathcal{L}_k$ solution $6 + \dots + 6 = 6k$, a contradiction. $\square$
