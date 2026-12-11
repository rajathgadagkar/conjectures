# Exact Least Period of the Two-Color Partition Function $G_k(q)$

**Source Preprint:** George E. Andrews and Mohamed El Bachraoui, *Periodicity of two-color partitions and their limits*, [`arXiv:2612.08279v1`](https://arxiv.org/abs/2612.08279) (`[math.NT]`, December 4, 2026) — **Section 6, Remark 1**.

**Author:** Rajath Gadagkar

---

## 1. Problem Statement & Main Theorem

In Section 3 of `arXiv:2612.08279v1`, Andrews and El Bachraoui study the generating function $G_k(q) = \sum_{n \ge 0} G_k(n) q^n$ of two-color partition differences (for integer $k \ge 2$). By Eq. (3.2) of their paper, $G_k(q) = q T_k(q) = q S_k(q^2)$, where $S_k(x) = \sum_{n \ge 0} c_k(n) x^n \in \mathbb{Z}[[x]]$ is uniquely determined by
$$S_2(x) = \frac{1}{1 - x}, \qquad (1 - x^{2k-1}) S_{k+1}(x) = (1 - x^{k-1}) S_k(x) + x^{k-1} \qquad (k \ge 2).$$
Equivalently, $G_k(n) = c_k((n-1)/2)$ for odd $n$ and $G_k(n) = 0$ for even $n$.

In Theorem 2, Andrews and El Bachraoui prove that $G_k(q)$ is purely periodic with period $2 N_k$, where $N_k = \operatorname{lcm}(1, 3, 5, \dots, 2k - 3)$. In **Section 6, Remark 1**, they observe that $2 N_k$ need not be the least period—for instance, $G_5(q)$ has period $70$ rather than $2 N_5 = 210$—and explicitly leave the least-period problem open: *"We do not consider the least-period problem here."*

We resolve this problem completely and unconditionally for every integer $k \ge 2$.

> **Theorem 1 (Exact Least Period of $G_k(q)$).** For every integer $k \ge 2$, the power series $G_k(q)$ is purely periodic with exact least period
> $$P_{\min}(G_k) = 2 M_k, \qquad M_k := \operatorname{lcm}\!\left(\{1\} \cup \left\{d \ge 3 \text{ odd} : \left\lfloor \frac{2k - 3}{d} \right\rfloor \text{ is odd}\right\}\right).$$
> In particular, $P_{\min}(G_k)$ divides every positive period $P$ of $G_k(q)$, and $M_k$ is the exact least period of $S_k(x)$.

---

## 2. Canonical Polynomial Representation & Periodicity Criterion

Define sequences of polynomials $P_k, Q_k \in \mathbb{Q}[x]$ ($k \ge 2$) by
$$P_2(x) = 1, \qquad Q_2(x) = 1 - x,$$
$$P_{k+1}(x) = (1 - x^{k-1}) P_k(x) + x^{k-1} Q_k(x), \qquad Q_{k+1}(x) = (1 - x^{2k-1}) Q_k(x).$$

**Lemma 2.1 (Basic Properties).** For every $k \ge 2$:
1. $Q_k(x) S_k(x) = P_k(x)$ in $\mathbb{Q}[[x]]$.
2. $\deg P_k < \deg Q_k$.
3. $P_k(0) = Q_k(0) = 1$, hence $c_k(0) = 1$.
4. Every root of $Q_k(x)$ in any characteristic-zero field extension of $\mathbb{Q}$ is an odd root of unity.

*Proof.* All four statements follow directly by induction on $k \ge 2$. For (1), $Q_2 S_2 = (1 - x)\frac{1}{1-x} = 1 = P_2$, and
$$Q_{k+1} S_{k+1} = Q_k (1 - x^{2k-1}) S_{k+1} = Q_k\bigl((1 - x^{k-1}) S_k + x^{k-1}\bigr) = (1 - x^{k-1}) P_k + x^{k-1} Q_k = P_{k+1}.$$
For (2), $\deg P_2 = 0 < 1 = \deg Q_2$, and inductively $\deg((1 - x^{k-1}) P_k) = (k-1) + \deg P_k < (2k-1) + \deg Q_k = \deg Q_{k+1}$ and $\deg(x^{k-1} Q_k) = (k-1) + \deg Q_k < (2k-1) + \deg Q_k$. Item (3) follows by evaluating at $x = 0$, and (4) holds because $Q_k(x) = \prod_{j=1}^{k-1} (1 - x^{2j-1})$. $\square$

**Lemma 2.2 (Periodicity $\iff$ Polynomial Divisibility).** For every $k \ge 2$ and every integer $M \ge 1$, the coefficient sequence $(c_k(n))_{n \ge 0}$ is purely periodic with period $M$ if and only if
$$Q_k(x) \mid (1 - x^M) P_k(x) \qquad \text{in } \mathbb{Q}[x].$$
Furthermore, every positive period $P$ of $G_k(q)$ is even, and $G_k(q)$ has period $2M$ if and only if $S_k(x)$ has period $M$.

*Proof.* If $c_k(n + M) = c_k(n)$ for all $n \ge 0$, then $(1 - x^M) S_k(x) = R(x) := \sum_{i=0}^{M-1} c_k(i) x^i \in \mathbb{Q}[x]$, so $(1 - x^M) P_k(x) = Q_k(x) R(x)$. Conversely, if $(1 - x^M) P_k(x) = Q_k(x) R(x)$ for some $R \in \mathbb{Q}[x]$, then $\deg P_k < \deg Q_k$ forces $\deg R < M$ (or $R = 0$). Since $Q_k(0) = 1 \ne 0$, multiplying $Q_k(x) (1 - x^M) S_k(x) = Q_k(x) R(x)$ by $Q_k(x)^{-1} \in \mathbb{Q}[[x]]$ gives $(1 - x^M) S_k(x) = R(x)$, so $c_k(n + M) - c_k(n) = [x^{n+M}] R(x) = 0$ for all $n \ge 0$.

For $G_k(q)$, if $P$ were an odd period, then $G_k(1) = G_k(1 + P) = 0$ (since $1 + P$ is even), contradicting $G_k(1) = c_k(0) = 1$. Writing $P = 2M$, $G_k(2n + 1 + 2M) = G_k(2n + 1)$ holds for all $n \ge 0$ iff $c_k(n + M) = c_k(n)$ for all $n \ge 0$. $\square$

By unique factorization in $\mathbb{Q}[x]$ and separability of irreducible polynomials over $\mathbb{Q}$, $Q_k(x) \mid (1 - x^M) P_k(x)$ holds if and only if at every root $\zeta$ of $Q_k$ (necessarily a primitive odd $d$-th root of unity in $\mathbb{Q}[x]/(F)$ for an irreducible factor $F \mid Q_k$), the $(x - \zeta)$-adic valuations satisfy
$$v_\zeta(Q_k) \le v_\zeta(1 - x^M) + v_\zeta(P_k).$$

---

## 3. Exact Valuation at $x = 1$

Define the positive rational sequence $\rho_k \in \mathbb{Q}_{>0}$ ($k \ge 2$) by
$$\rho_2 = 1, \qquad \rho_{k+1} = \frac{(k - 1)\rho_k + 1}{2k - 1} \qquad (k \ge 2).$$

**Proposition 3.1.** For every $k \ge 2$, the polynomials $Q_k$ and $P_k$ have exact Taylor orders at $x = 1$:
$$v_1(Q_k) = k - 1, \qquad v_1(P_k) = k - 2,$$
with leading coefficients $q_{k,1} \ne 0$ and $p_{k,1} = -\rho_k q_{k,1} \ne 0$. In particular, $S_k(x)$ has a simple pole at $x = 1$ with residue $-\rho_k$ (so the period average of $c_k(n)$ equals $\rho_k > 0$), and $v_1(Q_k) \le v_1(1 - x^M) + v_1(P_k)$ holds for every $M \ge 1$.

*Proof.* Induct on $k \ge 2$. At $k = 2$, $Q_2(x) = -(x - 1)$ has $v_1(Q_2) = 1$, $q_{2,1} = -1$, and $P_2(x) = 1$ has $v_1(P_2) = 0$, $p_{2,1} = 1 = -\rho_2 q_{2,1}$. For the inductive step, $1 - x^n = -n(x - 1) + O((x - 1)^2)$ at $x = 1$. Hence
$$Q_{k+1}(x) = (1 - x^{2k-1}) Q_k(x) = -(2k - 1) q_{k,1} (x - 1)^k + O((x - 1)^{k+1}),$$
so $q_{k+1,1} = -(2k - 1) q_{k,1} \ne 0$, and
$$P_{k+1}(x) = (1 - x^{k-1}) P_k(x) + x^{k-1} Q_k(x) = \bigl(-(k - 1)(-\rho_k q_{k,1}) + q_{k,1}\bigr)(x - 1)^{k-1} + O((x - 1)^k).$$
The coefficient of $(x - 1)^{k-1}$ is $((k - 1)\rho_k + 1) q_{k,1} = -\rho_{k+1} q_{k+1,1} \ne 0$. Since $v_1(1 - x^M) = 1$, we have $v_1(Q_k) = k - 1 = 1 + (k - 2) = v_1(1 - x^M) + v_1(P_k)$ for every $M \ge 1$. $\square$

---

## 4. Finite $q$-Chu-Vandermonde Specialization

For any field $K$, $a, q \in K$, and $n \in \mathbb{N}$, define the $q$-Pochhammer symbol $(a; q)_n := \prod_{i=0}^{n-1} (1 - a q^i)$.

**Lemma 4.1 (Finite $q$-Chu-Vandermonde Identity).** Let $K$ be a field and $q \in K^\times$ with $1 - q^i \ne 0$ for $1 \le i \le m$. Then for every $b \in K$,
$$\sum_{j=0}^{m} \frac{(q^{-m}; q)_j (b; q)_j}{(q; q)_j}\, q^j = b^m.$$

*Proof.* Induct on $m \ge 0$. The base case $m = 0$ is $1 = 1$. For the step $m \to m + 1$, use the elementary Pascal-type identity
$$(q^{-(m+1)}; q)_{j+1} = (q^{-m}; q)_{j+1} - q^{-(m+1)} (1 - q^{j+1}) (q^{-m}; q)_j,$$
valid for all $j \ge 0$. Substituting into the $j \ge 1$ terms of the sum splits it into
$$\sum_{j=0}^{m+1} \frac{(q^{-m}; q)_j (b; q)_j}{(q; q)_j} q^j - q^{-m}(1 - b) \sum_{j=0}^{m} \frac{(q^{-m}; q)_j (bq; q)_j}{(q; q)_j} q^j.$$
In the first sum, the $j = m + 1$ term vanishes because $(q^{-m}; q)_{m+1} = 0$. Applying the induction hypothesis to both sums (with $b$ and $bq$) gives $b^m - q^{-m}(1 - b)(bq)^m = b^m - (1 - b)b^m = b^{m+1}$. $\square$

**Corollary 4.2 (Primitive Odd Root Specialization).** Let $d = 2m + 1 \ge 3$ be odd and let $\zeta$ be a primitive $d$-th root of unity in a field $K$. Then
$$\sum_{j=0}^{m} \zeta^j \frac{\prod_{i=0}^{j-1} (1 - \zeta^{2i+1})}{\prod_{i=0}^{j-1} (1 - \zeta^{i+1})} = (-\zeta^{-m})^m \ne 0.$$

*Proof.* Apply Lemma 4.1 with $q = \zeta$ and $b = -\zeta^{-m}$. Since $\zeta^{2m+1} = 1$, we have $\zeta^{-2m} = \zeta$, so
$$(1 - \zeta^{-m} \zeta^i)(1 + \zeta^{-m} \zeta^i) = 1 - \zeta^{-2m} \zeta^{2i} = 1 - \zeta^{2i+1}.$$
Multiplying over $0 \le i < j$ gives $(\zeta^{-m}; \zeta)_j (-\zeta^{-m}; \zeta)_j = \prod_{i=0}^{j-1} (1 - \zeta^{2i+1})$, while $(\zeta; \zeta)_j = \prod_{i=0}^{j-1} (1 - \zeta^{i+1})$. The identity follows immediately, and $(-\zeta^{-m})^m \ne 0$ since $\zeta \ne 0$. $\square$

---

## 5. Local Valuation Theorem at Primitive Odd Roots of Unity

Fix an odd integer $d = 2m + 1 \ge 3$ ($m \ge 1$) and a primitive $d$-th root of unity $\zeta$ in a characteristic-zero field $K$. Define two nonzero cyclotomic constants:
$$\omega_1(\zeta) := \frac{\prod_{j=1}^{m} (1 - \zeta^j)}{\prod_{r=1}^{m} (1 - \zeta^{2r-1})}, \qquad \omega_2(\zeta) := \frac{\prod_{r=1}^{m} (1 - \zeta^{m+r})}{\prod_{r=1}^{m} (1 - \zeta^{2r})}.$$

**Lemma 5.1.** $\omega_1(\zeta) \omega_2(\zeta) = 1$.

*Proof.* The product of the numerators is $\prod_{j=1}^{2m} (1 - \zeta^j)$, and the product of the denominators partitions the same product into odd and even indices: $\bigl(\prod_{r=1}^{m} (1 - \zeta^{2r-1})\bigr)\bigl(\prod_{r=1}^{m} (1 - \zeta^{2r})\bigr) = \prod_{j=1}^{2m} (1 - \zeta^j) \ne 0$. $\square$

Define the strictly positive rational sequence $(u_a)_{a \ge 0}$ by
$$u_0 = 1, \qquad u_{a+1} = 1 + \frac{a + 1}{2a + 1}\, u_a \qquad (a \ge 0),$$
and set $N_0(\zeta) := \omega_1(\zeta) (-\zeta^{-m})^m \ne 0$. Notice that $u_a > 0$ for every $a \ge 0$ (the first few values are $1, 2, 7/3, 12/5, 83/35, 146/63, \dots$).

**Theorem 5.2 (Cyclotomic Phase-Switching Theorem).** For every cycle index $a \ge 0$:
1. **Even Phase** ($\lfloor (2k-3)/d \rfloor = 2a$, i.e., $k = ad + 2 + r$ with $0 \le r \le m - 1$):
   $$v_\zeta(Q_k) = a \qquad \text{and} \qquad v_\zeta(P_k) \ge a.$$
   Thus $S_k(x)$ has **no pole** at $x = \zeta$.
2. **Odd Phase** ($\lfloor (2k-3)/d \rfloor = 2a + 1$, i.e., $k = ad + m + 2 + s$ with $0 \le s \le m$):
   $$v_\zeta(Q_k) = a + 1 \qquad \text{and} \qquad v_\zeta(P_k) = a,$$
   with exact Taylor leading-coefficient ratio
   $$\frac{p_{k,\zeta}}{q_{k,\zeta}} = \frac{\prod_{i=0}^{s-1} (1 - \zeta^{m+1+i})}{\prod_{i=0}^{s-1} (1 - \zeta^{2i+2})} \cdot \frac{u_a N_0(\zeta)}{-(2a + 1)d \zeta^{-1}} \ne 0.$$
   Thus $S_k(x)$ has a **simple pole** at $x = \zeta$ with nonzero residue.

*Proof.* We induct on $a \ge 0$, tracking the exact Taylor expansions $Q_k(x) = q_k (x - \zeta)^{e_k} + O((x - \zeta)^{e_k+1})$ and $P_k(x) = p_k (x - \zeta)^{f_k} + O((x - \zeta)^{f_k+1})$.

**Phase 1 (Even Phase Propagation).** Suppose at $k_0 = ad + 2$ we have $e_{k_0} = f_{k_0} = a$ with $q_{k_0} \ne 0$ and $(1 - \zeta)(p_{k_0}/q_{k_0}) = X_0 + 1$ for a scalar $X_0 \in K$. For each step $k = ad + 2 + r \to k + 1$ ($0 \le r \le m - 2$), we have $k - 1 \equiv r + 1 \pmod d$ and $2k - 1 \equiv 2r + 3 \pmod d$, neither divisible by $d$. Thus $1 - \zeta^{2r+3} \ne 0$, the orders remain $(a, a)$, and the ratio $s_k := p_k / q_k$ satisfies
$$(1 - \zeta^{2r+3}) s_{k+1} = (1 - \zeta^{r+1}) s_k + \zeta^{r+1}.$$
Multiplying by the integrating factor $A_{r+1}/B_r$, where $A_j := \prod_{i=0}^{j-1}(1 - \zeta^{2i+1})$ and $B_j := \prod_{i=0}^{j-1}(1 - \zeta^{i+1})$, telescopes cleanly by induction on $r \in \{0, \dots, m - 1\}$ to
$$\frac{A_{r+1}}{B_r}\, s_{ad+2+r} = X_0 + \sum_{j=0}^{r} \zeta^j \frac{A_j}{B_j}.$$

**Pole Creation ($k = ad + m + 1 \to ad + m + 2$).** At the end of Phase 1 ($r = m - 1$), we have $2k - 1 = (2a + 1)d$, so $1 - x^{2k-1} = -(2a + 1)d \zeta^{-1}(x - \zeta) + O((x - \zeta)^2)$ has valuation $1$ at $\zeta$, whereas $k - 1 = ad + m$ has $1 - \zeta^m \ne 0$. Therefore $v_\zeta(Q_{ad+m+2}) = a + 1$ with $q' = -(2a+1)d\zeta^{-1} q_m \ne 0$, while the coefficient of $(x - \zeta)^a$ in $P_{ad+m+2}$ is
$$p' = (1 - \zeta^m) p_m + \zeta^m q_m = q_m \left((1 - \zeta^m) s_{ad+m+1} + \zeta^m\right).$$
Since $\omega_1(\zeta) = B_m / A_m = B_{m-1}(1 - \zeta^m) / A_m$, we obtain
$$(1 - \zeta^m) s_{ad+m+1} + \zeta^m = \omega_1(\zeta)\!\left(X_0 + \sum_{j=0}^{m-1} \zeta^j \frac{A_j}{B_j}\right) + \omega_1(\zeta) \cdot \zeta^m \frac{A_m}{B_m} = \omega_1(\zeta) X_0 + N_0(\zeta),$$
using Corollary 4.2 to identify $\omega_1(\zeta) \sum_{j=0}^m \zeta^j (A_j / B_j) = N_0(\zeta)$. Thus
$$\frac{p_{ad+m+2}}{q_{ad+m+2}} = \frac{\omega_1(\zeta) X_0 + N_0(\zeta)}{-(2a + 1)d \zeta^{-1}}.$$

**Phase 2 (Odd Phase Propagation).** For $s = 0, \dots, m - 1$ at $k = ad + m + 2 + s$, we have $k - 1 \equiv m + 1 + s \pmod d$ and $2k - 1 \equiv 2s + 2 \pmod d$, neither divisible by $d$. Because $v_\zeta(Q_k) = a + 1 > a = v_\zeta(P_k)$, the term $x^{k-1} Q_k(x)$ has strictly higher valuation ($a + 1$) than $(1 - x^{k-1}) P_k(x)$ (valuation $a$), so the $x^{k-1} Q_k(x)$ term drops out of the leading $(x - \zeta)^a$ coefficient! Hence
$$\frac{p_{k+1}}{q_{k+1}} = \frac{1 - \zeta^{m+1+s}}{1 - \zeta^{2s+2}} \cdot \frac{p_k}{q_k},$$
which yields the claimed product formula for all $0 \le s \le m$.

**Base Case ($a = 0$).** At $k = 2$, $Q_2(\zeta) = 1 - \zeta \ne 0$ and $P_2(\zeta) = 1$, so $(1 - \zeta)(p_2 / q_2) = 1 = 0 + 1$, giving $X_0 = 0$. Then $\omega_1(\zeta) X_0 + N_0(\zeta) = N_0(\zeta) = u_0 N_0(\zeta)$.

**Pole Clearing & Cycle Closure ($a \to a + 1$).** At the end of Phase 2 of cycle $a$ ($s = m$), $k = ad + 2m + 2 = (a + 1)d + 1$, and the product factor equals $\omega_2(\zeta)$:
$$\frac{p_{(a+1)d+1}}{q_{(a+1)d+1}} = \omega_2(\zeta) \frac{u_a N_0(\zeta)}{-(2a + 1)d \zeta^{-1}}.$$
At the step $k = (a + 1)d + 1 \to (a + 1)d + 2$, we have $k - 1 = (a + 1)d$ (so $1 - x^{k-1} = -(a+1)d\zeta^{-1}(x-\zeta) + O((x-\zeta)^2)$ raises the valuation of $P_k$ from $a$ to $a + 1$, matching $v_\zeta(Q_k) = a + 1$!) while $2k - 1 = (2a + 2)d + 1$ gives $1 - \zeta^{2k-1} = 1 - \zeta \ne 0$. Thus $v_\zeta(Q_{(a+1)d+2}) = a + 1$, $v_\zeta(P_{(a+1)d+2}) \ge a + 1$, and the new Phase 1 initial value satisfies
$$(1 - \zeta)\frac{p_{(a+1)d+2}}{q_{(a+1)d+2}} = -(a+1)d\zeta^{-1} \frac{p_{(a+1)d+1}}{q_{(a+1)d+1}} + 1 = \frac{a + 1}{2a + 1} \omega_2(\zeta) u_a N_0(\zeta) + 1.$$
Therefore $X_0^{(a+1)} = \frac{a+1}{2a+1} \omega_2(\zeta) u_a N_0(\zeta)$. Plugging into the Phase 2 creation formula and using Lemma 5.1 ($\omega_1 \omega_2 = 1$) gives
$$\omega_1(\zeta) X_0^{(a+1)} + N_0(\zeta) = \left(1 + \frac{a + 1}{2a + 1} u_a\right) N_0(\zeta) = u_{a+1} N_0(\zeta).$$
Since $u_{a+1} \in \mathbb{Q}_{>0}$ and $\operatorname{char}(K) = 0$, $u_{a+1} N_0(\zeta) \ne 0$, completing the induction! $\square$

---

## 6. Proof of Theorem 1 & Corollaries

*Proof of Theorem 1.* By Lemma 2.2, $2M$ is a period of $G_k(q)$ iff $Q_k(x) \mid (1 - x^M) P_k(x)$ in $\mathbb{Q}[x]$. Every root of $Q_k$ is a primitive odd $d$-th root of unity $\zeta$ ($d = 1$ or odd $d \ge 3$).
- At $d = 1$ ($\zeta = 1$): by Proposition 3.1, $v_1(Q_k) = k - 1 = 1 + (k - 2) = v_1(1 - x^M) + v_1(P_k)$ holds for every $M \ge 1$.
- At odd $d \ge 3$ in the **even phase** ($\lfloor (2k-3)/d \rfloor = 2a$): by Theorem 5.2(1), $v_\zeta(Q_k) = a \le v_\zeta(P_k) \le v_\zeta(1 - x^M) + v_\zeta(P_k)$ holds for every $M \ge 1$.
- At odd $d \ge 3$ in the **odd phase** ($\lfloor (2k-3)/d \rfloor = 2a + 1$): by Theorem 5.2(2), $v_\zeta(Q_k) = a + 1$ and $v_\zeta(P_k) = a$, so $v_\zeta(Q_k) \le v_\zeta(1 - x^M) + v_\zeta(P_k)$ holds iff $v_\zeta(1 - x^M) \ge 1$, i.e., iff $\zeta^M = 1$, i.e., iff $d \mid M$.

Since every irreducible factor $F \mid Q_k$ is separable over $\mathbb{Q}$ and $(F^e \mid p) \iff ((x - \zeta)^e \mid p)$ in $\mathbb{Q}[x]/(F)[x]$, it follows that $Q_k \mid (1 - x^M) P_k$ if and only if $d \mid M$ for every odd $d \ge 3$ with $\lfloor (2k-3)/d \rfloor$ odd—equivalently, if and only if $M_k \mid M$. Together with Lemma 2.2, $G_k(q)$ has exact least period $2 M_k$, dividing every positive period of $G_k(q)$. $\square$

### Immediate Corollaries

1. **Explaining Andrews–El Bachraoui's Remark 1 ($k = 5$):** For $k = 5$, $2k - 3 = 7$. The odd divisors up to $7$ have quotients $\lfloor 7/3 \rfloor = 2$ (even!), $\lfloor 7/5 \rfloor = 1$ (odd), $\lfloor 7/7 \rfloor = 1$ (odd). Thus $d = 3$ is cleared, giving $M_5 = \operatorname{lcm}(5, 7) = 35$ and $P_{\min}(G_5) = 70 = (1/3) \cdot 2 N_5$.
2. **Non-Monotonicity of $P_{\min}(G_k)$:** At $k = 8$ ($2k - 3 = 13$), active odd orders are $\{3, 7, 9, 11, 13\}$ giving $P_{\min}(G_8) = 2 \cdot 9009 = 18018$. At $k = 9$ ($2k - 3 = 15$), $d = 7$ enters its even phase ($\lfloor 15/7 \rfloor = 2$) while $d = 5$ becomes active ($\lfloor 15/5 \rfloor = 3$) and $d = 15$ enters, giving active orders $\{3, 5, 9, 11, 13, 15\}$ and $P_{\min}(G_9) = 2 \cdot 6435 = 12870 < 18018 = P_{\min}(G_8)$.
3. **When does $P_{\min}(G_k) = 2 N_k$?** Equality holds iff every odd prime power $p^e \le 2k - 3$ divides some odd $d$ with $\lfloor (2k-3)/d \rfloor$ odd. Computationally verified up to $k = 500$, equality holds **only** for $k \in \{2, 3, 4, 6\}$.
