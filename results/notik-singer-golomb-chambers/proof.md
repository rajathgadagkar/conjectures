# Proof of Esther Notik's Conjecture on Chamber Uniqueness of Singer Golomb Rulers

**Author:** Rajath Gadagkar  
**Target Preprint:** Esther Notik, *Golomb rulers with real marks: the real and integer optima agree up to ten marks*, [arXiv:2611.22656v1](https://arxiv.org/abs/2611.22656) (`math.CO`, November 17, 2026), Section 7.

---

## 1. Problem Statement

A **real $1$-separated ruler** with $n$ marks is a real sequence $0 = x_1 < x_2 < \dots < x_n$ such that:
1. $x_j - x_i \ge 1$ for every $1 \le i < j \le n$, and
2. $\lvert (x_j - x_i) - (x_\ell - x_k) \rvert \ge 1$ for all distinct pairs $\{i, j\} \neq \{k, \ell\}$ with $i < j$ and $k < \ell$.

Fixing the total ordering $(i_1, j_1) \prec (i_2, j_2) \prec \dots \prec (i_M, j_M)$ of all $M = \binom{n}{2}$ pairwise differences cuts the feasible region into finitely many polyhedral **chambers**. In gap coordinates $g_t = x_{t+1} - x_t$ ($1 \le t \le n - 1$), each difference is $d_r(g) = \mathbf{1}_{I_r} \cdot g$ where $I_r = \{i_r, \dots, j_r - 1\}$, and the chamber $C$ is defined by the $M$ linear inequalities

$$
A_1 \cdot g := \mathbf{1}_{I_1} \cdot g \ge 1, \qquad A_r \cdot g := (\mathbf{1}_{I_r} - \mathbf{1}_{I_{r-1}}) \cdot g \ge 1 \quad (2 \le r \le M).
$$

The **length** of $x$ is $x_n - x_1 = \sum_{t=1}^{n-1} g_t = (1, \dots, 1) \cdot g$.

For any prime power $m$, Singer's theorem produces a cyclic $(q, m+1, 1)$ **perfect difference set** $D \subset \mathbb{Z}/q\mathbb{Z}$ with $q = m^2 + m + 1$: every nonzero residue modulo $q$ is uniquely represented as $d_j - d_i \pmod q$ ($d_i, d_j \in D$). The same holds for every coprime multiplier $t \cdot D$ ($\gcd(t, q) = 1$). Cutting $\mathbb{Z}/q\mathbb{Z}$ at the **largest cyclic gap** $G$ between consecutive elements of $t \cdot D$ and shifting the mark immediately after $G$ to $0$ yields an integer Golomb ruler $0 = a_1 < a_2 < \dots < a_n = q - G$ ($n = m + 1$), called a **Singer ruler**.

**Conjecture (Notik, `arXiv:2611.22656v1`, Section 7):**
> *For every prime power $m$ and every coprime multiplier $t$, every Singer ruler (cut at its largest gap) is the unique shortest point of its own real chamber.*

Notik verified this computationally via exact LP dual certificates for all prime powers $m \le 103$ ($24{,}450$ distinct rulers, up to $104$ marks). We prove the conjecture unconditionally for **all** prime powers $m$—and in fact for every cyclic $(q, n, 1)$ planar difference set and every **gap-complete** Golomb ruler—together with an explicit closed-form positive integer LP dual certificate.

---

## 2. Theorem A: Gap-Complete Chamber Uniqueness

Let $0 = a_1 < a_2 < \dots < a_n$ ($n \ge 2$) be an integer Golomb ruler with difference set $\Delta(a) = \{a_j - a_i : 1 \le i < j \le n\}$, internal gaps $g_t^{\ast} = a_{t+1} - a_t$ ($1 \le t \le n - 1$), and maximum internal gap $g_{\mathrm{int}} = \max_{1 \le t \le n - 1} g_t^{\ast}$. Call $a$ **gap-complete** if

$$
\{1, 2, \dots, g_{\mathrm{int}}\} \subseteq \Delta(a).
$$

**Theorem A.** *Let $a = (a_1, \dots, a_n)$ be any gap-complete integer Golomb ruler, and let $x = (x_1, \dots, x_n) \in C(a)$ be any point in its real chamber (in fact, over any linearly ordered abelian group with a unit, such as $\mathbb{R}$, $\mathbb{Q}$, or $\mathbb{Z}$). Then:*
1. $x_n \ge a_n$, *and*
2. $x_n = a_n$ *if and only if* $x_t = a_t$ *for every* $t \in \{1, \dots, n\}$.

**Proof.** Since $a$ is gap-complete, the first $g_{\mathrm{int}}$ differences of $a$ in increasing order are precisely $d_1(a) = 1, d_2(a) = 2, \dots, d_{g_{\mathrm{int}}}(a) = g_{\mathrm{int}}$. For any $x \in C(a)$, the chamber inequalities give $d_1(x) \ge 1$ and $d_{r+1}(x) - d_r(x) \ge 1$ for $1 \le r < g_{\mathrm{int}}$. By induction on $r \in \{1, \dots, g_{\mathrm{int}}\}$,

$$
d_r(x) \ge r \qquad (1 \le r \le g_{\mathrm{int}}).
$$

For every internal gap index $t \in \{1, \dots, n - 1\}$, its integer length $r_t := g_t^{\ast} = a_{t+1} - a_t$ satisfies $1 \le r_t \le g_{\mathrm{int}}$, so $(t, t+1)$ is the unique pair realizing difference $r_t$ in $a$. Thus

$$
x_{t+1} - x_t = d_{r_t}(x) \ge r_t = a_{t+1} - a_t \qquad \text{for every } t = 1, \dots, n - 1.
$$

Summing over $t = 1, \dots, n - 1$ telescopes to

$$
x_n = x_n - x_1 = \sum_{t=1}^{n-1} (x_{t+1} - x_t) \ge \sum_{t=1}^{n-1} (a_{t+1} - a_t) = a_n - a_1 = a_n.
$$

If $x_n = a_n$, then equality must hold in every summand: $x_{t+1} - x_t = a_{t+1} - a_t$ for all $1 \le t \le n - 1$. Since $x_1 = 0 = a_1$, induction on $t$ yields $x_t = a_t$ for all $1 \le t \le n$. $\square$

---

## 3. Theorem B: Proof of Notik's Conjecture for All Planar Difference Sets & Singer Rulers

**Theorem B.** *Let $D \subset \mathbb{Z}/q\mathbb{Z}$ be any cyclic $(q, n, 1)$ planar difference set ($n \ge 2$), cut at its largest cyclic gap $G$ to form the integer Golomb ruler $0 = a_1 < a_2 < \dots < a_n = q - G$. Then:*
1. *(Strict internal gap bound)* $g_t^{\ast} = a_{t+1} - a_t \le G - 1$ *for every* $t \in \{1, \dots, n - 1\}$.
2. *(Complete prefix)* $\{1, 2, \dots, G - 1\} \subseteq \Delta(a)$.
3. *(Chamber uniqueness — Notik's Conjecture)* $a$ *is gap-complete, and hence is the **unique** shortest point of its real chamber $C(a)$.*

**Proof.**
1. By construction, every internal gap satisfies $g_t^{\ast} \le G$. Moreover, the wrap-around difference $a_1 - a_n \equiv q - (q - G) = G \pmod q$ is already represented by the ordered pair $(n, 1)$ in $D$. By uniqueness of nonzero differences modulo $q$ ($\lambda = 1$), no internal pair $(t, t+1)$ can satisfy $a_{t+1} - a_t = G$. Hence $g_t^{\ast} \le G - 1$ for every $t \in \{1, \dots, n - 1\}$, so $g_{\mathrm{int}} \le G - 1$.
2. Fix any integer $d \in \{1, 2, \dots, G - 1\}$. Because $D$ is a $(q, n, 1)$ difference set, there exist distinct $i, j \in \{1, \dots, n\}$ such that $a_j - a_i \equiv d \pmod q$. If $j < i$, then $0 < a_i - a_j < q$ satisfies $a_i - a_j = q - d \ge q - (G - 1) = a_n + 1$, contradicting $a_i - a_j \le a_n - a_1 = a_n$. Therefore $i < j$ and $a_j - a_i = d \in \Delta(a)$.
3. By (1) and (2), $\{1, \dots, g_{\mathrm{int}}\} \subseteq \{1, \dots, G - 1\} \subseteq \Delta(a)$, so $a$ is gap-complete. Theorem A immediately implies that $a$ is the unique shortest point of $C(a)$. $\square$

In particular, since every Singer difference set $t \cdot D \subset \mathbb{Z}/(m^2 + m + 1)\mathbb{Z}$ (for any prime power $m$ and $\gcd(t, m^2 + m + 1) = 1$) is a cyclic $(m^2 + m + 1, m + 1, 1)$ planar difference set, **Esther Notik's Conjecture holds unconditionally for all prime powers $m$ and all coprime multipliers $t$**.

---

## 4. Theorem C: Closed-Form Positive Integer LP Dual Certificate

Notik's computational verification in Section 7 solved a linear program for each of the $24{,}450$ Singer rulers ($m \le 103$) to find a dual multiplier vector $y \ge 0$ satisfying $\sum_r y_r A_r = (1, \dots, 1)$, $\sum_r y_r = L$, and $\operatorname{rank}\{A_r : y_r > 0\} = n - 1$. For **every** gap-complete ruler (hence every Singer ruler), this dual certificate has a one-line closed form:

**Theorem C.** *For any gap-complete integer Golomb ruler $a$ with internal gaps $g_t^{\ast} = a_{t+1} - a_t$ and $g_{\mathrm{int}} = \max_t g_t^{\ast}$, define*

$$
y_r := \lvert \{t \in \{1, \dots, n - 1\} : g_t^{\ast} \ge r\} \rvert \quad (1 \le r \le g_{\mathrm{int}}), \qquad y_r := 0 \quad (r > g_{\mathrm{int}}).
$$

*Then:*
1. $y_r \in \mathbb{Z}_{\ge 1}$ *for all* $1 \le r \le g_{\mathrm{int}}$.
2. *(Dual objective = primal length)* $\sum_{r=1}^{g_{\mathrm{int}}} y_r = \sum_{t=1}^{n-1} g_t^{\ast} = a_n = L$.
3. *(Dual feasibility)* $\sum_{r=1}^{g_{\mathrm{int}}} y_r A_r = (1, 1, \dots, 1) \in \mathbb{Z}^{n-1}$.
4. *(Full rank $n - 1$)* *For every $t \in \{1, \dots, n - 1\}$, $\sum_{r=1}^{g_t^{\ast}} A_r = e_t$, so $\operatorname{rank}\{A_1, \dots, A_{g_{\mathrm{int}}}\} = n - 1$.*

**Proof.**
(1) Since $g_{\mathrm{int}} = \max_t g_t^{\ast}$, at least one $t$ has $g_t^{\ast} = g_{\mathrm{int}} \ge r$, so $y_r \ge 1$.
(2) By layer-cake double counting, $\sum_{r=1}^{g_{\mathrm{int}}} \lvert \{t : g_t^{\ast} \ge r\} \rvert = \sum_{t=1}^{n-1} g_t^{\ast} = a_n - a_1 = L$.
(3) Setting $I_0 = \emptyset$ and $y_{g_{\mathrm{int}}+1} = 0$, Abel summation gives

$$
\sum_{r=1}^{g_{\mathrm{int}}} y_r (\mathbf{1}_{I_r} - \mathbf{1}_{I_{r-1}}) = \sum_{r=1}^{g_{\mathrm{int}}} (y_r - y_{r+1}) \mathbf{1}_{I_r}.
$$

Since $y_r - y_{r+1} = \lvert \{t : g_t^{\ast} = r\} \rvert$ and the internal gaps are pairwise distinct, $y_r - y_{r+1} = 1$ precisely when $r = g_t^{\ast}$ for some $t$ (in which case $I_r = \{t\}$ and $\mathbf{1}_{I_r} = e_t$), and $0$ otherwise. Thus the sum equals $\sum_{t=1}^{n-1} e_t = (1, \dots, 1)$.
(4) For each $t \in \{1, \dots, n - 1\}$, $\sum_{r=1}^{g_t^{\ast}} A_r = \sum_{r=1}^{g_t^{\ast}} (\mathbf{1}_{I_r} - \mathbf{1}_{I_{r-1}}) = \mathbf{1}_{I_{g_t^{\ast}}} = e_t$. Since $\{e_1, \dots, e_{n-1}\}$ lies in $\operatorname{span}\{A_1, \dots, A_{g_{\mathrm{int}}}\}$, the support has full rank $n - 1$. $\square$

---

## 5. Sharpness: Why Cutting at the Largest Gap Is Necessary

If a cyclic $(q, n, 1)$ difference set is cut at any **non-largest** gap $g < G$, then:
- $g \notin \Delta(a)$ (because $q - g = a_n - a_1 \in \Delta(a)$), while
- $G = g_{\mathrm{int}} \in \Delta(a)$ with $G > g$.

Hence **every** non-largest-gap cut fails gap-completeness at $g < g_{\mathrm{int}}$, breaking the tight prefix chain. As verified in `verify.py`, at $m = 11$ ($n = 12, q = 133$), cutting at $g = 18 < G = 32$ produces an integer ruler of length $115$ whose real chamber contains a valid half-integral $1$-separated ruler of strictly shorter length $229/2 = 114.5$ (obtained by shrinking the unique internal gap of length $G = 32$ by $1/2$).
