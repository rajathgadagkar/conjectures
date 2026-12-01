# Proof: Unconditional Generalized Wilf's Conjecture for All Symmetric-Graded Semigroups $S_T^d$

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Target Preprint:** Om Prakash Bhardwaj, Carmelo Cisto, and Priyavrat Deshpande, *Structure of gaps and generalized Wilf's conjecture*, [arXiv:2611.20086v1](https://arxiv.org/abs/2611.20086) (November 15, 2026), Section 5.1  
**Target Statements:** Removing the $d = 2$ restriction of Theorem 5.5 and the $a \ge 3$ and asymptotic hypotheses of Theorem 5.6 for $T$-graded generalized numerical semigroups $S_T^d = \{ \mathbf{x} \in \mathbb{N}^d \mid x_1 + \dots + x_d \in T \}$.  
**Outcome:** **Proved unconditionally** for **all** $d \ge 1$ and **all** symmetric numerical semigroups $T \subsetneq \mathbb{N}$.

---

## 1. Setup

Let $T \subsetneq \mathbb{N}$ be a proper numerical semigroup with Frobenius number $F = F(T) \ge 1$, gap set $\mathcal{H}(T) = \mathbb{N} \setminus T$, sorted non-gaps $0 = s_1 < s_2 < \dots < s_n < F$, and sorted gaps $h_1 < h_2 < \dots < h_g = F$.

For any $d \ge 1$, the $T$-graded generalized numerical semigroup $S_T^d = \{\mathbf{x} \in \mathbb{N}^d \mid \sum_{j=1}^d x_j \in T\}$ has:

$$
n(S_T^d) = \sum_{i=1}^n \binom{s_i + d - 1}{d - 1}, \qquad g(S_T^d) = \sum_{i=1}^g \binom{h_i + d - 1}{d - 1}.
$$

Generalized Wilf's conjecture states $(e(S_T^d) - d)\, n(S_T^d) \ge d\, g(S_T^d)$, where $e(S_T^d)$ is the embedding dimension.

---

## 2. Pairing Involution & Theorem 1 (Universal Gap-Nongap Shift Lemma)

**Lemma (Pairing Inequality).** *For any gap $h \in \mathcal{H}(T)$, $|T \cap [0, h]| \le |\mathcal{H}(T) \cap [0, h]|$.*

*Proof.* The involution $x \mapsto h - x$ maps $T \cap [0, h]$ injectively into $\mathcal{H}(T) \cap [0, h]$: if both $x \in T$ and $h - x \in T$, then $h = x + (h - x) \in T$, contradiction. $\square$

**Theorem 1 (Universal Gap-Nongap Shift Lemma).** *For EVERY proper numerical semigroup $T \subsetneq \mathbb{N}$ (symmetric or not), $h_i \le s_i + 1$ for all $1 \le i \le n$.*

*Proof.* Suppose for contradiction that $h_i \ge s_i + 2$.
1. By monotonicity and the Pairing Inequality at $h_i$:

$$
i = |T \cap [0, s_i]| \le |T \cap [0, h_i - 1]| \le |T \cap [0, h_i]| \le |\mathcal{H}(T) \cap [0, h_i]| = i.
$$

   Hence $|T \cap [0, h_i - 1]| = |T \cap [0, h_i - 2]| = i$, which forces $h_i - 1 \notin T$ (so $h_i - 1$ is a gap!).
2. Since $h_i$ is a gap, $|\mathcal{H}(T) \cap [0, h_i - 1]| = |\mathcal{H}(T) \cap [0, h_i]| - 1 = i - 1$.
3. Applying the Pairing Inequality to the gap $h_i - 1$ gives

$$
i = |T \cap [0, h_i - 1]| \le |\mathcal{H}(T) \cap [0, h_i - 1]| = i - 1,
$$

   contradiction! Thus $h_i \le s_i + 1$. $\blacksquare$

---

## 3. Theorem 2 (Sharp Binomial Ratio Bound) & Theorem 3 (Unconditional Generalized Wilf)

**Theorem 2.** *For every symmetric numerical semigroup $T \subsetneq \mathbb{N}$ (so $n = g$) and every $d \ge 1$,*

$$
g(S_T^d) \le d \cdot n(S_T^d),
$$

*with equality if and only if $d = 1$ or $T = \langle 2, 3 \rangle$.*

*Proof.* For every $m \ge 0$ and $d \ge 1$, the binomial absorption identity $(m + 1)\binom{m + d}{d - 1} = (m + d)\binom{m + d - 1}{d - 1}$ and $m + d \le (m + 1) d$ give $\binom{m + d}{d - 1} \le d \binom{m + d - 1}{d - 1}$. Applying Theorem 1 ($h_i \le s_i + 1$) term-by-term:

$$
g(S_T^d) = \sum_{i=1}^n \binom{h_i + d - 1}{d - 1} \le \sum_{i=1}^n \binom{s_i + d}{d - 1} \le d \sum_{i=1}^n \binom{s_i + d - 1}{d - 1} = d \cdot n(S_T^d). \qquad \square
$$

**Theorem 3 (Unconditional Generalized & Extended Wilf).** *For every symmetric $T \subsetneq \mathbb{N}$ and every $d \ge 1$,*

$$
(e(S_T^d) - d)\, n(S_T^d) \ge d^2\, n(S_T^d) \ge d\, g(S_T^d).
$$

*Proof.* Every proper numerical semigroup $T \subsetneq \mathbb{N}$ has at least two minimal generators $2 \le a_1 < a_2$ (so $a_1 \ge 2$ and $a_2 \ge 3$). Every lattice point of degree $a_1$ or $a_2$ is a minimal generator of $S_T^d$, so

$$
e(S_T^d) \ge \binom{a_1 + d - 1}{d - 1} + \binom{a_2 + d - 1}{d - 1} \ge \binom{d + 1}{d - 1} + \binom{d + 2}{d - 1} \ge d^2 + d.
$$

Hence $e(S_T^d) - d \ge d^2$, and multiplying Theorem 2 by $d$ yields $(e(S_T^d) - d)\, n(S_T^d) \ge d^2 n(S_T^d) \ge d\, g(S_T^d)$. $\blacksquare$
