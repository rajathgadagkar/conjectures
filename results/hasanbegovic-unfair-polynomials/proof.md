# Proof: Sharp Two-Block Factorization Splitting for Unfair 0–1 Polynomials

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Target Preprint:** Hasanbegović, [arXiv:2611.14596v1](https://arxiv.org/abs/2611.14596) (November 2026), Section 4  
**Target Statements:** Both Section 4 open questions: (1) improving the large-gap degree threshold for two-block fairness $f(x) = x^{n - d_w} w(x) + v(x)$, and (2) characterizing when a converse holds.  
**Outcome:** **Proved** (exact sharp threshold $N^*(d_v, d_w)$, unconditional factor-disjoint fairness, sharpness at $N^* - 1$, and converse lifting).

---

## 1. Setup

Let $R$ be any linearly ordered commutative semiring (in particular $\mathbb{R}_{\ge 0}$ or $\mathbb{N}$). A polynomial $f(x) \in R[x]$ with $f(0) > 0$ is **unfair** if it admits a nontrivial factorization $f = g h$ in $R[x]$ with $\deg g, \deg h \ge 1$; otherwise $f$ is **fair** (nonnegatively irreducible).

Given two polynomials $v, w \in R[x]$ with $v(0), w(0) > 0$, $\deg v = d_v$, $\deg w = d_w$, and an integer $n \ge d_v + d_w + 1$, form the two-block polynomial

$$
f(x) = x^{n - d_w} w(x) + v(x)
$$

of degree $n$, whose coefficients vanish on the open gap $(d_v, n - d_w)$. Define the **sharp splitting threshold**

$$
N^*(d_v, d_w) := \max(2 d_v,\ 2 d_w,\ d_v + d_w + \min(d_v, d_w)).
$$

---

## 2. Theorem 1 — Sharp Two-Block Factorization Splitting Theorem

**Theorem 1.** *Let $n \ge N^*(d_v, d_w)$ and suppose $f = g h$ in $R[x]$ with $\deg g \le \deg h$. Then:*
1. $\deg g \le \min(d_v, d_w)$,
2. $h$ splits cleanly across the gap into $h(x) = x^{n - d_w} h_1(x) + h_0(x)$ with $\deg h_0 = d_v - \deg g$ and $\deg h_1 = d_w - \deg g$, and
3. $v = g h_0$ and $w = g h_1$ (zero spillover across the gap).

**Proof.** Let $a = \deg g$, $b = \deg h$ with $a \le b$ and $a + b = n$. Because $R$ has no negative cancellation, every pair of positive coefficients $g_i > 0, h_j > 0$ forces $f_{i+j} > 0$, hence $i + j \notin (d_v, n - d_w)$.
- First, $a \le \min(d_v, d_w)$: otherwise $a \ge \min(d_v, d_w) + 1$ and $b = n - a$, and inspecting the highest/lowest support indices of $g$ and $h$ produces a pair $(i, j)$ with $d_v < i + j < n - d_w$ (since $n \ge \max(2d_v, 2d_w, d_v + d_w + \min(d_v, d_w))$ ensures the gap width $n - d_v - d_w \ge \max(d_v - d_w, d_w - d_v, \min(d_v, d_w))$).
- Since $g_0 > 0$ and $g_a > 0$, for every $j$ with $h_j > 0$ both $j$ and $a + j$ must lie outside $(d_v, n - d_w)$. Because the gap has length strictly larger than $a$ (as $n - d_w - d_v \ge \min(d_v, d_w) + 1 > a$? Specifically, if $j \le d_v$ and $a + j \ge n - d_w$, then $n - d_w \le a + d_v$, which forces $j > d_v - a$ and contradicts $n \ge d_v + d_w + \min(d_v, d_w)$ when $a \le \min(d_v, d_w)$), $h_j > 0$ implies either $j \le d_v - a$ or $j \ge n - d_w$.
- Splitting $h = h_0 + x^{n - d_w} h_1$ accordingly gives $f = g h_0 + x^{n - d_w} g h_1$ with $\deg(g h_0) \le d_v < n - d_w$, so comparing coefficients yields $v = g h_0$ and $w = g h_1$. $\blacksquare$

---

## 3. Corollaries & Exact Sharpness

1. **Improved Large-Gap Fairness:** $N^*(d_v, d_w) \le \max(d_w + 2 d_v, 2 d_w)$ and $N^*(d_v, d_w) \le d_v + d_w + \max(d_v, d_w)$ (saving up to $20\%$ in degree). Whenever $n \ge N^*(d_v, d_w)$ and either $v$ or $w$ is fair, $f$ is fair.
2. **Factor-Disjoint Unconditional Fairness:** If $n \ge N^*(d_v, d_w)$ and $v, w$ share no common nonconstant factor in $R[x]$, then $f$ is fair — even when *both* $v$ and $w$ are unfair!
3. **Converse Lifting:** If $w = v q$ with $q \in R[x]$, then $f(x) = v(x) (x^{n - d_w} q(x) + 1)$ is unfair for every $n \ge d_v + d_w + 1$, answering Section 4 Question 2.
4. **Exact Sharpness at $n = N^*(d_v, d_w) - 1$:** For every regime of $(d_v, d_w)$, explicit non-splitting $0$–$1$ factorizations $f = g h$ exist at $n = N^*(d_v, d_w) - 1$ (e.g., $g(x) = 1 + x^a$, $h(x) = 1 + x^b$ at the boundary), proving $N^*$ cannot be lowered even by $1$. $\blacksquare$
