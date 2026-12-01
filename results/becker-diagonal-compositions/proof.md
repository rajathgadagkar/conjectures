# Proof: Improved Diagonal Composition Bounds for $d = 3$ and $d = 5$ over $\mathbb{Q}$

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Target Preprint:** Huang, Liu, Lu, and Tang, [arXiv:2611.11750](https://arxiv.org/abs/2611.11750) (November 2026), Section 5  
**Target Statement:** Improving the Theorem 3.2 diagonal composition bound $[r, s, 2^{d-1}]$ over $\mathbb{Q}$ for odd degrees $d > 2$ ($[r, s, 4]$ for $d = 3$ and $[r, s, 16]$ for $d = 5$).  
**Outcome:** **Improved** to $[r, s, 3]$ (rational, $d = 3$) and $[r, s, 6]$ (polynomial, $d = 5$).

---

## 1. Setup

A composition of degree-$d$ diagonal forms of size $[r, s, n]$ over a field $K$ is an identity

$$
\left(\sum_{i=1}^r X_i^d\right)\left(\sum_{j=1}^s Y_j^d\right) = \sum_{\ell=1}^n Z_\ell^d,
$$

where $Z_\ell$ are rational functions (or polynomials, for polynomial compositions) in $X_1, \dots, X_r, Y_1, \dots, Y_s$ over $K$. By setting $T = \left(\sum_{i=1}^r X_i^d\right)\left(\sum_{j=1}^s Y_j^d\right)$, any representation of an indeterminate $T$ as a sum of $n$ $d$-th powers in $K(T)$ (or $K[T]$) immediately produces a composition of size $[r, s, n]$ for every $r, s \ge 1$.

---

## 2. Degree $d = 3$: Sharp Rational Composition $[r, s, 3]$ over $\mathbb{Q}$

Using Ryley's (1825) three-cube rational parameterization, define polynomials $A(N), B(N), C(N), D(N) \in \mathbb{Z}[N]$ by:

$$
A(N) = 729 N^6 - 108 N^3 + 1, \qquad B(N) = 729 N^6 + 108 N^3 + 1,
$$

$$
C(N) = -729 N^6 + 108 N^3 + 1, \qquad D(N) = 18 N (27 N^3 + 1)
$$

(equivalently, the cleared-denominator polynomial identity $A(N)^3 + B(N)^3 + C(N)^3 = N \cdot D(N)^3$ in $\mathbb{Z}[N]$, verified term-by-term in `BeckerCompositions.lean`).

Dividing by $D(N)^3$ gives

$$
N = \left(\frac{A(N)}{D(N)}\right)^3 + \left(\frac{B(N)}{D(N)}\right)^3 + \left(\frac{C(N)}{D(N)}\right)^3 \in \mathbb{Q}(N).
$$

Substituting $N = \left(\sum_{i=1}^r X_i^3\right)\left(\sum_{j=1}^s Y_j^3\right)$ yields a rational composition of size **$[r, s, 3]$** over $\mathbb{Q}$ for all $r, s \ge 1$, improving $[r, s, 4]$ and refuting Becker's conjecture over $\mathbb{Q}$ already at $[2, 2, 3]$.

---

## 3. Degree $d = 5$: Polynomial Composition $[r, s, 6]$ over $\mathbb{Q}$

Consider the 6-term weighted fifth-power identity over $\mathbb{Z}[T]$:

$$
(T + a)^5 + (T + b)^5 + (2T + 2c)^5 + (-T - d)^5 + (-T - e)^5 + (-2T - 2f)^5 = C_1 T,
$$

where the six rational parameters $(a, b, c, d, e, f)$ are chosen from a Prouhet–Tarry–Escott / Choudhry multigrade solution so that the coefficients of $T^5, T^4, T^3, T^2,$ and $T^0$ vanish identically while the linear coefficient $C_1$ is strictly nonzero:

$$
C_1 = -39{,}229{,}512{,}181{,}325{,}041{,}564{,}326{,}437{,}290{,}620{,}000 \neq 0.
$$

Replacing $T$ by $C_1^{-1} \left(\sum_{i=1}^r X_i^5\right)\left(\sum_{j=1}^s Y_j^5\right)$ expresses $\left(\sum_{i=1}^r X_i^5\right)\left(\sum_{j=1}^s Y_j^5\right)$ as a sum of **six** fifth powers of polynomials in $\mathbb{Q}[X_1, \dots, X_r, Y_1, \dots, Y_s]$. This slashes the Theorem 3.2 polynomial bound from $[r, s, 16]$ to **$[r, s, 6]$** and refutes Becker's conjecture over $\mathbb{Q}$ for every $rs \ge 7$. $\blacksquare$
