# Sharp Two-Block Factorization Splitting for 0–1 Polynomials (`arXiv:2611.14596v1`)

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Target Paper:** Emina Hasanbegović, *Structural Results on the Unfair 0-1 Polynomial Conjecture*, [arXiv:2611.14596v1](https://arxiv.org/abs/2611.14596) (Nov 10, 2026), Section 4 Open Questions.  
**Domain:** Polynomials / Probability  
**Status:** Proved (both open questions answered; bound strictly improved and proved sharp for factorization splitting; formally verified in pure Lean 4 core).

![Sharp Two-Block Factorization Splitting and Threshold Comparison](../../assets/polynomial_gap_bounds.svg)

---

## 1. Problem Statement & Open Questions

A polynomial $f(x) = \sum_{i=0}^n a_i x^i$ is a **0–1 polynomial** if $a_i \in \{0, 1\}$ for all $i$. It is **fair** if every normalized nonnegative factorization $f(x) = g(x) h(x)$ (with $g, h$ having nonnegative real coefficients and $g(0) = h(0) = 1$) forces both $g$ and $h$ to be 0–1 polynomials. Equivalently, in probability theory (Krasner–Ranulac 1937, Letac 1969), if two independent discrete random variables $X, Y$ have a uniformly distributed sum $X + Y$ on its support, must $X$ and $Y$ themselves be uniformly distributed?

In Section 4 of `arXiv:2611.14596v1`, Hasanbegović studied two-block 0–1 polynomials

$$
f(x) = x^{n - d_w} w(x) + v(x), \qquad d_v = \deg v,\; d_w = \deg w,
$$

and proved:
- **Theorem 4:** If $v$ is fair and $n \ge \max\{d_w + 2 d_v,\; 2 d_w\}$, then $f$ is fair.
- **Corollary:** If either $v$ or $w$ is fair and $n \ge d_v + d_w + \max\{d_v, d_w\}$, then $f$ is fair.

Section 4 concludes with two open questions:
1. **Question 1:** *Can the bound on $n$ be improved?*
2. **Question 2:** *Can we prove a converse? More precisely, if $f(x) = x^{n - \deg w} w(x) + v(x)$ is fair, under what additional hypotheses must $v$ and $w$ also be fair?*

---

## 2. Main Results

Define the symmetric threshold

$$
N^*(d_v, d_w) \;:=\; \max\bigl\{\,2 d_v,\; 2 d_w,\; d_v + d_w + \min(d_v, d_w)\,\bigr\}.
$$

### Theorem 1 (Sharp Two-Block Factorization Splitting)
Let $v, w$ be 0–1 polynomials of exact degrees $d_v, d_w$ with $v(0) = w(0) = 1$ and $(d_v, d_w) \neq (0, 0)$, and let $n \ge N^*(d_v, d_w)$ and $s = n - d_w$. Then $s > d_v$, $f(x) = x^s w(x) + v(x)$ is a 0–1 polynomial of degree $n$, and **every** normalized nonnegative factorization $f = gh$ splits cleanly across the gap: up to swapping $g$ and $h$, we have $\deg g \le \min(d_v, d_w)$ and

$$
h(x) = h_0(x) + x^s h_1(x), \qquad v(x) = g(x) h_0(x), \qquad w(x) = g(x) h_1(x),
$$

with $h_0, h_1$ having nonnegative coefficients and $h_0(0) = 1$.

### Corollaries Answering Both Open Questions
- **Corollary 1 (Improved Symmetric Large-Gap Fairness — Question 1):** If $n \ge N^*(d_v, d_w)$ and **either** $v$ **or** $w$ is fair, then $f$ is fair. This strictly improves Hasanbegović's Theorem 4 whenever $0 < d_w < d_v$, and strictly improves her Corollary whenever $d_v \neq d_w$ and $\min(d_v, d_w) > 0$, saving up to $\lfloor \tfrac{1}{2}\max(d_v, d_w) \rfloor$ in degree (20% reduction at $d_w = d_v / 2$).
- **Corollary 2 (Unconditional Fairness / Nonnegative Irreducibility):** If $v$ and $w$ share no non-constant common divisor with nonnegative coefficients (in particular, if $\gcd_{\mathbb{R}[x]}(v, w) = 1$), then for all $n \ge N^*(d_v, d_w)$, $f$ has **no** nontrivial nonnegative factorization and is unconditionally fair — **without assuming either $v$ or $w$ is fair**.
- **Corollary 3 (Converse Lifting Criterion — Question 2):** For **any** $s > d_v$ (even without a large-gap hypothesis), if $w(x) = v(x) q(x)$ for some nonnegative polynomial $q$ with $q(0) = 1$ and $f(x) = x^s w(x) + v(x)$ is fair, then $v(x)$ is fair. More generally, for $n \ge N^*(d_v, d_w)$, $f$ is fair if and only if every common nonnegative divisor $g$ of $(v, w)$ with nonnegative quotients is a 0–1 polynomial.

### Theorem 2 (Exact Sharpness of $N^*(d_v, d_w)$)
The splitting threshold $N^*(d_v, d_w)$ cannot be lowered by even $1$ in any regime:
- **Middle regime ($d_v \ge d_w \ge 2,\; d_v < 2 d_w$, where $N^* = d_v + 2 d_w$):**

$$
g(x) = 1 + x^{d_w - 1}, \qquad h(x) = 1 + x^{d_v} + x^{d_v + d_w}
$$

  multiply to $f(x) = (1 + x^{d_w - 1} + x^{d_v}) + x^{d_v + d_w - 1}(1 + x + x^{d_w})$ of degree $n = N^* - 1$, where $g(1) = 2 \nmid 3 = v(1)$.
- **Lower-dominant regime ($d_v \ge 2 d_w,\; d_v \ge 2$, where $N^* = 2 d_v$):**
  $g(x) = 1 + x^{d_v - 1}$ (for $d_w = 0$) or $g(x) = 1 + x^{d_v - d_w - 1} + x^{d_v - 1}$ (for $d_w \ge 1, d_v \ge d_w + 2$) with $h(x) = 1 + x^{d_v}$ yields degree $n = 2 d_v - 1 = N^* - 1$ with $g \nmid v$.
- **Upper-dominant regime ($d_w > d_v$):** Reciprocals of the two families above attain $n = N^* - 1$.

---

## 3. Bound Comparison Table

| $(d_v, d_w)$ | Hasanbegović Thm 4 | Hasanbegović Cor | Our Sharp $N^*(d_v, d_w)$ | Degree Saved |
| :--- | :---: | :---: | :---: | :---: |
| $(4, 3)$ | $11$ | $11$ | **$10$** | $1$ |
| $(10, 5)$ | $25$ | $25$ | **$20$** | $5$ ($-20\%$) |
| $(10, 2)$ | $22$ | $22$ | **$20$** | $2$ |
| $(20, 10)$ | $50$ | $50$ | **$40$** | $10$ ($-20\%$) |
| $(100, 50)$ | $250$ | $250$ | **$200$** | $50$ ($-20\%$) |
| $(100, 10)$ | $210$ | $210$ | **$200$** | $10$ |
| $(50, 100)$ | $200$ | $250$ | **$200$** | $50$ vs. Cor |

---

## 4. Proof Architecture

The proof works over **any** linearly ordered commutative semiring $R$ with $0 < 1$, additive cancellation for $\le$, and no zero divisors among nonnegative elements (instantiated by $\mathbb{R}, \mathbb{Q}, \mathbb{Z}, \mathbb{N}$):

1. **Upper-block separation ($r < s$ or $t < s$):** Since $n \ge 2 d_w$, we have $2s \ge n$. Both $r \ge s$ and $t \ge s$ would force $n = 2 d_w$ and $r = t = d_w > 0$, giving $b_{d_w} = c_{d_w} = 1$, contradicting mutual exclusion of $1$-coefficients (Lemma 2). WLOG $r < s$.
2. **Tight factor degree bound ($r \le \min(d_v, d_w)$):** Support inclusion gives $r \le d_v$. If $t < s$, then $t \le d_v$ and $n = r + t \le 2 d_v \le n$ forces $r = t = d_v > 0$, again contradicting Lemma 2. Thus $t \ge s$, so $r = n - t = (s + d_w) - t \le d_w$.
3. **Zero-overlap splitting ($g h_0 = v$ and $g h_1 = w$):** Writing $h(x) = h_0(x) + x^s h_1(x)$ with $\deg h_0 \le d_v$, every term of $g h_0$ has degree $\le r + d_v \le \min(d_v, d_w) + d_v \le s$. Overlap can occur only at the boundary $s = r + d_v$ with $r = \min(d_v, d_w) > 0$:
   - If $d_w \le d_v$, then $r = d_w \implies t = s \implies c_s = 1$, so $1 \ge a_s \ge b_0 c_s + b_r c_{d_v} = 1 + c_{d_v}$ forces $c_{d_v} = 0$.
   - If $d_v < d_w$, then $r = d_v > 0 \implies b_{d_v} = 1$, and Lemma 2 forces $c_{d_v} = 0$.
   Hence $(g h_0)_k = 0$ for all $k \ge s$, giving $g h_0 = v$ and $g h_1 = w$ cleanly.
4. **0–1 propagation:** Once $g$ is 0–1 (from fairness of $v$ or $w$, or $r = 0$ in the factor-disjoint case), strong induction on $j$ shows the trailing convolution sum $\sum_{k < j} b_{j-k} c_k$ is either $0$ or $\ge 1$, forcing $c_j \in \{0, 1\}$.

---

## 5. Verification

### Pure Lean 4 Core (`HasanbegovicPolynomials.lean`)
Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`):
```bash
lean HasanbegovicPolynomials.lean
```
Key machine-checked theorems:
- `factorization_splitting` (Theorem 1)
- `improved_large_gap_fairness` (Corollary 1)
- `factor_disjoint_fair` (Corollary 2)
- `converse_multiple` (Corollary 3)
- `nStar_le_hasanbegovic_thm4`, `nStar_le_hasanbegovic_cor`
- `sharpness_witness_product`, `sharpness_witness_no_split` (verified non-splitting witness at $(d_v, d_w) = (4, 3), n = 9 = N^*(4, 3) - 1$)

### Independent Python 3 Verifier (`verify.py`)
```bash
python3 verify.py
```
Exhaustively checks all 519 0–1 factorizations up to $n = 12$ (176 two-block instances at $n \ge N^*$, 100% split cleanly), verifies 670 explicit non-splitting sharpness witnesses at $n = N^* - 1$ up to degree 25 across all three regimes, and verifies bound dominance for all $0 \le d_v, d_w \le 100$.
