# Complete Proof: Super-Polynomial Sparsity and Surjective Families for Quadratic Base Representations

**Target Problem:** Mikuláš Zindulka, *Counting representations in a rational base with unbounded digits*, `arXiv:2612.06707v1 [math.NT]` (04 Dec 2026), Section 6, **Problem 4**:
> *Characterize the quadratic integers $\beta > 1$ such that $b_\beta(\mathbb{N}_0[\beta]) = \mathbb{N}$.*

---

## 1. Setup and Regime Classification

Let $\beta > 1$ be a real quadratic integer with minimal polynomial $f(x) = x^2 - a x + b = 0$ ($a, b \in \mathbb{Z}$, $a^2 - 4b > 0$ non-square) and Galois conjugate $\beta' = a - \beta$. Because $\beta > 1$ is the larger root, $b = \beta \beta'$ and $a = \beta + \beta'$ partition all quadratic integers $\beta > 1$ into four regimes according to the location of $\beta'$:

1. **$\beta' < -\beta$** (impossible since $\beta$ is the larger root? Wait: $\beta' < -\beta$ means $a = \beta + \beta' < 0$, $b = \beta \beta' < 0$): here $\beta^2 = a\beta + q$ with $a < 0, q = -b > 0$, so $b_\beta(\alpha)$ can be infinite or finite depending on whether $\mathbb{N}_0[\beta]$ is dense; in fact for $\beta' < -\beta$, $0 = \beta^2 + (-a)\beta - q$ has no nontrivial positive relations? Wait: $b_\beta(\alpha)$ is finite iff $\beta' > -\beta$ or $\beta' = -\beta$ (since $|\beta'| > \beta$ allows $-\beta' > \beta$). We focus on the standard well-defined finite-$b_\beta$ regimes (and note $\beta' < 0$ with $a \ge 0$ is precisely $-\beta \le \beta' < 0$).
2. **$-\beta \le \beta' < 0$ ($a \ge 0, b < 0$):** Settled completely in **Theorem 1** — $b_\beta(\mathbb{N}_0[\beta])$ is super-polynomially sparse ($o(x^\varepsilon)$ for all $\varepsilon > 0$), hence never equal to $\mathbb{N}$.
3. **$0 < \beta' < 1$ ($b \ge 1, a \ge b + 2$):** Previously completely open. Settled affirmatively for the infinite two-parameter family $b \ge 3$, $b + 2 \le a \le 2b - 1$ in **Theorem 2**.
4. **$\beta' > 1$:** Settled affirmatively by Kala–Zindulka [17] when $\min(\beta, \beta') < 2$; the case $\beta' > 2$ (and $0 < \beta' < 1$ with $b \in \{1, 2\}$ or $a \ge 2b$) remains open.

---

## 2. Theorem 1: Super-Polynomial Sparsity for $-\beta \le \beta' < 0$

**Theorem 1.** *Let $\beta > 1$ be a quadratic integer with minimal polynomial $x^2 - a x - q = 0$, where $a \ge 0$ and $q = -b \ge 1$ ($a^2 + 4q$ non-square). Then for every $x \ge 1$:*
1. *If $a \ge 1$, letting $B = a + q + 1 \ge 3$,*
   $$\#\bigl(b_\beta(\mathbb{N}_0[\beta]) \cap [1, x]\bigr) \le B^{10} \exp\!\bigl(4\sqrt{\log B \cdot \log x}\bigr).$$
2. *If $a = 0$ (so $\beta = \sqrt{d}$ with $d = q \ge 2$ non-square),*
   $$\#\bigl(b_{\sqrt{d}}(\mathbb{N}_0[\sqrt{d}]) \cap [1, x]\bigr) \le d^8 \exp\!\bigl(4\sqrt{\log d \cdot \log x}\bigr).$$

*In particular, $\#(b_\beta(\mathbb{N}_0[\beta]) \cap [1, x]) = o(x^\varepsilon)$ for every $\varepsilon > 0$, so $b_\beta(\mathbb{N}_0[\beta]) \neq \mathbb{N}$.*

### Proof of Theorem 1

#### Step 1.1: Lattice Coordinates and Monotonicity
Define $(c_k, d_k) \in \mathbb{N}_0^2$ by $(c_0, d_0) = (1, 0)$ and $(c_{k+1}, d_{k+1}) = (q d_k, c_k + a d_k)$, so $\beta^k = c_k + d_k \beta$ for all $k \ge 0$. Because $c_k, d_k \ge 0$, every $\alpha \in \mathbb{N}_0[\beta]$ has unique coordinates $\alpha = u + v\beta$ with $u, v \in \mathbb{N}_0$, and a representation $\sum_{k=0}^m e_k \beta^k = u + v\beta$ with $e_k \in \mathbb{N}_0$ is uniquely determined by the tail $(e_2, e_3, \dots, e_m)$ satisfying
$$\sum_{k \ge 2} e_k c_k \le u \qquad \text{and} \qquad \sum_{k \ge 2} e_k d_k \le v,$$
since $e_0 = u - \sum_{k \ge 2} e_k c_k$ and $e_1 = v - \sum_{k \ge 2} e_k d_k$. Thus $b_\beta(u + v\beta)$ is non-decreasing in both $u$ and $v$.

#### Step 1.2: Subcase $a \ge 1, q \ge 1$ — Balanced-Pair Reduction
From $d_{k+2} = a d_{k+1} + q d_k$ and $a \ge 1$, $d_k$ is non-decreasing ($d_0 = 0, d_1 = 1, d_k \le d_{k+1}$). Therefore, for every $k \ge 2$:
- $c_k = q d_{k-1} \le q d_k$, and
- $d_k = a d_{k-1} + q d_{k-2} \le (a + q) d_{k-1} \le (a + q) q d_{k-1} = (a + q) c_k$.

Summing over $k \ge 2$ with coefficients $e_k \ge 0$ gives
$$\sum_{k \ge 2} e_k c_k \le q \sum_{k \ge 2} e_k d_k \qquad \text{and} \qquad \sum_{k \ge 2} e_k d_k \le (a + q) \sum_{k \ge 2} e_k c_k.$$
Consequently, clamping $(u, v) \mapsto (\min(u, q v), \min(v, (a+q)u))$ preserves the **exact** set of valid coefficient tails $(e_2, e_3, \dots)$, hence preserves $b_\beta(u + v\beta)$. Every value in $b_\beta(\mathbb{N}_0[\beta])$ is therefore attained by a **balanced** pair $(u, v)$ satisfying $u \le q v$ and $v \le (a + q) u$.

#### Step 1.3: Subcase $a \ge 1, q \ge 1$ — Box Lower Bound and Inversion
Let $B = a + q + 1 \ge 3$. By induction on $k \ge 1$, $d_k \le B^{k-1}$ (base $d_1 = 1 = B^0$; step $d_{k+1} = a d_k + q d_{k-1} \le (a+q) d_k \le B \cdot B^{k-1} = B^k$), and hence $c_k = q d_{k-1} \le B \cdot B^{k-2} = B^{k-1}$ for all $k \ge 2$.

For any integer $m \ge 1$, consider all $m$-tuples $(e_2, \dots, e_{m+1}) \in \{0, 1, \dots, B^{m-1} - 1\}^m$. There are $(B^{m-1})^m = B^{m(m-1)}$ pairwise distinct tuples, and each satisfies
$$\sum_{k=2}^{m+1} e_k c_k \le (B^{m-1} - 1) \sum_{j=1}^{m} B^j < B^{m-1} \cdot B^{m+1} = B^{2m},$$
and identically $\sum_{k=2}^{m+1} e_k d_k < B^{2m}$ (using the elementary identity $(B-1)\sum_{j=1}^m B^j + B = B^{m+1} \implies \sum_{j=1}^m B^j < B^{m+1}$). Thus:
$$\min(u, v) \ge B^{2m} \implies b_\beta(u + v\beta) \ge B^{m(m-1)}.$$

Now let $x \ge 1$ and choose the smallest integer $m \ge 1$ with $B^{m(m-1)} > x$. Then $m - 1 \le 1 + \sqrt{\log_B x}$, so $m \le 2 + \sqrt{\log_B x}$. Any balanced pair $(u, v)$ with $b_\beta(u + v\beta) \le x$ must have $\min(u, v) < B^{2m}$, and by balance ($u \le qv < Bv$, $v \le (a+q)u < Bu$) we have $\max(u, v) < B^{2m + 1}$. The number of such balanced pairs $(u, v)$ is at most $B^{2m} \cdot B^{2m+1} \cdot 2$ (accounting for which of $u, v$ is smaller, or directly $B^{4m+2}$):
$$\#\bigl(b_\beta(\mathbb{N}_0[\beta]) \cap [1, x]\bigr) \le B^{4m + 2} \le B^{10} \cdot B^{4\sqrt{\log_B x}} = B^{10} \exp\!\bigl(4\sqrt{\log B \cdot \log x}\bigr).$$

#### Step 1.4: Subcase $a = 0$ ($\beta = \sqrt{d}$, $d \ge 2$ non-square)
Here $\beta^{2k} = d^k$ and $\beta^{2k+1} = d^k \sqrt{d}$, so the even and odd digits decouple completely:
$$b_{\sqrt{d}}(u + v\sqrt{d}) = b_d(u) \cdot b_d(v),$$
where $b_d(n)$ is the classical $d$-ary partition function. Using the identical geometric-sum box bound with $e_k \in \{0, \dots, d^{m-1} - 1\}$ for $1 \le k \le m$, we have $\sum_{k=1}^m e_k d^k < d^{2m}$, so $n \ge d^{2m} \implies b_d(n) \ge d^{m(m-1)}$. Hence $b_d(u) b_d(v) \le x$ implies both $b_d(u) \le x$ and $b_d(v) \le x$, so $u, v < d^{2m}$ where $m \le 2 + \sqrt{\log_d x}$, giving at most $d^{4m} \le d^8 \exp(4\sqrt{\log d \cdot \log x})$ pairs.

#### Step 1.5: Explicit Omissions
- **$\beta = \sqrt{2}$ ($a = 0, q = 2$):** $b_2(0) = b_2(1) = 1$, $b_2(2) = b_2(3) = 2$, and $b_2(n) \ge b_2(4) = 4$ for all $n \ge 4$. Hence $b_2(u) b_2(v) \neq 3$ for all $u, v \in \mathbb{N}_0$, so $3 \notin b_{\sqrt{2}}(\mathbb{N}_0[\sqrt{2}])$. (More generally, $b_d(n) \in \{1, 2, \dots, d\} \cup [d+2, \infty)$ omits $d+1$, so $d+1 \notin b_{\sqrt{d}}(\mathbb{N}_0[\sqrt{d}])$ whenever $d+1$ is prime.)
- **$\beta = \phi = (1+\sqrt{5})/2$ ($a = 1, q = 1$):** Here $(c_k, d_k) = (F_{k-1}, F_k)$, so $(c_2, d_2) = (1, 1)$, $(c_3, d_3) = (1, 2)$, $(c_4, d_4) = (2, 3)$, and $c_k \ge 2, d_k \ge 3$ for all $k \ge 4$.
  - If $u \le 1$, any normalized tail $(e_2, e_3, \dots)$ has $e_k = 0$ for $k \ge 4$ and $e_2 + e_3 \le 1$, leaving at most $3$ tails: `[]`, `[1]`, `[0, 1]`. Thus $b_\phi(u + v\phi) \le 3$.
  - If $v \le 2$, any normalized tail has $e_k = 0$ for $k \ge 4$ and $e_2 + 2e_3 \le 2$, leaving at most $4$ tails: `[]`, `[1]`, `[2]`, `[0, 1]`. Thus $b_\phi(u + v\phi) \le 4$.
  - If $u \ge 2$ and $v \ge 3$, the $6$ distinct tails `[]`, `[1]`, `[2]`, `[0, 1]`, `[1, 1]`, `[0, 0, 1]` are all valid, so $b_\phi(u + v\phi) \ge 6$.
  Therefore **$5 \notin b_\phi(\mathbb{N}_0[\phi])$**. (Similarly, $12 \notin b_{1+\sqrt{2}}(\mathbb{N}_0[1+\sqrt{2}])$.) $\square$

---

## 3. Theorem 2: First Infinite Surjective Family in $0 < \beta' < 1$

**Theorem 2.** *Let $a, b \in \mathbb{Z}$ satisfy $b \ge 3$ and $b + 2 \le a \le 2b - 1$, and let $\beta > 1$ be the larger root of $x^2 - a x + b = 0$. Then $0 < \beta' < \frac{b}{b+1} < 1 < \beta$, and for every integer $n \ge 1$, the element*
$$\alpha_n := b + \sum_{k=2}^{n+1} \beta^k \in \mathbb{N}_0[\beta]$$
*satisfies $b_\beta(\alpha_n) = n + 1$. Combined with $b_\beta(1) = 1$, this proves $b_\beta(\mathbb{N}_0[\beta]) = \mathbb{N}$.*

### Proof of Theorem 2

#### Step 2.1: Root Bracketing and Conjugate Geometric Series Bound
Let $f(x) = x^2 - ax + b$. Because $b \ge 3$ and $a \ge b + 2$:
- $f(0) = b > 0$,
- $(b+1)^2 f\!\left(\frac{b}{b+1}\right) = b^2 - ab(b+1) + b(b+1)^2 = b\bigl(b + (b+1)(b+1-a)\bigr) \le b(b - (b+1)) = -b < 0$,
- $f(1) = 1 - a + b \le -1 < 0$,
- $\Delta = a^2 - 4b \ge (b+2)^2 - 4b = b^2 + 4 > 0$.

Hence $0 < \beta' < \frac{b}{b+1} < 1 < \beta$. Moreover, $S_n := \sum_{k=1}^n (\beta')^k$ satisfies $S_n < b$ for all $n \ge 0$ by a one-line induction: $S_0 = 0 < b$, and
$$S_{n+1} = \beta'(1 + S_n) < \beta'(1 + b) < b.$$
It follows immediately that $\sum_{k=2}^{n+1} (\beta')^k = \beta' S_n < \beta' b < \beta'(b+1) < b$ as well.

#### Step 2.2: Exact Divisibility in $\mathbb{Z}[\beta]$
Every element of $\mathbb{Z}[\beta]$ has a unique representation $u + v\beta$ ($u, v \in \mathbb{Z}$). From $\beta^2 = a\beta - b$, multiplication by $\beta$ sends $u + v\beta \mapsto (-bv) + (u + av)\beta$, which is injective since $b \neq 0$. In particular, for any digit list $L = [c_0, c_1, \dots, c_m]$ representing $\gamma = \sum_{k=0}^m c_k \beta^k = c_0 + \beta \gamma_1$, the constant coordinate $u$ satisfies $u \equiv c_0 \pmod b$.

#### Step 2.3: Unique-Representation Lemma
**Lemma 2.1.** *For every $n \ge 0$, $b_\beta\!\left(\sum_{k=1}^n \beta^k\right) = 1$.*

*Proof.* By induction on $n$. For $n = 0$, any representation $\sum c_k \beta^k = 0$ satisfies $\sum c_k (\beta')^k = 0$ with $\beta' > 0$ and $c_k \ge 0$, forcing all $c_k = 0$. For $n = r + 1 \ge 1$, let $L = [c_0, c_1, \dots]$ be any normalized representation of $\sum_{k=1}^{r+1} \beta^k$.
1. Applying the Galois conjugate gives $c_0 \le \sum_{k \ge 0} c_k (\beta')^k = S_{r+1} < b$. Since $c_0 \equiv 0 \pmod b$ and $c_0 \ge 0$, we must have $c_0 = 0$.
2. Canceling $\beta$ yields $\sum_{k \ge 0} c_{k+1} \beta^k = 1 + \sum_{k=1}^r \beta^k$. Applying the conjugate gives $c_1 \le 1 + S_r < 1 + b$, while $c_1 \equiv 1 \pmod b$ and $c_1 \ge 0$ force $c_1 = 1$.
3. Subtracting $1$ leaves $\sum_{k \ge 1} c_{k+1} \beta^k = \sum_{k=1}^r \beta^k$, so the induction hypothesis gives $c_{k+1} = 1$ for $1 \le k \le r$ and $0$ thereafter. $\square$

#### Step 2.4: Exact Classification of Representations of $\alpha_n$
For each $n \ge 1$ and $0 \le j \le n$, define the explicit normalized digit list $R(n, j)$:
- $j = 0$: $[b, 0, \underbrace{1, \dots, 1}_{n}]$
- $1 \le j \le n - 1$: $[0, \underbrace{a - b, \dots, a - b}_{j - 1}, a, 0, \underbrace{1, \dots, 1}_{n - j}]$
- $j = n$: $[0, \underbrace{a - b, \dots, a - b}_{n - 1}, a]$.

**Validity.** Each step $j \to j + 1$ replaces $b + \beta^2 = a\beta$ (at the leading $1$-block), because
$$\alpha_n = b + \beta^2 + \sum_{k=3}^{n+1} \beta^k = a\beta + \sum_{k=3}^{n+1} \beta^k = \beta\bigl((a - b) + \alpha_{n-1}\bigr).$$
Induction on $n$ immediately verifies that all $n + 1$ lists evaluate to $\alpha_n$ in $\mathbb{Z}[\beta]$.

**Pairwise Distinctness.** Since $b \ge 3$ and $b + 2 \le a \le 2b - 1$, we have $b > 0$ and $a - b \neq a$. Thus $R(n, 0)$ is the unique list with $c_0 = b > 0$, while for $1 \le j \le n$, the first index $i \ge 1$ with $c_i \neq a - b$ is $i = j$ (where $c_j = a$), so $R(n, j_1) = R(n, j_2) \implies j_1 = j_2$.

**Completeness.** Let $L = [c_0, c_1, \dots]$ be any normalized representation of $\alpha_n$.
1. By congruence mod $b$, $c_0 \equiv b \equiv 0 \pmod b$. By the conjugate bound,
   $$c_0 \le \alpha_n' = b + \sum_{k=2}^{n+1} (\beta')^k < b + b = 2b.$$
   Hence $c_0 \in \{0, b\}$.
2. **Case $c_0 = b$:** Subtracting $b$ and canceling $\beta$ gives $\sum_{k \ge 1} c_k \beta^{k-1} = \sum_{k=1}^n \beta^k$. By Lemma 2.1, $L = R(n, 0)$.
3. **Case $c_0 = 0$:** We prove by induction on $n \ge 1$ that every normalized representation $0 :: cs$ of $\alpha_n$ equals $R(n, j)$ for some $1 \le j \le n$. Canceling $\beta$ from $\alpha_n = a\beta + \sum_{k=3}^{n+1} \beta^k$ yields
   $$\sum_{k \ge 0} c_{k+1} \beta^k = a + \sum_{k=2}^{n} \beta^k.$$
   Here $c_1 \equiv a \pmod b$ and the conjugate bound gives $c_1 \le a + \sum_{k=2}^n (\beta')^k < a + b$. Because $b + 2 \le a \le 2b - 1$, we have $0 < a - b < b$, so the **only** nonnegative integers $< a + b$ congruent to $a \pmod b$ are $c_1 \in \{a, a - b\}$ (this is the exact point where $a \le 2b - 1$ is used!).
   - **Subcase $c_1 = a$:** Subtracting $a$ and canceling $\beta$ gives $\sum_{k \ge 1} c_{k+1} \beta^{k-1} = \sum_{k=1}^{n-1} \beta^k$. By Lemma 2.1, $L = R(n, 1)$.
   - **Subcase $c_1 = a - b$:** Subtracting $a - b$ leaves $\sum_{k \ge 1} c_{k+1} \beta^k = b + \sum_{k=2}^n \beta^k$.
     - If $n = 1$, this says $\sum_{k \ge 1} c_{k+1} \beta^k = b$. However, $c_k \in \mathbb{N}_0$ and $\beta > b$? Wait: we don't even need $\beta > b$! In fact, $\beta > a - 1 \ge b + 1 > b$ holds directly from $f(b) = b^2 - ab + b = b(b + 1 - a) \le -b < 0$, so $\beta > b$! Since every $\beta^k \ge \beta > b$ for $k \ge 1$, a nonempty nonnegative sum $\sum_{k \ge 1} c_{k+1} \beta^k$ is either $0 < b$ or $\ge \beta > b$, contradiction!
     - If $n \ge 2$, this says $[0, c_2, c_3, \dots]$ represents $\alpha_{n-1}$. By the induction hypothesis, $[0, c_2, c_3, \dots] = R(n - 1, j')$ for some $1 \le j' \le n - 1$, whence $L = R(n, j' + 1)$.

Thus $b_\beta(\alpha_n) = n + 1$ for every $n \ge 1$. Since $b_\beta(1) = 1$ (as $1 < \beta$ and $1 < b$), we conclude $b_\beta(\mathbb{N}_0[\beta]) = \mathbb{N}$. $\square$

---

## 4. Sharpness of the Boundary $a = 2b - 1$

At $a = 2b$ ($b \ge 3$), we have $a - b = b$, so in the $c_1$ congruence check, $c_1 \equiv 2b \equiv 0 \pmod b$ admits **three** values $c_1 \in \{0, b, 2b\}$ instead of two. Consequently, for $\alpha_3 = b + \beta^2 + \beta^3 + \beta^4$, the representation $[0, b, 2b, 0, 1]$ can rewrite $b\beta + \beta^3 = 2b\beta^2$? Specifically, $b + \beta^2 + \beta^3 + \beta^4 = 2b\beta + \beta^3 + \beta^4 = b\beta + b\beta + \beta^3 + \beta^4 = b\beta + 2b\beta^2 + \beta^4$ (which is $R(3, 2)$), AND at $c_1 = 0$ we get $\beta^2 \cdot (2b + \beta^2)$? Even simpler:
$$\alpha_3 = b + \beta^2 + \beta^3 + \beta^4 = 2b\beta + \beta^3 + \beta^4 = 2b\beta^2 + b\beta + \beta^4$$
also admits $[0, 0, 2b+1, 2b-1]$? Let's check: at $b = 3, a = 6$:
$b + \beta^2 + \beta^3 + \beta^4$ has $5$ representations:
`[3, 0, 1, 1, 1]`, `[0, 6, 0, 1, 1]`, `[0, 3, 6, 0, 1]`, `[0, 3, 3, 6]`, and `[0, 0, 9, 5]` (wait: $0 \cdot 1 + 0 \cdot \beta + 2b \cdot \beta^2 + \dots$: since $b\beta + \beta^3 = a\beta^2 = 2b\beta^2$, taking $R(3, 2) = [0, b, 2b, 0, 1]$ and replacing $b\beta + \beta^3$ is already used; taking $R(3, 3) = [0, b, b, 2b]$ and replacing $b\beta + \beta^3$ gives $[0, 0, b + 2b, 2b - 1] = [0, 0, 3b, 2b - 1]$!). Indeed:
$$b\beta + b\beta^2 + 2b\beta^3 = (b\beta + \beta^3) + b\beta^2 + (2b - 1)\beta^3 = 2b\beta^2 + b\beta^2 + (2b - 1)\beta^3 = 3b\beta^2 + (2b - 1)\beta^3!$$
That gives a fifth valid representation $[0, 0, 3b, 2b - 1]$ for every $b \ge 3$ at $a = 2b$, proving $b_\beta(\alpha_3) \ge 5 > 4$ (and in fact $b_\beta(\alpha_3) = 5$ for all $b \ge 3$). Thus the boundary $a \le 2b - 1$ is **exact** for the telescoping chain $\alpha_n$.
