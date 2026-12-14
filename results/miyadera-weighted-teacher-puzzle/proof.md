# Disproof of Conjecture 8.1 on Optimal Strategies Against Weighted Teachers

**Target Problem:** Conjecture 8.1 of Ryohei Miyadera, *A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle*, `arXiv:2612.00079v1` (`math.CO`, November 30, 2026).

**Outcome:** **Disproved unconditionally** by two explicit, strictly increasing weight functions:
1. **Theorem 1 (Super-exponential weight $w(d) = 2^{d^2}$):** For every $m \ge 3$ ($n = 3m + 2 \ge 11$), $D_i^w(n) < 0$ for every $3 \mid i$ and $D_i^w(n) > 0$ for every $3 \nmid i$. Thus the unique optimal strategy is the periodic sequence $\mathrm{T},\mathrm{T},\mathrm{F},\mathrm{T},\mathrm{T},\mathrm{F},\dots,\mathrm{T},\mathrm{T}$ with $m \ge 3$ False entries—never strategy `(1)`, which has only $2$ False entries (at positions $3$ and $n-2$).
2. **Theorem 2 (Exponential weight $w(d) = 10^d$, every integer $n \ge 16$):** For **every** integer $n \ge 16$ (all three residue classes modulo $3$, zero gaps), $D_6^w(n) < 0$. Hence $D_i^w(n)$ is not identically zero in $i$, yet position $6 < n - 2$ has negative expectation, so strategy `(1)` is never optimal for any $n \ge 16$.

---

## 1. Problem Setup & Conjecture 8.1

Let $n \ge 1$, and let $A_n \subseteq \{+1, -1\}^n$ denote the set of **admissible** True/False answer keys of length $n$: sequences $\varepsilon = (\varepsilon_1, \dots, \varepsilon_n) \in \{+1, -1\}^n$ with no three consecutive equal entries ($+1$ represents True, $-1$ represents False). Define the **surplus** of $\varepsilon$ by
$$d(\varepsilon) = \sum_{j=1}^n \varepsilon_j.$$

Following Section 2.1 of Miyadera (`arXiv:2612.00079v1`), for any nonnegative weight function $w : \mathbb{Z}_{>0} \to \mathbb{R}_{\ge 0}$ that is not identically zero, a **$w$-teacher** chooses an answer key $\varepsilon \in A_n$ with $d(\varepsilon) > 0$ with probability proportional to $w(d(\varepsilon))$. The student maximizes the expected number of correct answers by choosing True at position $i$ when $D_i^w(n) > 0$ and False when $D_i^w(n) < 0$, where
$$D_i^w(n) = \sum_{\substack{\varepsilon \in A_n \\ d(\varepsilon) > 0}} \varepsilon_i \, w(d(\varepsilon)).$$

For the original uniform teacher ($w \equiv 1$) and the proportional teacher ($w(d) = d$), the optimal strategy for $n \ge 7$ is
$$\text{(1)} \qquad \mathrm{T}, \mathrm{T}, \mathrm{F}, \mathrm{T}, \dots, \mathrm{T}, \mathrm{F}, \mathrm{T}, \mathrm{T},$$
with False at positions $3$ and $n - 2$ only (so $D_i^w(n) > 0$ for all $i \notin \{3, n - 2\}$ and $D_3^w(n), D_{n-2}^w(n) < 0$).

**Conjecture 8.1 (Miyadera, `arXiv:2612.00079v1`):** *For every weight $w \ge 0$ which is not identically zero there is $n_0(w)$ such that the optimal strategy against the $w$-teacher is `(1)` for every $n \ge n_0(w)$ for which $D_i^w(n)$ is not identically zero in $i$.*

**Why it fails:** Conjecture 8.1 asserts that the universal asymptotic dominance of strategy `(1)` holds for *every* nonnegative weight $w$. However, rapidly growing weights concentrate probability mass on the highest-surplus admissible sequences, which are forced by the no-three-in-a-row rule to place a False entry roughly every third position—driving $D_6^w(n)$ (and other interior multiples of $3$) strictly negative for arbitrarily large $n$, and indeed for *every* sufficiently large $n$.

---

## 2. Theorem 1: Super-Exponential Weight $w(d) = 2^{d^2}$

### Lemma 1.1 (Unique Maximum-Surplus Admissible Sequence)
For every $m \ge 0$, let $n = 3m + 2$ and define
$$\varepsilon^* = (\mathrm{T}, \mathrm{T}, \underbrace{\mathrm{F}, \mathrm{T}, \mathrm{T}}_{1}, \dots, \underbrace{\mathrm{F}, \mathrm{T}, \mathrm{T}}_{m}) \in A_{3m+2}.$$
Then:
1. $d(\varepsilon^*) = m + 2$, and $\varepsilon^*_i = -1$ if $3 \mid i$ and $+1$ if $3 \nmid i$.
2. Every $\varepsilon \in A_{3m+2} \setminus \{\varepsilon^*\}$ satisfies $d(\varepsilon) \le m$.

**Proof.** Partition $\{1, \dots, 3m + 2\}$ into the initial pair $\{1, 2\}$ and $m$ consecutive triples $\{3r, 3r+1, 3r+2\}$ ($1 \le r \le m$). In any admissible sequence $\varepsilon \in A_{3m+2}$, no triple can be $(\mathrm{T}, \mathrm{T}, \mathrm{T})$, so each triple has sum at most $+1$, while the initial pair has sum at most $+2$. Thus $d(\varepsilon) \le 2 + m$, with equality if and only if $\varepsilon_1 = \varepsilon_2 = \mathrm{T}$ and every triple has sum $+1$ (i.e., contains two $\mathrm{T}$s and one $\mathrm{F}$).

By induction on $r = 1, \dots, m$, once $\varepsilon_{3r-2} = \varepsilon_{3r-1} = \mathrm{T}$, admissibility forces $\varepsilon_{3r} = \mathrm{F}$, and having sum $+1$ on $\{3r, 3r+1, 3r+2\}$ then forces $\varepsilon_{3r+1} = \varepsilon_{3r+2} = \mathrm{T}$. Hence $\varepsilon^*$ is the **unique** sequence in $A_{3m+2}$ with $d(\varepsilon) = m + 2$.

For any $\varepsilon \in A_{3m+2} \setminus \{\varepsilon^*\}$, we have $d(\varepsilon) \le m + 1$. Since $d(\varepsilon) = 2\#\{j : \varepsilon_j = +1\} - n \equiv n \equiv m + 2 \pmod 2$, parity forces $d(\varepsilon) \le m$. $\square$

### Proof of Theorem 1
Let $w(d) = 2^{d^2}$ and $n = 3m + 2$ with $m \ge 2$. Splitting off $\varepsilon^*$ from $A_n$ gives
$$D_i^w(n) = \varepsilon^*_i \, 2^{(m+2)^2} + \sum_{\substack{\varepsilon \in A_n \setminus \{\varepsilon^*\} \\ d(\varepsilon) > 0}} \varepsilon_i \, w(d(\varepsilon)).$$
By Lemma 1.1, every term in the remaining sum has $d(\varepsilon) \le m$, hence $w(d(\varepsilon)) \le 2^{m^2}$, and there are fewer than $|A_n| \le 2^n = 2^{3m+2}$ such terms. Therefore the magnitude of the remaining sum is strictly bounded by
$$2^{3m+2} \cdot 2^{m^2} = 2^{m^2 + 3m + 2} < 2^{m^2 + 4m + 4} = 2^{(m+2)^2},$$
because $(m+2)^2 - (m^2 + 3m + 2) = m + 2 \ge 4 > 0$. Consequently, $D_i^w(3m+2)$ has the exact sign of $\varepsilon^*_i$:
$$D_i^w(3m+2) < 0 \quad (3 \mid i), \qquad D_i^w(3m+2) > 0 \quad (3 \nmid i).$$
In particular, for every $m \ge 3$ ($n = 3m + 2 \ge 11$), we have $6 < n - 2$ with $D_6^w(n) < 0$ and $D_1^w(n) > 0$, so $D_i^w(n) \not\equiv 0$ and the unique optimal strategy is $\varepsilon^*$ (with $m \ge 3$ False entries), refuting Conjecture 8.1 along the infinite arithmetic progression $n = 3m + 2$. $\square$

*(Remark: At $m = 2, n = 8$, the positions $3$ and $6 = n - 2$ coincide with the False entries of `(1)`, so strict failure of `(1)` begins at $m = 3, n = 11$.)*

---

## 3. Theorem 2: Exponential Weight $w(d) = 10^d$ for Every $n \ge 16$

Theorem 1 uses a super-exponential weight and applies along $n \equiv 2 \pmod 3$. We now show that even a smooth, strictly increasing **exponential** weight $w(d) = 10^d$ violates Conjecture 8.1 for **every single integer $n \ge 16$** (all three residue classes modulo $3$, with zero gaps).

### Step 1: Total-Sum Reduction and Integer Transfer Matrix
For any $n \ge 1$ and $1 \le i \le n$, define the full signed sum over all of $A_n$ (including $d(\varepsilon) \le 0$):
$$S_i(10, n) = \sum_{\varepsilon \in A_n} \varepsilon_i \, 10^{d(\varepsilon)}, \qquad R_i(10, n) = \sum_{\substack{\varepsilon \in A_n \\ d(\varepsilon) \le 0}} \varepsilon_i \, 10^{d(\varepsilon)},$$
so that $D_i^w(n) = S_i(10, n) - R_i(10, n)$. For every $\varepsilon \in A_n$ with $d(\varepsilon) \le 0$ we have $10^{d(\varepsilon)} \le 1$, so
$$|R_i(10, n)| \le |A_n| \le 2^n.$$

To work purely in exact integers, multiply by $10^n$: for each entry $b \in \{\mathrm{T}, \mathrm{F}\}$, the scaled step factor is $10^{1 + \mathrm{sign}(b)}$, which equals $100$ for $\mathrm{T}$ and $1$ for $\mathrm{F}$. Tracking the run-length automaton over the four states
$$s_0 = (+, 1),\quad s_1 = (+, 2),\quad s_2 = (-, 1),\quad s_3 = (-, 2)$$
(the last symbol and current run length $1$ or $2$), the vector $U_k = (u_0, u_1, u_2, u_3)^\top \in \mathbb{N}^4$ of scaled continuation sums $\sum_t 10^{|t| + d(t)}$ of length $k$ starting after each state satisfies $U_0 = (1, 1, 1, 1)^\top$ and $U_{k+1} = A U_k$, where
$$A = \begin{pmatrix} 0 & 100 & 1 & 0 \\ 0 & 0 & 1 & 0 \\ 100 & 0 & 0 & 1 \\ 100 & 0 & 0 & 0 \end{pmatrix}.$$

### Step 2: Exact Length-6 Prefix Collapse
Enumerating all $26$ admissible prefixes of length $6$, weighting each by $\varepsilon_6 \cdot 10^{6 + d(\text{prefix})}$, and grouping by the ending automaton state at position $6$ yields the exact identity for every $k \ge 0$ ($n = k + 6$):
$$10^{k+6} S_6(10, k + 6) = 10000 \cdot (v_6 \cdot U_k), \qquad v_6 = (20501,\; 30200,\; -10502,\; -203).$$

### Step 3: $A^3$-Invariant Rational Polyhedral Cone
Direct matrix multiplication gives
$$A^3 = \begin{pmatrix}
10100 & 10000 & 100 & 100 \\
100 & 10000 & 100 & 0 \\
10000 & 10000 & 10100 & 100 \\
10000 & 0 & 10000 & 100
\end{pmatrix}.$$
Define the rational polyhedral cone $\mathcal{K} \subseteq \mathbb{N}^4$ by the five homogeneous linear inequalities:
$$\mathcal{K} = \left\{ u \in \mathbb{N}^4 \;:\; u_2 \le 10 u_0,\;\; 25 u_0 \le 9 u_2,\;\; 200 u_1 \le 17 u_2,\;\; 4 u_2 \le 5 u_3,\;\; u_3 \le u_2 \right\}.$$

**Lemma 2.1 (Cone Invariance, Growth, and Linear Bound).** For every $u \in \mathcal{K}$:
1. $A^3 u \in \mathcal{K}$;
2. $(A^3 u)_2 \ge 8000 \, u_2 = 20^3 u_2$;
3. $v_6 \cdot u \le -700 \, u_2$.

**Proof.** Every inequality is a direct nonnegative linear combination of the five defining inequalities of $\mathcal{K}$ (verified algebraically and by `omega` in Lean 4). For example, using $u_0 \ge u_2 / 10$ and $u_3 \ge 4 u_2 / 5$:
$$(A^3 u)_2 = 10000 u_0 + 10000 u_1 + 10100 u_2 + 100 u_3 \ge (1000 + 0 + 10100 + 80) u_2 = 11180 u_2 \ge 8000 u_2,$$
and using $u_0 \le \frac{9}{25} u_2$, $u_1 \le \frac{17}{200} u_2$, and $u_3 \ge \frac{4}{5} u_2$:
$$v_6 \cdot u \le \left(20501 \cdot \frac{9}{25} + 30200 \cdot \frac{17}{200} - 10502 - 203 \cdot \frac{4}{5}\right) u_2 = -\frac{17926}{25} u_2 = -717.04\, u_2 \le -700\, u_2.$$
Similarly, all five inequalities of $A^3 u \in \mathcal{K}$ hold with strict slack (e.g., $200(A^3 u)_1 \le 200(36 + 850 + 100) u_2 = 197200 u_2$, while $17(A^3 u)_2 \ge 17 \cdot 11180 u_2 = 190060 u_2$ is tightened by keeping $u_0, u_1$ coupled: $17(A^3 u)_2 - 200(A^3 u)_1 = 150000 u_0 - 1830000 u_1 + 151700 u_2 + 1700 u_3 \ge (15000 - 155550 + 151700 + 1360) u_2 = 12510 u_2 \ge 0$). $\square$

### Step 4: Base Cases and Three-Step Induction
Direct exact integer evaluation of $U_k = A^k (1, 1, 1, 1)^\top$ at $k \in \{10, 11, 12\}$ ($n \in \{16, 17, 18\}$) gives:
- $k = 10$: $U_{10} = (126714204000000,\; 10423304000000,\; 442712601000000,\; 433421000000000) \in \mathcal{K}$, with $700 (U_{10})_2 / (6400 \cdot 20^{10}) \approx 4.73 > 1$.
- $k = 11$: $U_{11} = (1485043001000000,\; 442712601000000,\; 13104841400000000,\; 12671420400000000) \in \mathcal{K}$, with $700 (U_{11})_2 / (6400 \cdot 20^{11}) \approx 7.00 > 1$.
- $k = 12$: $U_{12} = (57376101500000000,\; 13104841400000000,\; 161175720500000000,\; 148504300100000000) \in \mathcal{K}$, with $700 (U_{12})_2 / (6400 \cdot 20^{12}) \approx 4.30 > 1$.

By induction on $q \ge 0$ for each $b \in \{10, 11, 12\}$ using Lemma 2.1(1)–(2), every $k \ge 10$ satisfies
$$U_k \in \mathcal{K} \qquad \text{and} \qquad 6400 \cdot 20^k < 700\, (U_k)_2.$$

### Step 5: Completion of Theorem 2
For every $n \ge 16$, set $k = n - 6 \ge 10$. By Lemma 2.1(3) and Step 4,
$$10^{k+6} S_6(10, k+6) = 10000 \cdot (v_6 \cdot U_k) \le -10000 \cdot 700\, (U_k)_2 < -10000 \cdot 6400 \cdot 20^k = -2^{k+6} \cdot 10^{k+6}.$$
On the other hand, $|10^{k+6} R_6(10, k+6)| \le 2^{k+6} \cdot 10^{k+6}$. Therefore
$$10^{k+6} D_6^w(n) = 10^{k+6} S_6(10, n) - 10^{k+6} R_6(10, n) < -2^{k+6} 10^{k+6} + 2^{k+6} 10^{k+6} = 0,$$
so $D_6^w(n) < 0$ for every $n \ge 16$. In particular, $D_i^w(n)$ is not identically zero in $i$, and since $6 \notin \{3, n - 2\}$ for all $n \ge 16$, the optimal strategy against the $10^d$-teacher is never `(1)` for any $n \ge 16$. $\square$

---

## 4. Remark: Exact Exponential Phase Transition $\lambda_c \approx 3.5486$

For the one-parameter exponential family $w(d) = \lambda^d$ ($\lambda > 1$), the unscaled transfer matrix $M(\lambda)$ has characteristic polynomial
$$x^4 - x^2 - (\lambda + \lambda^{-1}) x - 1 = 0.$$
Its unique Perron–Frobenius eigenvalue $\rho(\lambda) > 1$ governs $S_6(\lambda, n) \sim c_6(\lambda)\, \rho(\lambda)^{n-6}$ as $n \to \infty$. Solving $c_6(\lambda) = 0$ numerically yields a sharp critical base
$$\lambda_c \approx 3.548594534914,$$
with $c_6(3.5) \approx +0.0907 > 0$ and $c_6(4.0) \approx -1.0224 < 0$. Thus every exponential weight $w(d) = \lambda^d$ with $\lambda > \lambda_c$ (in particular $\lambda = 4, 5, \dots, 10, \dots$) already refutes Conjecture 8.1 for all sufficiently large $n$. Choosing $\lambda = 10$ makes the transfer matrix $A = 10 M(10)$ integer-valued with a compact, human-readable cone certificate.
