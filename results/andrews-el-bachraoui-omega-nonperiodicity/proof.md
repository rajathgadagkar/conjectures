# Unconditional Proof of Andrews–El Bachraoui Conjecture 1: Nonperiodicity of $q\omega(q)$ Modulo Every Integer $m \ge 2$

**Author:** Rajath Gadagkar  
**Source Preprint:** George E. Andrews and Mohamed El Bachraoui, *Periodicity of two-color partitions and their limits*, `arXiv:2612.08279v1` (`[math.NT]`, December 4, 2026), Section 6, Conjecture 1.

---

## 1. Statement of the Conjecture and Main Theorem

Recall Watson's third-order mock theta function
$$\omega(q) := \sum_{n=0}^{\infty} \frac{q^{2n^2 + 2n}}{(q; q^2)_{n+1}^2}, \qquad (a; q)_k := \prod_{j=0}^{k-1} (1 - a q^j),$$
and write
$$q\omega(q) = \sum_{n=1}^{\infty} a(n)\, q^n = q + 2q^2 + 3q^3 + 4q^4 + 6q^5 + 8q^6 + 10q^7 + \cdots.$$
In Section 5 (Corollary 3) of `arXiv:2612.08279v1`, Andrews and El Bachraoui prove that the coefficients $a(n)$ are not eventually periodic modulo $2$, and in Section 6 they pose:

> **Conjecture 1 (Andrews–El Bachraoui, 2026).** *For every odd prime $p$, the coefficients of $q\omega(q)$ are not eventually periodic modulo $p$.*

We prove this conjecture unconditionally and simultaneously recover the $m = 2$ case in a single elementary framework:

> **Theorem 1.** *For every integer $m \ge 2$, the sequence $(a(n) \bmod m)_{n \ge 1}$ is not eventually periodic.*

Because eventual periodicity modulo $m \ge 2$ implies eventual periodicity modulo any prime divisor $p \mid m$, Theorem 1 reduces immediately to proving nonperiodicity modulo every prime $p \ge 2$.

---

## 2. Proof

### Lemma 1 (Watson's Identity and Divisor-Sum Formula)

Define the integer sequence $(c(M))_{M \ge 1}$ by
$$\sum_{M=1}^{\infty} c(M)\, q^M := (q^2; q^2)_\infty \, q\omega(q),$$
with $c(M) := 0$ for $M \le 0$. Then for every integer $M \ge 1$,
$$c(M) = \sum_{\substack{d \mid (4M - 1) \\ 3d^2 < 4M - 1}} 2\chi_{-4}(d) + \sum_{\substack{d \mid (4M - 1) \\ 3d^2 = 4M - 1}} \chi_{-4}(d),$$
where $\chi_{-4}(d) = (-1)^{(d-1)/2}$ for odd $d \ge 1$.

*Proof.* By Watson's classical Appell–Lerch identity for $(q^2; q^2)_\infty \, \omega(q)$ (Watson, *J. London Math. Soc.* 11 (1936), pp. 64–66),
$$(q^2; q^2)_\infty \, \omega(q) = \sum_{n=-\infty}^{\infty} \frac{(-1)^n q^{3n^2 + 3n}}{1 - q^{2n+1}} = \sum_{n=0}^{\infty} (-1)^n q^{3n^2 + 3n} \frac{1 + q^{2n+1}}{1 - q^{2n+1}}.$$
Multiplying both sides by $q$ and expanding $\frac{1 + q^{2n+1}}{1 - q^{2n+1}} = 1 + 2\sum_{k=1}^{\infty} q^{k(2n+1)}$ yields
$$c(M) = \sum_{\substack{n \ge 0 \\ 3n^2 + 3n + 1 = M}} (-1)^n + 2 \sum_{\substack{n \ge 0,\; k \ge 1 \\ 3n^2 + 3n + 1 + k(2n+1) = M}} (-1)^n.$$
We claim that $(n, k) \mapsto d = 2n + 1$ is a bijection between pairs $(n, k) \in \mathbb{Z}_{\ge 0}^2$ solving $3n^2 + 3n + 1 + k(2n+1) = M$ and positive divisors $d \mid (4M - 1)$ satisfying $3d^2 \le 4M - 1$, with $k = 0 \iff 3d^2 = 4M - 1$:

- **Forward:** Multiplying $M = 3n^2 + 3n + 1 + k(2n+1)$ by $4$ and subtracting $1$ gives the identity
  $$4M - 1 = 12n^2 + 12n + 3 + 4k(2n+1) = (2n+1)\bigl(3(2n+1) + 4k\bigr).$$
  Thus $d = 2n + 1$ divides $4M - 1$ with quotient $e = 3d + 4k \ge 3d$ (equality iff $k = 0$), so $3d^2 \le de = 4M - 1$.
- **Reverse:** Let $d \ge 1$ divide $4M - 1$ with $3d^2 \le 4M - 1$, and set $e = (4M - 1)/d$. Since $4M - 1$ is odd, $d$ is odd, so $d = 2n + 1$ for a unique $n \ge 0$. From $d \cdot e = 4M - 1 \equiv 3 \pmod 4$ and $d^2 \equiv 1 \pmod 4$, multiplying by $d$ gives $e \equiv 3d \pmod 4$. Since $3d^2 \le de$ gives $e \ge 3d$ (equality iff $3d^2 = 4M - 1$), $k := (e - 3d)/4 \in \mathbb{Z}_{\ge 0}$ is uniquely determined and satisfies $3n^2 + 3n + 1 + k(2n+1) = M$.

Finally, $(-1)^n = (-1)^{(d-1)/2} = \chi_{-4}(d)$, completing the proof. $\square$

---

### Lemma 2 (Exact Cancellation at $M_k = 3k^2 + 3k + 1$)

For $k \ge 0$, set $N := 2k + 1$ and $M_k := 3k^2 + 3k + 1 = \frac{3N^2 + 1}{4}$. Whenever $3 \nmid N$,
$$c(M_k) = \chi_{-4}(N) + 2 \sum_{\substack{u \mid N^2 \\ N/3 < u < N}} \chi_{-4}(u).$$
In particular, if $N = q > 3$ is prime with $q \equiv 1 \pmod 4$, then $c(M_k) = 1$.

*Proof.* We have $4M_k - 1 = 3N^2$, so $3d^2 \le 4M_k - 1 \iff d \le N$, with equality iff $d = N$. Since $\gcd(3, N) = 1$, every positive divisor $d \mid 3N^2$ is uniquely of the form $u$ or $3u$ for a divisor $u \mid N^2$ (necessarily odd). The unique equality term is $d = N$, contributing $\chi_{-4}(N)$.

For strict divisors $d < N$, partition the divisors $u \mid N^2$ with $u < N$ into two disjoint sets (note $3u \ne N$ since $3 \nmid N$):
1. $A = \{u \mid N^2 : 3u < N\}$: both $d = u < N$ and $d = 3u < N$ appear in the strict sum, and because $\chi_{-4}(3u) = \chi_{-4}(3)\chi_{-4}(u) = -\chi_{-4}(u)$, their contributions $2\chi_{-4}(u) + 2\chi_{-4}(3u) = 0$ cancel pairwise.
2. $B = \{u \mid N^2 : N/3 < u < N\}$: here $u < N$ contributes $2\chi_{-4}(u)$, while $3u > N$ does not appear.

Every strict divisor of the form $3u < N$ satisfies $u < N/3$ and hence belongs to the paired set $A$. Thus $c(M_k) = \chi_{-4}(N) + 2\sum_{u \in B} \chi_{-4}(u)$. When $N = q > 3$ is prime with $q \equiv 1 \pmod 4$, the divisors of $q^2$ are $1, q, q^2$, so $B = \emptyset$ and $c(M_k) = \chi_{-4}(q) = 1$. $\square$

---

### Lemma 3 (Pentagonal Gap Midpoints and Telescoping Periodicity Modulo $p$)

Suppose $(a(n) \bmod p)_{n \ge 1}$ is eventually periodic modulo a prime $p$ with period $T \ge 1$ and preperiod $N_0 \ge 1$, meaning $a(n + T) \equiv a(n) \pmod p$ for all $n \ge N_0$. Let $D := N_0 + T - 1$. Then:
1. For every $k_1, k_2 \ge 0$ with $2k_1 + 1 > D$, $2k_2 + 1 > D$, and $k_1 \equiv k_2 \pmod{2pT}$, we have $c(M_{k_1}) \equiv c(M_{k_2}) \pmod p$.
2. For every $k$ with $2k + 1 > D + T$, we have $c(M_k + T) \equiv c(M_k) \pmod p$.

*Proof.* By eventual periodicity, setting $a(n) = 0$ for $n \le 0$, the formal power series
$$(1 - q^T)\, q\omega(q) \equiv P(q) := \sum_{i=0}^{D} p_i q^i \pmod p$$
is a polynomial of degree at most $D$ with $p_0 = 0$. Multiplying by Euler's pentagonal series
$$E(q) := (q^2; q^2)_\infty = \sum_{j \in \mathbb{Z}} (-1)^j q^{e(j)}, \qquad e(j) := j(3j - 1) \ge 0,$$
gives, for every integer $m \ge 1$,
$$c(m) - c(m - T) \equiv [q^m]\bigl(P(q) E(q)\bigr) = \sum_{\substack{j \in \mathbb{Z},\; 0 \le i \le D \\ e(j) + i = m}} (-1)^j p_i \pmod p.$$

For (2): when $2k + 1 > D + T$, for every $|j| \le k$ we have $e(j) \le e(-k) = 3k^2 + k$, so $e(j) + i \le 3k^2 + k + D < 3k^2 + 3k + 1 + T = M_k + T$; and for every $|j| \ge k + 1$ we have $e(j) \ge e(k+1) = 3k^2 + 5k + 2 > M_k + T$ (since $2k + 1 > T$). Hence $[q^{M_k + T}](P(q)E(q)) = 0$, giving $c(M_k + T) \equiv c(M_k) \pmod p$.

For (1): summing $c(m) - c(m - T) \equiv [q^m](P(q)E(q)) \pmod p$ along the arithmetic progression $m = M - rT$ ($r = 0, 1, \dots, \lfloor (M-1)/T \rfloor$) telescopes to (since $c(m) = 0$ for $m \le 0$ and $p_0 = 0$)
$$c(M) \equiv \sum_{\substack{j \in \mathbb{Z},\; 0 \le i \le D \\ e(j) + i \le M \\ e(j) + i \equiv M \pmod T}} (-1)^j p_i \pmod p.$$
Now set $M = M_k = 3k^2 + 3k + 1$ with $2k + 1 > D$.
- If $|j| \le k$, then $e(j) \le 3k^2 + k$, so $e(j) + i \le 3k^2 + k + D < M_k$ for all $0 \le i \le D$.
- If $|j| \ge k + 1$, then $e(j) \ge 3k^2 + 5k + 2 > M_k$, so $e(j) + i > M_k$ for all $0 \le i \le D$.

Hence the cutoff $e(j) + i \le M_k$ is equivalent to $|j| \le k$ with zero boundary terms:
$$c(M_k) \equiv \sum_{j=-k}^{k} w_{M_k \bmod T}(j) \pmod p, \qquad w_r(j) := (-1)^j \sum_{\substack{0 \le i \le D \\ e(j) + i \equiv r \pmod T}} p_i.$$
Because $(-1)^{j + 2T} = (-1)^j$ and $e(j + 2T) - e(j) = 2T(6j + 6T - 1) \equiv 0 \pmod T$, the weight $w_r(j)$ is periodic in $j$ of period $2T$. Shifting $k$ to $k + 2pT$ adds two contiguous blocks of length $2pT$ (each comprising $p$ full periods of length $2T$):
$$\sum_{j=-(k+2pT)}^{k+2pT} w_r(j) - \sum_{j=-k}^{k} w_r(j) = \sum_{j=k+1}^{k+2pT} w_r(j) + \sum_{j=-(k+2pT)}^{-(k+1)} w_r(j) = 2p \sum_{j=0}^{2T-1} w_r(j) \equiv 0 \pmod p.$$
Finally, $M_{k + 2pT} - M_k = 6pT(2k + 2pT + 1) \equiv 0 \pmod T$, so $M_{k + 2pT} \equiv M_k \pmod T$. Inducting on the multiple of $2pT$ gives $c(M_{k_1}) \equiv c(M_{k_2}) \pmod p$. $\square$

---

### Lemma 4 (Elementary Primes $q \equiv 1 \pmod Q$ and Minimal-Pair Uniqueness)

1. For every integer $Q \ge 2$, there exist infinitely many primes $q \equiv 1 \pmod Q$.
2. For any two distinct primes $q_1, q_2 > 3$, the set
   $$\mathcal{S} := \left\{ (x, y) \in \mathbb{Z}^2 : \frac{1}{3} < q_1^x q_2^y < 1 \right\}$$
   is nonempty. Moreover, if $(x_0, y_0) \in \mathcal{S}$ minimizes $|x| + |y|$ and $a := |x_0|$, $b := |y_0|$, then $a \ge 1$, $b \ge 1$, and $(x_0, y_0)$ is the **unique** element of $\mathcal{S} \cap ([-a, a] \times [-b, b])$.

*Proof.*
1. *(Elementary cyclotomic proof.)* Given any finite set of primes $\{p_1, \dots, p_r\}$ containing all primes $\le Q$, set $A = Q \prod_{i=1}^r p_i$ and choose $m \ge 1$ large enough that $|\Phi_Q(mA)| > 1$, where $\Phi_Q(X) \in \mathbb{Z}[X]$ is the $Q$-th cyclotomic polynomial. Since $\Phi_Q(0) = 1$ for $Q \ge 2$, we have $\Phi_Q(mA) \equiv 1 \pmod{mA}$, so any prime divisor $q \mid \Phi_Q(mA)$ is coprime to $mA$ (hence $q \nmid Q$ and $q \notin \{p_1, \dots, p_r\}$). Let $d = \operatorname{ord}_q(mA)$. Since $q \mid \Phi_Q(mA) \mid (mA)^Q - 1$, we have $d \mid Q$. If $d < Q$, then $(X^d - 1)\Phi_Q(X) \mid (X^Q - 1)$ in $\mathbb{Z}[X]$, so $mA \bmod q$ would be a multiple root of $X^Q - 1$ over $\mathbb{F}_q$, forcing its derivative $Q(mA)^{Q-1} \equiv 0 \pmod q$, contradicting $\gcd(q, QmA) = 1$. Hence $d = Q$, and Fermat's Little Theorem gives $Q \mid (q - 1)$.

2. Let $\alpha := \frac{\log q_1}{\log q_2}$. Since $q_1 \ne q_2$ are primes, unique factorization implies $\alpha \notin \mathbb{Q}$. Choose an integer $K > \frac{\log q_2}{\log 3}$. Partitioning $[0, 1)$ into $K$ subintervals $[j/K, (j+1)/K)$ and applying the pigeonhole principle to the $K + 1$ fractional parts $\{n\alpha\}$ ($0 \le n \le K$) produces $0 \le n_1 < n_2 \le K$ with $|\{n_2\alpha\} - \{n_1\alpha\}| < 1/K$. Setting $x_1 = n_2 - n_1 \ge 1$ and $y_1 = \lfloor n_1\alpha \rfloor - \lfloor n_2\alpha \rfloor \in \mathbb{Z}$ gives
   $$0 < |x_1 \alpha + y_1| < \frac{1}{K} < \frac{\log 3}{\log q_2} \implies 0 < |x_1 \log q_1 + y_1 \log q_2| < \log 3.$$
   Taking $(x, y) = \pm(x_1, y_1)$ with $x\log q_1 + y\log q_2 < 0$ yields $1/3 < q_1^x q_2^y < 1$, so $\mathcal{S} \ne \emptyset$.

   Choose $(x_0, y_0) \in \mathcal{S}$ minimizing $|x| + |y|$ and set $a = |x_0|, b = |y_0|$. If $a = 0$, then $1/3 < q_2^{y_0} < 1$, impossible since $q_2 > 3$ implies $q_2^{-1} < 1/3$ and $q_2^0 = 1$; similarly $b \ge 1$. Now let $(x, y) \in \mathcal{S} \cap ([-a, a] \times [-b, b])$. By minimality, $|x| + |y| \ge a + b$, which forces $|x| = a$ and $|y| = b$, leaving four corners $(\pm a, \pm b)$:
   - $(a, b)$ satisfies $q_1^a q_2^b > 1 \implies \notin \mathcal{S}$;
   - $(-a, -b)$ satisfies $q_1^{-a} q_2^{-b} < 1/9 < 1/3 \implies \notin \mathcal{S}$;
   - $(-x_0, -y_0)$ satisfies $q_1^{-x_0} q_2^{-y_0} = (q_1^{x_0} q_2^{y_0})^{-1} > 1 \implies \notin \mathcal{S}$.
   Hence $(x, y) = (x_0, y_0)$ is unique. $\square$

---

### Proof of Theorem 1

Suppose for contradiction that $(a(n) \bmod m)_{n \ge 1}$ is eventually periodic for some $m \ge 2$, and let $p$ be a prime factor of $m$. Then $(a(n) \bmod p)_{n \ge 1}$ is eventually periodic with some period $T \ge 1$ and preperiod $N_0 \ge 1$; set $D = N_0 + T - 1$.

**Case 1: $p = 2$.** Choose $k$ with $2k + 1 > D + T$ (note this also implies $6k + 6 > T$). By Lemma 3(2), $c(M_k + T) \equiv c(M_k) \pmod 2$. By Lemma 1, $c(M)$ is odd if and only if $4M - 1 = 3d^2$ for some odd $d$, i.e., $M = M_n$ for some $n \ge 0$. Thus $c(M_k) \equiv 1 \pmod 2$. On the other hand,
$$M_k < M_k + T < M_k + 6k + 6 = M_{k+1},$$
so $M_k + T$ is not of the form $M_n$, whence $c(M_k + T) \equiv 0 \pmod 2$, a contradiction.

**Case 2: $p \ge 3$ is an odd prime.** By Lemma 4(1), choose two distinct primes $q_1, q_2 > \max(3, D)$ satisfying
$$q_1 \equiv q_2 \equiv 1 \pmod{4pT}.$$
1. Set $N_1 := q_1$ and $k_1 := (q_1 - 1)/2$. Then $2k_1 + 1 = q_1 > D$, $k_1 \equiv 0 \pmod{2pT}$, and $q_1 \equiv 1 \pmod 4$, so Lemma 2 gives
   $$c(M_{k_1}) = 1.$$
2. By Lemma 4(2), let $(x_0, y_0) \in \mathcal{S}$ minimize $|x| + |y|$ for $(q_1, q_2)$, with $a = |x_0| \ge 1$ and $b = |y_0| \ge 1$. Set $N_2 := q_1^a q_2^b$ and $k_2 := (N_2 - 1)/2$. Then $2k_2 + 1 = N_2 > q_1 > D$, $N_2 \equiv 1^a \cdot 1^b = 1 \pmod{4pT}$ (so $k_2 \equiv 0 \pmod{2pT}$), and $3 \nmid N_2$. Every divisor $u \mid N_2^2$ has the unique form $u = q_1^{a+x} q_2^{b+y}$ with $(x, y) \in [-a, a] \times [-b, b]$, and satisfies $\chi_{-4}(u) = 1$ (since $q_1 \equiv q_2 \equiv 1 \pmod 4$). Moreover,
   $$\frac{N_2}{3} < u < N_2 \iff \frac{1}{3} < q_1^x q_2^y < 1 \iff (x, y) \in \mathcal{S} \cap \bigl([-a, a] \times [-b, b]\bigr).$$
   By Lemma 4(2), this intersection consists of the single pair $\{(x_0, y_0)\}$, so Lemma 2 yields
   $$c(M_{k_2}) = \chi_{-4}(N_2) + 2 \cdot 1 = 3.$$
3. Since $2k_1 + 1 > D$, $2k_2 + 1 > D$, and $k_1 \equiv k_2 \equiv 0 \pmod{2pT}$, Lemma 3(1) gives
   $$1 = c(M_{k_1}) \equiv c(M_{k_2}) = 3 \pmod p,$$
   forcing $p \mid 2$, which contradicts that $p$ is an odd prime. $\square$
