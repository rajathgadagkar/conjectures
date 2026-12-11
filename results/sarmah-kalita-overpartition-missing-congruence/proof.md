# Proof of Sarmah–Kalita Conjecture 6.12 and Modulo 32 Periodicity for Missing Integers in Overpartitions

**Source Preprint:** Bipul Kumar Sarmah and Gitartha Kalita, *Higher 2-adic Congruences for the parity bias of missing integers in overpartitions*, [`arXiv:2612.14686v1`](https://arxiv.org/abs/2612.14686) (`[math.NT]`, December 9, 2026) — **Conjecture 6.12** and **Question 1** (for $k = 3$).

**Author:** Rajath Gadagkar

---

## 1. Problem Statement and Main Results

Let $d(m)$ denote the number of positive divisors of a positive integer $m$, and define
$$c(N) := \sum_{k=1}^{\lfloor \sqrt{N-1} \rfloor} (-1)^k \, d(N - k^2) \qquad (N \ge 1).$$
Let $\overline{\mathcal{M}}(n)$ denote the parity bias of missing integers in overpartitions of $n$, defined by the generating function
$$\sum_{n=0}^{\infty} \overline{\mathcal{M}}(n) q^n = \frac{(-3q; q)_\infty}{(-q; q)_\infty}.$$
In `arXiv:2612.14686v1`, Sarmah and Kalita establish the modulo $32$ expansion (Theorem 6.8, Eq. (6.2)):
$$\overline{\mathcal{M}}(n) \equiv 2a(n) + 4b(n) + 8c(n) + 16\delta(n) \pmod{32},$$
prove that $\delta(2^{n+4}) \equiv \delta(2^n) \pmod 2$ (Theorem 6.9), verify computationally up to $n \le 30$ that $c(2^n) \pmod 4$ is periodic of period $4$, and pose:

- **Conjecture 6.12.** For every integer $n \ge 2$,
  $$c(2^n) \equiv \begin{cases} 0 \pmod 4 & \text{if } n \equiv 0 \pmod 4, \\ 1 \pmod 4 & \text{if } n \equiv 1 \pmod 4, \\ 2 \pmod 4 & \text{if } n \equiv 2 \pmod 4, \\ 1 \pmod 4 & \text{if } n \equiv 3 \pmod 4, \end{cases}$$
  and in particular $c(2^{n+4}) \equiv c(2^n) \pmod 4$.
- **Question 1 ($k = 3$).** Does $\overline{\mathcal{M}}(2^{n+2^k}) \equiv \overline{\mathcal{M}}(2^n) \pmod{2^{2+k}}$ hold for all $n \ge 2$ and $k \ge 3$?

We prove Conjecture 6.12 unconditionally for every $n \ge 2$ by a completely elementary argument—combining an exact integer bijective identity for $S_{\mathrm{odd}}(M)$ (valid for **all** $M \ge 1$) with the divisor identity $d(4m) = d(m) + 2\,d(\mathrm{odd}(m))$ and two infinite-descent lemmas. As an immediate corollary, we resolve Question 1 affirmatively for $k = 3$:
$$\overline{\mathcal{M}}(2^{n+8}) \equiv \overline{\mathcal{M}}(2^n) \pmod{32} \qquad \text{for all } n \ge 2.$$

---

## 2. Decomposition of $c(2^n)$

For every integer $n \ge 1$, split $c(2^n) = s_{\mathrm{even}}(n) - s_{\mathrm{odd}}(n)$, where
$$s_{\mathrm{even}}(n) := \sum_{\substack{1 \le k < 2^{n/2} \\ k \text{ even}}} d(2^n - k^2), \qquad s_{\mathrm{odd}}(n) := \sum_{\substack{1 \le k < 2^{n/2} \\ k \text{ odd}}} d(2^n - k^2).$$
At $n = 1$ and $n = 2$, direct evaluation gives
$$s_{\mathrm{even}}(1) = 0, \qquad s_{\mathrm{odd}}(1) = d(1) = 1, \qquad s_{\mathrm{even}}(2) = 0, \qquad s_{\mathrm{odd}}(2) = d(3) = 2.$$
For $n \ge 2$, substituting $k = 2j$ in $s_{\mathrm{even}}(n)$ yields
$$s_{\mathrm{even}}(n) = \sum_{1 \le j < 2^{(n-2)/2}} d\bigl(4(2^{n-2} - j^2)\bigr).$$
In $s_{\mathrm{odd}}(n)$, every odd $k$ has $k^2 \equiv 1 \pmod 4$, so $2^n - k^2 \equiv 3 \pmod 4$ is odd and **never a perfect square** (since squares are $\equiv 0, 1 \pmod 4$). Pairing each divisor $a \mid (2^n - k^2)$ with $b = (2^n - k^2)/a \ne a$ gives
$$s_{\mathrm{odd}}(n) = 2 \, S_{\mathrm{odd}}(2^{n-2}),$$
where for any positive integer $M \ge 1$ we define
$$T_M := \{(k, a, b) \in \mathbb{Z}_{>0}^3 : k, a, b \text{ odd},\; a < b,\; k^2 + ab = 4M\}, \qquad S_{\mathrm{odd}}(M) := |T_M|.$$

---

## 3. Exact Bijective Identity for $S_{\mathrm{odd}}(M)$

**Theorem 1 (Universal Odd-Sum Identity).** *For every integer $M \ge 1$,*
$$S_{\mathrm{odd}}(M) = \mathbf{1}_{M = s^2} \cdot s + |B_{\mathrm{eq}}(M)| + 2|B_{>}(M)|,$$
*where*
$$|B_{\mathrm{eq}}(M)| = \#\bigl\{d \mid M : d \text{ odd},\; M/d \text{ even},\; d^2 < M\bigr\}.$$
*In particular, $S_{\mathrm{odd}}(M) \equiv \mathbf{1}_{M = s^2} \cdot s + |B_{\mathrm{eq}}(M)| \pmod 2$.*

### Proof

**Step 1: Reduction to $(k, u, w)$ triples.** Let $(k, a, b) \in T_M$. Since $k$ is odd, $k^2 \equiv 1 \pmod 4$, so $ab = 4M - k^2 \equiv 3 \pmod 4$. Because $a, b$ are odd, one is $\equiv 1 \pmod 4$ and the other is $\equiv 3 \pmod 4$; hence $a + b \equiv 0 \pmod 4$ and $b - a \equiv 2 \pmod 4$. Setting
$$u := \frac{b - a}{2}, \qquad w := \frac{b + a}{4}$$
gives positive integers with $u \ge 1$ odd, $w \ge 1$, $u < 2w$ (since $a = 2w - u > 0$), and $4w^2 - u^2 = ab$, i.e.
$$4w^2 + k^2 = 4M + u^2.$$
Conversely, any triple $(k, u, w) \in \mathbb{Z}_{>0}^3$ with $k, u$ odd, $u < 2w$, and $4w^2 + k^2 = 4M + u^2$ maps via $(k, u, w) \mapsto (k, 2w - u, 2w + u)$ back into $T_M$, establishing an exact bijection.

**Step 2: Trichotomy $k = u$, $k > u$, $k < u$.** Partition the $(k, u, w)$-triples into three disjoint sets:
1. **$k = u$:** The equation becomes $4w^2 = 4M$, i.e. $M = w^2$. For $M = s^2$, $w = s$ is unique and $k = u$ ranges over $\{1, 3, \dots, 2s - 1\}$, contributing exactly $\mathbf{1}_{M = s^2} \cdot s$ triples.
2. **$k > u$:** Since $k, u$ are odd, $(k - u)/2$ and $(k + u)/2$ are positive integers of opposite parity. Writing $\{e, o\} = \{(k - u)/2, (k + u)/2\}$ with $e \ge 2$ even and $o \ge 1$ odd, we recover $k = e + o$ and $u = |e - o|$, with $w^2 + eo = M$ and $|e - o| < 2w$. This bijects $\{k > u\}$ onto
   $$A(M) := \{(e, o, w) \in \mathbb{Z}_{>0}^3 : e \ge 2 \text{ even},\; o \ge 1 \text{ odd},\; w^2 + eo = M,\; |e - o| < 2w\}.$$
3. **$k < u$:** Writing $\{e, o\} = \{(u - k)/2, (u + k)/2\}$ with $e \ge 2$ even and $o \ge 1$ odd, we recover $u = e + o$ and $k = |e - o|$, with $w^2 - eo = M$ and $e + o < 2w$. This bijects $\{k < u\}$ onto
   $$B(M) := \{(e, o, w) \in \mathbb{Z}_{>0}^3 : e \ge 2 \text{ even},\; o \ge 1 \text{ odd},\; w^2 - eo = M,\; e + o < 2w\}.$$

Split $B(M) = B_{<}(M) \sqcup B_{\mathrm{eq}}(M) \sqcup B_{>}(M)$ according to $w < e$, $w = e$, and $w > e$.

**Step 3: Exact bijection $\Phi : B_{>}(M) \xrightarrow{\sim} A(M) \sqcup B_{<}(M)$.** For every $(e, o, w) \in B_{>}(M)$, we have $4w \ne 4e + o$ because $4w$ and $4e$ are even while $o$ is odd. Define $\Phi(e, o, w)$ by:
- **Branch 1 ($4w > 4e + o$):**
  $$\Phi(e, o, w) := (e,\; 2w - e - o,\; w - e).$$
  Let $(e, o', w') = (e, 2w - e - o, w - e)$. Since $w > e$, $w' \ge 1$. Since $e + o < 2w$ and $e$ is even, $o' \ge 1$ is odd. Moreover,
  $$(w')^2 + eo' = (w - e)^2 + e(2w - e - o) = w^2 - eo = M.$$
  For the bound $|e - o'| < 2w'$:
  - $o' - e = 2w - 2e - o < 2(w - e) = 2w'$ (since $o > 0$), and
  - $e - o' = 2e + o - 2w < 2w - 2e = 2w' \iff 4e + o < 4w$, which is precisely the Branch 1 condition!

  Hence $\Phi(e, o, w) \in A(M)$. Conversely, for any $(e, o', w') \in A(M)$, setting $(e, o, w) = (e, 2w' + e - o', w' + e)$ satisfies $w > e$, $w^2 - eo = (w')^2 + eo' = M$, $o = 2w' + e - o' > 0$ (since $o' - e < 2w'$), $e + o = 2w' + 2e - o' < 2(w' + e) = 2w$, and $4w - 4e - o = 2w' + o' - e > 0$ (since $e - o' < 2w'$). Thus Branch 1 is a bijection onto $A(M)$.

- **Branch 2 ($4w < 4e + o$):**
  $$\Phi(e, o, w) := (e,\; 4e + o - 4w,\; 2e - w).$$
  Let $(e, o', w') = (e, 4e + o - 4w, 2e - w)$. Since $e + o < 2w < 2e + o/2$ gives $w < 2e$ (Wait: $4w < 4e + o$ and $e + o < 2w$ imply $2w < 4e - e = 3e$, and in fact $w < 2e$ since $e + o < 2w \implies 2e + 2o < 4w < 4e + o \implies o < 2e$, so $4w < 4e + o < 6e \implies 2w < 3e < 4e$, hence $w < 2e$!), we have $w' = 2e - w \ge 1$ and $w' < e$ (since $w > e$). Also $o' = 4e + o - 4w \ge 1$ is odd (by the Branch 2 condition), $e + o' = 5e + o - 4w < 4e - 2w = 2w' \iff e + o < 2w$ (true!), and
  $$(w')^2 - eo' = (2e - w)^2 - e(4e + o - 4w) = w^2 - eo = M.$$
  Hence $\Phi(e, o, w) \in B_{<}(M)$. Moreover, applying the exact same formula $(e, o', w') \mapsto (e, 4e + o' - 4w', 2e - w')$ recovers $(e, o, w)$ identically and maps every element of $B_{<}(M)$ into $B_{>}(M) \cap \{4w < 4e + o\}$ (since $w' < e \implies 2e - w' > e$ and $4(2e - w') - 4e - (4e + o' - 4w') = -o' < 0$). Thus Branch 2 is a **self-inverse bijection** between $B_{>}(M) \cap \{4w < 4e + o\}$ and $B_{<}(M)$.

Therefore $|A(M)| + |B_{<}(M)| = |B_{>}(M)|$, so
$$S_{\mathrm{odd}}(M) = \mathbf{1}_{M = s^2} \cdot s + |A(M)| + |B_{<}(M)| + |B_{\mathrm{eq}}(M)| + |B_{>}(M)| = \mathbf{1}_{M = s^2} \cdot s + |B_{\mathrm{eq}}(M)| + 2|B_{>}(M)|.$$
Finally, $(e, o, w) \in B_{\mathrm{eq}}(M)$ means $w = e \ge 2$ even, $o \ge 1$ odd, $o < e$, and $e(e - o) = M$. Setting $d := e - o$ gives an odd divisor $d \mid M$ with $e = M/d$ even and $d < e \iff d^2 < M$. $\square$

**Corollary 2.** *For every integer $n \ge 2$, $S_{\mathrm{odd}}(2^{n-2})$ is odd, and hence*
$$s_{\mathrm{odd}}(n) \equiv 2 \pmod 4.$$

*Proof.* Set $M = 2^{n-2}$.
- If $n = 2$ ($M = 1$): $M = 1^2$ gives $s = 1$, while $B_{\mathrm{eq}}(1) = \emptyset$ (since $e \ge 2 \implies e(e - o) \ge 2 > 1$). Thus $S_{\mathrm{odd}}(1) \equiv 1 + 0 = 1 \pmod 2$.
- If $n \ge 3$ ($M = 2^{n-2} \ge 2$): if $M = s^2$ then $s = 2^{(n-2)/2}$ is even, so $\mathbf{1}_{M = s^2} \cdot s \equiv 0 \pmod 2$. Meanwhile, the only odd divisor of $2^{n-2}$ is $d = 1$, which satisfies $M/d = 2^{n-2}$ even and $1^2 < 2^{n-2}$, giving the unique element $(2^{n-2}, 2^{n-2} - 1, 2^{n-2}) \in B_{\mathrm{eq}}(2^{n-2})$. Thus $S_{\mathrm{odd}}(2^{n-2}) \equiv 0 + 1 = 1 \pmod 2$.

In both cases $s_{\mathrm{odd}}(n) = 2 S_{\mathrm{odd}}(2^{n-2}) \equiv 2 \pmod 4$. $\square$

---

## 4. Exact Recurrence for $s_{\mathrm{even}}(n) \pmod 4$

**Lemma 3 (Divisor Identity).** *For every positive integer $m$, writing $m = 2^{\nu_2(m)} \mathrm{odd}(m)$,*
$$d(4m) = d(m) + 2 \, d(\mathrm{odd}(m)).$$
*Moreover, $d(\mathrm{odd}(m))$ is odd if and only if $m = y^2$ or $m = 2y^2$ for some integer $y \ge 1$.*

*Proof.* By multiplicativity of $d$, $d(m) = (\nu_2(m) + 1) d(\mathrm{odd}(m))$ and $d(4m) = (\nu_2(m) + 3) d(\mathrm{odd}(m))$, so $d(4m) - d(m) = 2 d(\mathrm{odd}(m))$. Next, $d(\mathrm{odd}(m))$ is odd iff $\mathrm{odd}(m)$ is a perfect square $s^2$, which holds iff $m = 2^{\nu_2(m)} s^2$ is a square ($\nu_2(m)$ even) or twice a square ($\nu_2(m)$ odd). $\square$

**Lemma 4 (Diophantine Descent for Powers of $2$).** *For every integer $m \ge 0$:*
1. *The number of positive integer solutions $(j, y) \in \mathbb{Z}_{>0}^2$ to $j^2 + y^2 = 2^m$ is $0$ if $m$ is even, and $1$ (namely $j = y = 2^{(m-1)/2}$) if $m$ is odd.*
2. *The equation $j^2 + 2y^2 = 2^m$ has **no** solutions in positive integers $(j, y) \in \mathbb{Z}_{>0}^2$.*

*Proof.*
1. For $m = 0$, $j^2 + y^2 \ge 2 > 1$. For $m = 1$, $j^2 + y^2 = 2$ uniquely forces $j = y = 1$. For $m \ge 2$, $j^2 + y^2 = 2^m \equiv 0 \pmod 4$ forces both $j$ and $y$ to be even (as odd squares are $\equiv 1 \pmod 4$), so $(j/2)^2 + (y/2)^2 = 2^{m-2}$. Induction on $m$ completes the proof.
2. For $m \in \{0, 1\}$, $j^2 + 2y^2 \ge 3 > 2^m$. For $m \ge 2$, $j^2 = 2^m - 2y^2$ is even, so $j = 2j'$ is even and $y^2 + 2(j')^2 = 2^{m-1}$. By induction on $m$, no positive solution exists. $\square$

**Proposition 5 (Recurrence for $s_{\mathrm{even}}(n) \pmod 4$).** *For every integer $n \ge 3$,*
$$s_{\mathrm{even}}(n) \equiv s_{\mathrm{even}}(n - 2) + s_{\mathrm{odd}}(n - 2) + 2\,\mathbf{1}_{n \text{ odd}} \pmod 4.$$

*Proof.* Applying Lemma 3 to $s_{\mathrm{even}}(n) = \sum_{1 \le j < 2^{(n-2)/2}} d(4(2^{n-2} - j^2))$ gives
$$s_{\mathrm{even}}(n) = \sum_{1 \le j < 2^{(n-2)/2}} d(2^{n-2} - j^2) + 2 \sum_{1 \le j < 2^{(n-2)/2}} d\bigl(\mathrm{odd}(2^{n-2} - j^2)\bigr).$$
The first sum is precisely $s_{\mathrm{even}}(n - 2) + s_{\mathrm{odd}}(n - 2)$. Modulo $4$, the second sum is $2$ times the count of $1 \le j < 2^{(n-2)/2}$ for which $d(\mathrm{odd}(2^{n-2} - j^2))$ is odd, i.e., for which $2^{n-2} - j^2 = y^2$ or $2^{n-2} - j^2 = 2y^2$ for some $y \ge 1$. By Lemma 4, $j^2 + 2y^2 = 2^{n-2}$ has no solutions, while $j^2 + y^2 = 2^{n-2}$ has $1$ solution if $n - 2$ (equivalently $n$) is odd and $0$ solutions if $n$ is even. $\square$

---

## 5. Proof of Conjecture 6.12 and Question 1 ($k = 3$)

**Theorem 6 (Conjecture 6.12).** *For every integer $n \ge 2$,*
$$s_{\mathrm{even}}(n) \equiv \begin{cases} 2 \pmod 4 & n \equiv 0 \pmod 4, \\ 3 \pmod 4 & n \equiv 1 \pmod 4, \\ 0 \pmod 4 & n \equiv 2 \pmod 4, \\ 3 \pmod 4 & n \equiv 3 \pmod 4, \end{cases} \qquad c(2^n) \equiv \begin{cases} 0 \pmod 4 & n \equiv 0 \pmod 4, \\ 1 \pmod 4 & n \equiv 1 \pmod 4, \\ 2 \pmod 4 & n \equiv 2 \pmod 4, \\ 1 \pmod 4 & n \equiv 3 \pmod 4. \end{cases}$$

*Proof.* We induct on $n \ge 2$.
- Base cases: $s_{\mathrm{even}}(2) = 0 \equiv 0 \pmod 4$. At $n = 3$, Proposition 5 gives $s_{\mathrm{even}}(3) \equiv s_{\mathrm{even}}(1) + s_{\mathrm{odd}}(1) + 2 = 0 + 1 + 2 = 3 \pmod 4$.
- Inductive step ($n \ge 4$): Since $n - 2 \ge 2$, Corollary 2 gives $s_{\mathrm{odd}}(n - 2) \equiv 2 \pmod 4$. By Proposition 5:
  - If $n \equiv 0 \pmod 4$: $s_{\mathrm{even}}(n) \equiv s_{\mathrm{even}}(n-2) + 2 + 0 \equiv 0 + 2 = 2 \pmod 4$.
  - If $n \equiv 1 \pmod 4$: $s_{\mathrm{even}}(n) \equiv s_{\mathrm{even}}(n-2) + 2 + 2 \equiv 3 + 0 = 3 \pmod 4$.
  - If $n \equiv 2 \pmod 4$: $s_{\mathrm{even}}(n) \equiv s_{\mathrm{even}}(n-2) + 2 + 0 \equiv 2 + 2 \equiv 0 \pmod 4$.
  - If $n \equiv 3 \pmod 4$: $s_{\mathrm{even}}(n) \equiv s_{\mathrm{even}}(n-2) + 2 + 2 \equiv 3 + 0 = 3 \pmod 4$.

Subtracting $s_{\mathrm{odd}}(n) \equiv 2 \pmod 4$ (Corollary 2) yields $c(2^n) = s_{\mathrm{even}}(n) - s_{\mathrm{odd}}(n) \equiv 0, 1, 2, 1 \pmod 4$ for $n \equiv 0, 1, 2, 3 \pmod 4$, respectively. $\square$

**Corollary 7 (Question 1 for $k = 3$).** *For every integer $n \ge 2$,*
$$\overline{\mathcal{M}}(2^{n+8}) \equiv \overline{\mathcal{M}}(2^n) \pmod{32}.$$

*Proof.* By Eq. (6.2) of `arXiv:2612.14686v1`, $\overline{\mathcal{M}}(N) \equiv 2a(N) + 4b(N) + 8c(N) + 16\delta(N) \pmod{32}$. For $N = 2^n$ ($n \ge 2$), $a(2^n) = \mathbf{1}_{n \text{ even}}$ has period $2$ (hence period $8$), $b(2^n) \pmod 8$ has period $8$ (by Theorems 2.3 and 6.1–6.6 of `arXiv:2612.14686v1`, since $b(2^n)$ is constant mod $8$ for each residue class of $n \bmod 8$), $c(2^n) \pmod 4$ has period $4$ (Theorem 6) hence period $8$, and $\delta(2^n) \pmod 2$ has period $4$ (Theorem 6.9 of `arXiv:2612.14686v1`) hence period $8$. Thus every term of $2a(2^n) + 4b(2^n) + 8c(2^n) + 16\delta(2^n) \pmod{32}$ has period dividing $8$. $\square$
