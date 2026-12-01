# Proof: Mandal–Mohan Conjecture 1.19 on Fibonacci Generalized Harmonic Means

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Target Preprint:** Mandal and Mohan, [arXiv:2611.32519](https://arxiv.org/abs/2611.32519) (November 2026)  
**Target Statement:** Conjecture 1.19 — *For every integer $k \ge 3$, the generalized harmonic mean $S_{n,k} = n^k / \sum_{i=1}^n F_i^{-k}$ is an integer if and only if $n \in \{1, 2\}$.*  
**Outcome:** **Proved.**

---

## 1. Setup

Let $F_1 = 1, F_2 = 1, F_3 = 2, \dots$ be the Fibonacci sequence and $L_n$ the Lucas sequence ($L_0 = 2, L_1 = 1$). Write the reduced fraction

$$
\sum_{i=1}^n \frac{1}{F_i^k} = \frac{U_{n,k}}{V_{n,k}}, \qquad \gcd(U_{n,k}, V_{n,k}) = 1.
$$

Then $S_{n,k} = \frac{n^k V_{n,k}}{U_{n,k}} \in \mathbb{N}$ if and only if $U_{n,k} \mid n^k$ (since $\gcd(U_{n,k}, V_{n,k}) = 1$). In particular, if $U_{n,k} > n^k$ then $S_{n,k} \notin \mathbb{N}$.

Since $F_1 = F_2 = 1$:
- For $n = 1$: $S_{1,k} = 1^k / 1 = 1 \in \mathbb{N}$.
- For $n = 2$: $S_{2,k} = 2^k / 2 = 2^{k-1} \in \mathbb{N}$ for all $k \ge 1$.

It remains to show that $S_{n,k} \notin \mathbb{N}$ for every $n \ge 3$ and $k \ge 3$.

---

## 2. Small Cases: $n = 3, 4, 5$

- **Case $n = 3$:** $\sum_{i=1}^3 F_i^{-k} = 1 + 1 + 2^{-k} = \frac{2^{k+1} + 1}{2^k}$, which is already in lowest terms, so $U_{3,k} = 2^{k+1} + 1$. Thus $S_{3,k} \in \mathbb{N} \iff (2^{k+1} + 1) \mid 3^k$, i.e., $2^{k+1} + 1 = 3^a$ for some $a \ge 1$. For $k \ge 3$, $2^{k+1} \equiv 0 \pmod{16}$, so $3^a \equiv 1 \pmod{16}$, forcing $4 \mid a$. Then $5 \mid (3^4 - 1) \mid (3^a - 1) = 2^{k+1}$, contradiction.
- **Case $n = 4$:** $F_4 = 3$, so $\sum_{i=1}^4 F_i^{-k} = \frac{2 \cdot 6^k + 3^k + 2^k}{6^k}$. Since $2 \nmid (2 \cdot 6^k + 3^k + 2^k)$ and $3 \nmid (2 \cdot 6^k + 3^k + 2^k)$, the numerator is coprime to $6^k$, so $U_{4,k} = 2 \cdot 6^k + 3^k + 2^k > 4^k$ for all $k \ge 1$.
- **Case $n = 5$:** $F_5 = 5$, so $U_{5,k} = 2 \cdot 30^k + 15^k + 10^k + 6^k$ is coprime to $30^k$ (not divisible by $2, 3,$ or $5$), hence $U_{5,k} > 5^k$ for all $k \ge 1$.

---

## 3. Combined $2$-adic and $3$-adic Valuations for All $n \ge 6$

Recall the exact $p$-adic valuations of Fibonacci numbers:
- For $p = 2$: $\nu_2(F_m) = 0$ if $3 \nmid m$; $\nu_2(F_m) = 1$ if $m \equiv 3 \pmod 6$; and $\nu_2(F_m) = \nu_2(m) + 2$ if $6 \mid m$.
- For $p = 3$: $\nu_3(F_m) = 0$ if $4 \nmid m$, and $\nu_3(F_m) = \nu_3(m) + 1$ if $4 \mid m$.

### 3.1. Exact $2$-adic Valuation of $V_{n,k}$
For $n \ge 6$, let $h_2 \ge 0$ be the largest integer with $6 \cdot 2^{h_2} \le n$. Then $6 \cdot 2^{h_2}$ is the **unique** index $m \in \{1, \dots, n\}$ maximizing $\nu_2(F_m)$ (since $2 \cdot (6 \cdot 2^{h_2}) > n$ and $3 \cdot (6 \cdot 2^{h_2}) > n$). Hence the unique term of strictly largest $2$-adic denominator cannot cancel, giving

$$
\nu_2(V_{n,k}) = k(h_2 + 3), \qquad 2^{h_2 + 3} = \frac{4}{3}(6 \cdot 2^{h_2}) > \frac{2n}{3}.
$$

### 3.2. Exact $3$-adic Valuation of $V_{n,k}$ via Lucas Non-Cancellation
For $n \ge 6$, let $h_3 \ge 0$ be the largest integer with $R := 4 \cdot 3^{h_3} \le n$. The indices in $\{1, \dots, n\}$ maximizing $\nu_3(F_m) = h_3 + 1$ are either $\{R\}$ alone (if $2R > n$) or $\{R, 2R\}$ (if $2R \le n < 3R$).
- If $\{R\}$ is unique, $\nu_3(V_{n,k}) = k(h_3 + 1)$ immediately.
- If both $R$ and $2R$ lie in $\{1, \dots, n\}$, their combined contribution is

$$
\frac{1}{F_R^k} + \frac{1}{F_{2R}^k} = \frac{L_R^k + 1}{F_{2R}^k}.
$$

  By induction on $h \ge 0$, $L_{4 \cdot 3^h} \equiv 1 \pmod 3$ (base $L_4 = 7 \equiv 1 \pmod 3$, step $L_{3m} = L_m^3 - 3(-1)^m L_m \equiv L_m^3 \equiv 1 \pmod 3$). Therefore $L_R^k + 1 \equiv 1^k + 1 \equiv 2 \not\equiv 0 \pmod 3$, so no $3$-adic cancellation occurs! Thus in both cases,

$$
\nu_3(V_{n,k}) = k(h_3 + 1), \qquad 3^{h_3 + 1} = \frac{3}{4}(4 \cdot 3^{h_3}) > \frac{n}{4}.
$$

### 3.3. Conclusion for $n \ge 6$
Since $U_{n,k} = V_{n,k} \sum_{i=1}^n F_i^{-k} > V_{n,k}$ and $\gcd(2, 3) = 1$,

$$
U_{n,k} > V_{n,k} \ge \left(2^{h_2 + 3} \cdot 3^{h_3 + 1}\right)^k > \left(\frac{2n}{3} \cdot \frac{n}{4}\right)^k = \left(\frac{n^2}{6}\right)^k \ge n^k
$$

for every $n \ge 6$ and $k \ge 1$. Hence $U_{n,k} \nmid n^k$ and $S_{n,k} \notin \mathbb{N}$. $\blacksquare$
