# Refutation of Question 2.4 of Romaniv (`arXiv:2612.09557v1`)

## 1. Problem Statement

In *Clear Rings, Unit-Regular Stable Range One, and Peirce--Schur Decompositions* (`arXiv:2612.09557v1`, December 6, 2026), Oleh Romaniv studies associative rings $R$ with identity $1 \neq 0$:

- $U(R)$ denotes the group of units of $R$.
- $U_{\mathrm{reg}}(R) = \{ r \in R : \exists v \in U(R),\; r v r = r \}$ denotes the set of **unit-regular** elements.
- $R$ is **clear** (equivalently $G$-clean or unit-clean) if every $a \in R$ can be written as $a = r + u$ with $r \in U_{\mathrm{reg}}(R)$ and $u \in U(R)$.
- $R$ is **$2$-good** (Vámos, 2005) if every $a \in R$ is a sum of two units ($a = u + v$ with $u, v \in U(R)$). Since $U(R) \subseteq U_{\mathrm{reg}}(R)$, every $2$-good ring is clear.
- $R$ has **stable range one** ($\mathrm{sr}(R) = 1$) if whenever $Ra + Rb = R$ ($a, b \in R$), there exists $z \in R$ such that $a + bz \in U(R)$.
- $R$ has **unit-regular stable range one** ($\mathrm{ursr}(R) = 1$) if whenever $Ra + Rb = R$ ($a, b \in R$), there exists $r \in U_{\mathrm{reg}}(R)$ such that $a + br \in U(R)$.

After showing that $C([0, 1], \mathbb{R})$ is a commutative $2$-good (hence clear) ring with $\mathrm{ursr}(R) \neq 1$ (where $\mathrm{sr}(R) = 2 \neq 1$) and proving that every commutative semilocal clear ring satisfies $\mathrm{ursr}(R) = 1$, Romaniv poses:

> **Question 2.4 (`arXiv:2612.09557v1`, Section 2).** *Does every commutative clear ring $R$ of stable range one satisfy $\mathrm{ursr}(R) = 1$?*

## 2. Main Result

**Theorem.** *Question 2.4 has a **negative** answer. There exists a countable commutative integral domain $R$ (a $\mathbb{Q}$-algebra obtained as an ascending union of countable UFDs) such that:*
1. *Every element of $R$ is a sum of two units ($R$ is $2$-good, and therefore clear).*
2. *$\mathrm{sr}(R) = 1$.*
3. *$\mathrm{ursr}(R) \neq 1$ (indeed, there exist $p, q \in R$ such that the unimodular pair $(a_0, b_0) = (1 + pq, -p)$ admits no $r \in U_{\mathrm{reg}}(R) = \{0\} \cup U(R)$ with $a_0 + b_0 r \in U(R)$).*

## 3. Preliminaries on Domains

**Lemma 1 (Unit-regular elements in an integral domain).** *In any commutative integral domain $R$, $U_{\mathrm{reg}}(R) = \{0\} \cup U(R)$.*

*Proof.* Clearly $0 = 0 \cdot 1 \cdot 0 \in U_{\mathrm{reg}}(R)$ and every $u \in U(R)$ satisfies $u u^{-1} u = u \in U_{\mathrm{reg}}(R)$. Conversely, if $r \in U_{\mathrm{reg}}(R)$, pick $v \in U(R)$ with $r v r = r$. Then $r(rv - 1) = 0$. Since $R$ is a domain, either $r = 0$ or $rv = 1$, in which case $r \in U(R)$. $\square$

**Lemma 2 (Witness criterion).** *Let $R$ be a commutative integral domain and $p, q \in R$. Set $a_0 = 1 + pq$ and $b_0 = -p$. Then $1 \cdot a_0 + q \cdot b_0 = 1$, so $Ra_0 + Rb_0 = R$. If $1 + pq \notin U(R)$ and $1 + p(q - u) \notin U(R)$ for every $u \in U(R)$, then $\mathrm{ursr}(R) \neq 1$.*

*Proof.* By Lemma 1, any $r \in U_{\mathrm{reg}}(R)$ is either $r = 0$ (giving $a_0 + b_0 \cdot 0 = 1 + pq \notin U(R)$) or $r = u \in U(R)$ (giving $a_0 + b_0 u = 1 + p(q - u) \notin U(R)$). $\square$

## 4. The Characteristic-Zero Polynomial Obstruction

**Lemma 3 (Trinomial lemma).** *Let $K$ be a field of characteristic $0$, let $c_1, c_2, c_3 \in K^\times$, and let $d, e \in \mathbb{Z}_{\ge 0}$. If*
$$c_1 + c_2 s^d = c_3 (1 - s)^e \quad \text{in } K[s],$$
*then either $(d, e) = (0, 0)$ or $(d, e) = (1, 1)$.*

*Proof.* The coefficients of $s^0, s^1, s^2$ in $c_3 (1 - s)^e$ are $c_3$, $-e c_3$, and $\binom{e}{2} c_3$.
- If $e \ge 2$, all three coefficients are nonzero since $\mathrm{char}(K) = 0$ and $c_3 \neq 0$. Yet $c_1 + c_2 s^d$ has at most two nonzero coefficients (at $s^0$ and $s^d$): the coefficient of $s^1$ vanishes if $d \neq 1$, and the coefficient of $s^2$ vanishes if $d = 1$, a contradiction.
- If $e = 0$, the right-hand side is $c_3$; comparing the coefficient of $s^d$ forces $d = 0$.
- If $e = 1$, the right-hand side is $c_3 - c_3 s$, whose $s^1$-coefficient $-c_3$ is nonzero, forcing $d = 1$. $\square$

**Lemma 4 (Six-case Laurent classification).** *Let $K$ be a field of characteristic $0$, let $A, B, C \in K^\times$, and let $k, m, a, b \in \mathbb{Z}$ with $(k, m) \neq (0, 0)$. Suppose*
$$A + B s^k (1 - s)^m = C s^a (1 - s)^b \quad \text{in } K(s).$$
*Set $d_0 = \min(0, k, a)$ and $e_0 = \min(0, m, b)$, and write $(k_0, k_1, k_2) = (-d_0, k - d_0, a - d_0) \in \mathbb{Z}_{\ge 0}^3$ and $(m_0, m_1, m_2) = (-e_0, m - e_0, b - e_0) \in \mathbb{Z}_{\ge 0}^3$. Then $(k, m, a, b)$ and $(A, B, C)$ fall into exactly one of the following six cases:*

| Case | $(k, m, a, b)$ | $(k_0, m_0; k_1, m_1; k_2, m_2)$ | Coefficient relations |
| :-: | :-: | :-: | :-: |
| 1 | $(1, 0, 0, 1)$ | $(0,0;\; 1,0;\; 0,1)$ | $A = C,\; B = -C$ |
| 2 | $(0, 1, 1, 0)$ | $(0,0;\; 0,1;\; 1,0)$ | $A = -B,\; C = -B$ |
| 3 | $(-1, 0, -1, 1)$ | $(1,0;\; 0,0;\; 0,1)$ | $B = C,\; A = -C$ |
| 4 | $(0, -1, 1, -1)$ | $(0,1;\; 0,0;\; 1,0)$ | $B = -A,\; C = -A$ |
| 5 | $(1, -1, 0, -1)$ | $(0,1;\; 1,0;\; 0,0)$ | $A = C,\; B = C$ |
| 6 | $(-1, 1, -1, 0)$ | $(1,0;\; 0,1;\; 0,0)$ | $A = C,\; B = C$ |

*Proof.* Clearing denominators by multiplying by $s^{-d_0} (1 - s)^{-e_0}$ yields the polynomial identity
$$A s^{k_0} (1 - s)^{m_0} + B s^{k_1} (1 - s)^{m_1} = C s^{k_2} (1 - s)^{m_2} \quad \text{in } K[s],$$
where $\min(k_0, k_1, k_2) = 0$, $\min(m_0, m_1, m_2) = 0$, and not all six exponents vanish (since $(k, m) \neq (0, 0)$).
- Evaluating at $s = 0$ leaves only the terms with $k_i = 0$ (each equal to its scalar coefficient). Since $A, B, C \neq 0$, it is impossible for exactly one of $k_0, k_1, k_2$ to be $0$; thus **at least two** of $k_0, k_1, k_2$ vanish.
- Symmetrically, evaluating at $s = 1$ shows **at least two** of $m_0, m_1, m_2$ vanish.
- Suppose two of the three terms are constants (both exponents $0$), say $k_0 = m_0 = k_1 = m_1 = 0$ while $(k_2, m_2) \neq (0, 0)$. Evaluating at $s = 0$ (if $k_2 > 0$) or $s = 1$ (if $m_2 > 0$) forces $A + B = 0$, hence $C s^{k_2} (1 - s)^{m_2} = 0$, contradicting $C \neq 0$ (the coefficient of $s^{k_2}$ is $C \neq 0$). The other two constant-pair cases are identical.
- Therefore, the unique positive $k$-exponent and the unique positive $m$-exponent occur on two **distinct** terms, leaving $3 \times 2 = 6$ placements. In each of the 6 placements, rearranging puts the equation into the form $c_1 + c_2 s^d = c_3 (1 - s)^e$ with $(d, e) \neq (0, 0)$. By Lemma 3, $d = e = 1$, and comparing the coefficients of $1$ and $s$ gives the exact table above. $\square$

## 5. The Two Invariant-Preserving UFD Extensions

Throughout the induction, we maintain a countable UFD $R_n \supseteq \mathbb{Q}[p, q]$ satisfying the **Stage Invariant $\mathcal{I}(R_n)$**:
1. $p \notin U(R_n)$,
2. $1 + pq \notin U(R_n)$, and
3. for every $u \in U(R_n)$, $1 + p(q - u) \notin U(R_n)$.

**Base Case ($n = 0$).** Take $R_0 = \mathbb{Q}[p, q]$. Then $R_0$ is a countable UFD with $U(R_0) = \mathbb{Q}^\times$. Clearly $p \notin \mathbb{Q}^\times$, $1 + pq \notin \mathbb{Q}^\times$, and for every $u \in \mathbb{Q}^\times$, $1 + p(q - u) = (1 - pu) + p \cdot q$ has degree $1$ in $q$ (since $p \neq 0$), so $1 + p(q - u) \notin \mathbb{Q}^\times = U(R_0)$. Thus $\mathcal{I}(R_0)$ holds.

Recall a standard UFD fact: if $D$ is a UFD and $S \subset D \setminus \{0\}$ is the multiplicative subset generated by pairwise non-associated prime elements $\pi_1, \dots, \pi_\ell \in D$, then $S^{-1} D$ is a UFD whose unit group is precisely
$$U(S^{-1} D) = \left\{ u \prod_{i=1}^\ell \pi_i^{e_i} : u \in U(D),\; e_i \in \mathbb{Z} \right\}.$$

### Proposition A (2-Good Extension Step)

*Let $R_n$ be a countable UFD satisfying $\mathcal{I}(R_n)$, and let $x \in R_n \setminus \{0\}$. Let $t$ be an indeterminate over $R_n$, and define*
$$R_{n+1} := R_n[t, t^{-1}, (x - t)^{-1}].$$
*Then:*
1. *$R_{n+1}$ is a countable UFD containing $R_n$, with $x = t + (x - t) \in U(R_{n+1}) + U(R_{n+1})$.*
2. *$U(R_{n+1}) = \{ u t^k (x - t)^m : u \in U(R_n),\; k, m \in \mathbb{Z} \}$, and $U(R_{n+1}) \cap R_n = U(R_n)$.*
3. *$R_{n+1}$ satisfies $\mathcal{I}(R_{n+1})$.*

*Proof.* Since $R_n$ is a countable UFD, $R_n[t]$ is a countable UFD by Gauss's Lemma, with $U(R_n[t]) = U(R_n)$. Both $t$ and $x - t$ are degree-$1$ polynomials in $R_n[t]$ with unit leading coefficients ($\pm 1$), hence irreducible (and therefore prime) in $R_n[t]$. They are non-associated because $x - t = u t$ ($u \in U(R_n)$) gives $x = 0$ at $t = 0$, contradicting $x \neq 0$. Thus $R_{n+1}$ is a countable UFD with unit group $U(R_{n+1}) = \{ u t^k (x - t)^m : u \in U(R_n),\; k, m \in \mathbb{Z} \}$, and clearly $U(R_{n+1}) \cap R_n = U(R_n)$.

In particular, $p \notin U(R_{n+1})$ and $1 + pq \notin U(R_{n+1})$. Now let $w = u t^k (x - t)^m \in U(R_{n+1})$ and suppose for contradiction that $1 + p(q - w) \in U(R_{n+1})$, so
$$(1 + pq) - p u t^k (x - t)^m = v t^a (x - t)^b$$
for some $v \in U(R_n)$ and $a, b \in \mathbb{Z}$.
- If $(k, m) = (0, 0)$, then $1 + p(q - u) \in U(R_{n+1}) \cap R_n = U(R_n)$, contradicting $\mathcal{I}(R_n)$.
- If $(k, m) \neq (0, 0)$, pass to $K(s)$ where $K = \mathrm{Frac}(R_n)$ (which has characteristic $0$ since $R_n \supseteq \mathbb{Q}$) and substitute $t = xs$ (so $x - t = x(1 - s)$). Clearing denominators by $t^{-d_0}(x - t)^{-e_0} = x^{-d_0 - e_0} s^{-d_0} (1 - s)^{-e_0}$ (where $d_0 = \min(0, k, a)$ and $e_0 = \min(0, m, b)$) yields
$$A s^{k_0} (1 - s)^{m_0} + B s^{k_1} (1 - s)^{m_1} = C s^{k_2} (1 - s)^{m_2},$$
with $A = (1 + pq) x^{k_0 + m_0}$, $B = (-pu) x^{k_1 + m_1}$, and $C = v x^{k_2 + m_2}$. Note that $p \neq 0$ (since $p$ is an indeterminate in $R_0 \subseteq R_n$), $1 + pq \neq 0$ (same reason), $u, v, x \neq 0$, so $A, B, C \in K^\times$. Applying Lemma 4 yields six cases:
  - **Case 1** ($k_1 + m_1 = k_2 + m_2 = 1$, $B = -C$): $-pux = -vx \implies pu = v \implies p \in U(R_n)$.
  - **Case 2** ($k_1 + m_1 = k_2 + m_2 = 1$, $C = -B$): $vx = pux \implies pu = v \implies p \in U(R_n)$.
  - **Case 3** ($k_0 + m_0 = k_2 + m_2 = 1$, $A = -C$): $(1 + pq)x = -vx \implies 1 + pq = -v \in U(R_n)$.
  - **Case 4** ($k_0 + m_0 = k_2 + m_2 = 1$, $C = -A$): $vx = -(1 + pq)x \implies 1 + pq = -v \in U(R_n)$.
  - **Cases 5 & 6** ($k_0 + m_0 = k_1 + m_1 = 1$, $A = C = B$): $(1 + pq)x = -pux \implies 1 + pq = -pu \implies p(-q - u) = 1 \implies p \in U(R_n)$.

Every case contradicts $\mathcal{I}(R_n)$. Hence $\mathcal{I}(R_{n+1})$ holds. $\square$

### Proposition B (Stable-Range-One Extension Step)

*Let $R_n$ be a countable UFD satisfying $\mathcal{I}(R_n)$, and let $a, b \in R_n$ satisfy $R_n a + R_n b = R_n$ with $b \neq 0$. Let $z$ be an indeterminate over $R_n$, and define*
$$R_{n+1} := R_n[z, (a + bz)^{-1}].$$
*Then:*
1. *$R_{n+1}$ is a countable UFD containing $R_n$, with $a + bz \in U(R_{n+1})$.*
2. *$U(R_{n+1}) = \{ u (a + bz)^k : u \in U(R_n),\; k \in \mathbb{Z} \}$, and $U(R_{n+1}) \cap R_n = U(R_n)$.*
3. *$R_{n+1}$ satisfies $\mathcal{I}(R_{n+1})$.*

*Proof.* First, $a + bz$ is irreducible in the UFD $R_n[z]$: since $\deg_z(a + bz) = 1$ (as $b \neq 0$), any factorization $a + bz = f(z) g(z)$ has one constant factor $c \in R_n$ dividing both $a$ and $b$, say $a = c a'$ and $b = c b'$. Writing $r a + s b = 1$ ($r, s \in R_n$) gives $c(r a' + s b') = 1$, so $c \in U(R_n)$. Hence $a + bz$ is prime in $R_n[z]$, so $R_{n+1}$ is a countable UFD with unit group $U(R_{n+1}) = \{ u (a + bz)^k : u \in U(R_n),\; k \in \mathbb{Z} \}$ and $U(R_{n+1}) \cap R_n = U(R_n)$.

In particular, $p \notin U(R_{n+1})$ and $1 + pq \notin U(R_{n+1})$. Let $w = u (a + bz)^k \in U(R_{n+1})$ and suppose for contradiction that $(1 + pq) - p u (a + bz)^k = v (a + bz)^m$ for some $v \in U(R_n)$ and $m \in \mathbb{Z}$.
- If $k = 0$, then $1 + p(q - u) \in U(R_{n+1}) \cap R_n = U(R_n)$, contradicting $\mathcal{I}(R_n)$.
- If $k \neq 0$, set $T = a + bz \in K(z)$, where $K = \mathrm{Frac}(R_n)$. Since $b \neq 0$, $T$ is transcendental over $K$, so in $K[T, T^{-1}]$ we have
$$(1 + pq) T^0 + (-pu) T^k = v T^m.$$
Since $1 + pq \neq 0$, $-pu \neq 0$, and $k \neq 0$, the left-hand side has two distinct nonzero monomials ($T^0$ and $T^k$) whereas the right-hand side has only one ($T^m$), impossible. Thus $\mathcal{I}(R_{n+1})$ holds. $\square$

## 6. Proof of the Main Theorem (Direct Limit)

We construct an ascending chain of countable UFDs $R_0 \subset R_1 \subset R_2 \subset \cdots$ starting from $R_0 = \mathbb{Q}[p, q]$, maintaining $\mathcal{I}(R_n)$ at every stage, by dovetailing over all tasks:

- Since each $R_n$ is countable, we fix a bijection $\mathbb{N} \to R_n$ as each $R_n$ is constructed, together with a fixed schedule enumerating $\mathbb{N} \times \mathbb{N}$ (for Step A tasks: the $j$-th element of $R_i$) and $\mathbb{N} \times \mathbb{N} \times \mathbb{N}$ (for Step B tasks: the $(j, k)$-th pair in $R_i \times R_i$) so that every index tuple appears at some stage $n \ge i$.
- At even stage $n = 2m$, let $x \in R_n$ be the scheduled element. If $x = 0$, set $R_{n+1} = R_n$ (note $0 = 1 + (-1) \in U(R_0) + U(R_0)$). If $x \neq 0$, apply **Proposition A** to $x$ to form $R_{n+1} = R_n[t_n, t_n^{-1}, (x - t_n)^{-1}]$.
- At odd stage $n = 2m + 1$, let $(a, b) \in R_n \times R_n$ be the scheduled pair. If $R_n a + R_n b = R_n$ and $b \neq 0$, apply **Proposition B** to $(a, b)$ to form $R_{n+1} = R_n[z_n, (a + b z_n)^{-1}]$. Otherwise set $R_{n+1} = R_n$.

Set $R := \bigcup_{n=0}^{\infty} R_n$.

1. **Countable commutative integral domain ($\mathbb{Q}$-algebra):** As an ascending union of countable integral domains containing $\mathbb{Q}$, $R$ is a countable commutative integral domain (and $\mathbb{Q}$-algebra).
2. **$R$ is $2$-good (hence clear):** Take any $x \in R$. If $x = 0$, then $0 = 1 + (-1) \in U(R) + U(R)$. If $x \neq 0$, then $x \in R_i$ for some $i$, so $x$ is processed at some even stage $n \ge i$, giving $x = t_n + (x - t_n) \in U(R_{n+1}) + U(R_{n+1}) \subseteq U(R) + U(R)$. Since $U(R) \subseteq U_{\mathrm{reg}}(R)$, $R$ is clear.
3. **$\mathrm{sr}(R) = 1$:** Let $a, b \in R$ satisfy $Ra + Rb = R$, so $ra + sb = 1$ for some $r, s \in R$. Choose $i$ large enough that $a, b, r, s \in R_i$; then $R_i a + R_i b = R_i$. If $b = 0$, then $a \in U(R)$ and $z = 0$ works ($a + b \cdot 0 = a \in U(R)$). If $b \neq 0$, then $(a, b)$ is processed at some odd stage $n \ge i$ (where $R_n a + R_n b = R_n$ still holds), yielding $z_n \in R_{n+1} \subseteq R$ with $a + b z_n \in U(R_{n+1}) \subseteq U(R)$.
4. **$\mathrm{ursr}(R) \neq 1$:** Suppose $1 + pq \in U(R)$. Then $1 + pq$ and its inverse lie in some $R_N$, so $1 + pq \in U(R_N)$, contradicting $\mathcal{I}(R_N)$. Similarly, if $u \in U(R)$ satisfies $1 + p(q - u) \in U(R)$, then $u, u^{-1}, 1 + p(q - u)$, and $(1 + p(q - u))^{-1}$ all lie in $R_N$ for some sufficiently large $N$, so $u \in U(R_N)$ and $1 + p(q - u) \in U(R_N)$, contradicting $\mathcal{I}(R_N)$. By **Lemma 2**, $\mathrm{ursr}(R) \neq 1$. $\square$

## 7. Remarks

- **Remark 1 (Stronger properties of $R$).** The counterexample $R$ is not merely clear of stable range one: it is a countable $2$-good commutative integral domain containing $\mathbb{Q}$ (hence $2 \in U(R)$ and $R$ has no $\mathbb{F}_2$-quotient), and an ascending union of UFDs. Since $R$ is a domain with $\mathrm{ursr}(R) \neq 1$, it also fails unit $1$-stable range ($\mathrm{usr}(R) \neq 1$), separating the conjunction of $2$-goodness and $\mathrm{sr}(R) = 1$ from unit-regular (and unit) $1$-stable range even for commutative domains of characteristic $0$.
- **Remark 2 (Contrast with Romaniv's Theorem 2.2).** Romaniv proved that every commutative *semilocal* clear ring satisfies $\mathrm{ursr}(R) = 1$. Our counterexample $R$ necessarily has infinitely many maximal ideals (indeed, every irreducible polynomial in $R_n$ not inverted at any later stage survives as a non-unit, and in particular $(1 + pq)$ and $(1 + p(q - u))$ generate proper ideals for all $u \in U(R)$).
- **Remark 3 (Why characteristic $0$ simplifies the proof).** Over a field of prime characteristic $p$, the Frobenius identity $(1 - s)^p = 1 - s^p$ introduces additional two-term solutions to $c_1 + c_2 s^d = c_3 (1 - s)^e$ beyond $(d, e) = (1, 1)$. Starting from $R_0 = \mathbb{Q}[p, q]$ eliminates all Frobenius identities so that Lemma 3 reduces to a three-coefficient check at $s^0, s^1, s^2$.
