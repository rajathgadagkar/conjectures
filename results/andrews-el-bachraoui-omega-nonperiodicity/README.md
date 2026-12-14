# Nonperiodicity of Ramanujan's Mock Theta Function $q\omega(q)$ Modulo Every $m \ge 2$

**Source Conjecture:** George E. Andrews and Mohamed El Bachraoui, *Periodicity of two-color partitions and their limits*, `arXiv:2612.08279v1` (`[math.NT]`, December 4, 2026), Section 6, **Conjecture 1**:
> *"For every odd prime $p$, the coefficients of $q\omega(q)$ are not eventually periodic modulo $p$."*

**Resolution:** **Proved unconditionally for every integer $m \ge 2$** (settling Conjecture 1 for every odd prime $p$ and recovering Section 5, Corollary 3 for $p = 2$ in a single elementary framework).

## Proof Overview

1. **Watson's identity & divisor-sum bijection (Lemma 1):** Writing $(q^2;q^2)_\infty q\omega(q) = \sum_{M \ge 1} c(M)q^M$, every summand $M = 3n^2+3n+1+k(2n+1)$ satisfies $4M - 1 = (2n+1)(3(2n+1)+4k)$, establishing an exact bijection with divisors $d \mid (4M-1)$ satisfying $3d^2 \le 4M-1$:
   $$c(M) = \sum_{\substack{d \mid (4M-1) \\ 3d^2 < 4M-1}} 2\chi_{-4}(d) + \sum_{\substack{d \mid (4M-1) \\ 3d^2 = 4M-1}} \chi_{-4}(d).$$
2. **Exact cancellation at pentagonal-gap midpoints (Lemma 2):** At $M_k = 3k^2+3k+1$ with $N = 2k+1$ and $3 \nmid N$, we have $4M_k - 1 = 3N^2$. Every divisor pair $(u, 3u)$ with $u \mid N^2$ and $3u < N$ cancels via $\chi_{-4}(3u) = -\chi_{-4}(u)$, leaving
   $$c(M_k) = \chi_{-4}(N) + 2\sum_{\substack{u \mid N^2 \\ N/3 < u < N}} \chi_{-4}(u).$$
3. **Telescoping periodicity modulo $p$ (Lemma 3):** If $q\omega(q)$ is eventually periodic modulo $p$ with period $T$ and preperiod $N_0$, then $(1-q^T)q\omega(q) \equiv P(q) \pmod p$ with $\deg P \le D := N_0 + T - 1$. Multiplying by Euler's pentagonal series $(q^2;q^2)_\infty = \sum_{j \in \mathbb{Z}} (-1)^j q^{j(3j-1)}$ and telescoping along the progression $M_k \bmod T$, the midpoint $M_k$ lies at exact distance $2k+1$ from both flanking pentagonal exponents $e(-k)$ and $e(k+1)$, forcing all boundary terms to vanish for $2k+1 > D$. Hence $c(M_{k_1}) \equiv c(M_{k_2}) \pmod p$ whenever $2k_1 + 1 > D$, $2k_2 + 1 > D$, and $k_1 \equiv k_2 \pmod{2pT}$, and $c(M_k + T) \equiv c(M_k) \pmod p$ for $2k+1 > D + T$.
4. **Minimal-pair contradiction (Lemma 4 & Theorem 1):** Pick two distinct primes $q_1, q_2 > \max(3, D)$ with $q_1 \equiv q_2 \equiv 1 \pmod{4pT}$ (by elementary cyclotomic-polynomial divisors of $\Phi_{4pT}$). By pigeonhole on $\frac{\log q_1}{\log q_2} \notin \mathbb{Q}$, the set $\mathcal{S} = \{(x,y) \in \mathbb{Z}^2 : 1/3 < q_1^x q_2^y < 1\}$ is nonempty; choosing $(x_0, y_0) \in \mathcal{S}$ minimizing $|x| + |y|$ yields $a = |x_0| \ge 1, b = |y_0| \ge 1$ such that $(x_0, y_0)$ is the unique element of $\mathcal{S} \cap ([-a,a]\times[-b,b])$. Then $N_1 = q_1$ and $N_2 = q_1^a q_2^b$ satisfy $k_1 \equiv k_2 \equiv 0 \pmod{2pT}$ while $c(M_{k_1}) = 1$ and $c(M_{k_2}) = 3$, forcing $1 \equiv 3 \pmod p$, contradicting odd $p \ge 3$. For $p = 2$, $M_k < M_k + T < M_{k+1}$ gives $1 \equiv c(M_k) \equiv c(M_k + T) \equiv 0 \pmod 2$.

## Files

| File | Description |
| :--- | :--- |
| `paper.tex` / `paper.pdf` | Publication-ready LaTeX manuscript and compiled PDF |
| `proof.md` | Complete standalone mathematical proof |
| `MockThetaOmegaNonperiodicity.lean` | Pure Lean 4 formalization (`v4.36.0`, zero Mathlib, zero `sorry`, standard axioms only) |
| `verify.py` | Independent Python 3 computational verifier (stdlib only) |
| `audit.md` | Verification scope, Lean 4 axiom check, and manuscript fidelity audit |

## Reproduction

```bash
lean MockThetaOmegaNonperiodicity.lean
python3 verify.py
```
