# Refutation of Suvagiya's Conjecture on Minimum Spectral Radius of Signed Circulants $C_n(1, 2)$

**Author:** Rajath Gadagkar  
**Target paper:** Vaibhav Suvagiya, *Signed circulants at the Ramanujan bound*, [arXiv:2607.18334v1](https://arxiv.org/abs/2607.18334) (July 19, 2026)  
**Target statement:** Global minimum spectral radius conjecture for signed $C_n(1, 2)$ (even $n$)  
**Verdict:** **DISPROVED** (for all $n = 8m \ge 32$, with constant asymptotic gap $2\sqrt{2} - \sqrt{4 + \sqrt{10 + 2\sqrt{5}}} \approx 0.03482$)

![Period-8 counterexample refuting Suvagiya's signed circulant spectral radius conjecture](../../assets/signed_circulant_counterexample.svg)

## Summary

In [arXiv:2607.18334v1](https://arxiv.org/abs/2607.18334), Vaibhav Suvagiya classified the four switching classes of signed circulant graphs $C_n(1, 2)$ (even $n \ge 10$) in which every quadrilateral $Q_i = (i, i+1, i+3, i+2)$ is unbalanced (flux $-1$). The two twisted classes attain spectral radius

$$
\rho_-(n) = 2\sqrt{\cos^2(\pi/n) + \cos^2(2\pi/n)} \;\longrightarrow\; 2\sqrt{2} \approx 2.82842712.
$$

Exhaustive enumeration of all $2^{n+1}$ switching classes for $n \in \{8, 10, 12, 14, 16, 18\}$ showed that $\rho_-(n)$ is the global minimum in each case, leading Suvagiya to conjecture that $\rho_-(n)$ is the global minimum spectral radius over all signings of $C_n(1, 2)$ for all even $n$ (analogous to Lieb's flux-phase theorem).

We **disprove this conjecture for infinitely many even $n$** — specifically for **every** $n = 8m \ge 32$ ($m \ge 4$) — via an explicit anti-periodic period-8 signing $\sigma^*$:

- Step-1 edges $(i, i+1)$ all carry sign $+1$;
- Step-2 edges $(i, i+2)$ repeat the period-8 pattern $(+1, +1, -1, +1, -1, -1, +1, -1)$ (satisfying $s_{i+4} = -s_i$).

We establish three results:

1. **Exact Bloch Spectrum & Closed-Form Spectral Radius:** The $8 \times 8$ Bloch matrix $H(\theta)$ of $\sigma^*$ has exact characteristic polynomial

$$
\det(\lambda I - H(\theta)) = y^4 - 16y^3 + (80 - 4c)y^2 + (32c - 128)y + (38 - 26c + 4c^2)
$$

where $y = \lambda^2$ and $c = \cos\theta$. Its supremum over $\theta \in [0, 2\pi)$ is attained at $\theta = 0$ with exact closed form

$$
\rho(A_{\sigma_{8m}^*}) = \sqrt{4 + \sqrt{10 + 2\sqrt{5}}} \approx 2.7936044933 < 2.79451778 \approx \rho_-(32) \le \rho_-(8m)
$$

for every $m \ge 4$, yielding a constant asymptotic gap $2\sqrt{2} - \sqrt{4 + \sqrt{10 + 2\sqrt{5}}} \approx 0.03482263 > 0$. (The twisted period-8 variant attains an even smaller radius $\approx 2.78427$ at $n = 32$.)

2. **Exact Integer Fejér–Riesz + Gershgorin Sum-of-Squares Proof (Lean 4):** Without using any real analysis, eigenvalues, or Mathlib, we construct two explicit $8 \times 8$ integer matrices $U_0, U_1$ ($D = 3000$) whose periodic Fejér–Riesz residual is strictly diagonally dominant over $\mathbb{Z}$ (minimum integer Gershgorin margin $1{,}508{,}000 > 0$), proving unconditionally for every $m \ge 1$ and every $8m$-periodic vector $x$ that

$$
1000 \|A_{\sigma^*} x\|^2 \le 7809 \|x\|^2 \quad \bigl(\rho^2 \le 7.809 < 7.8092 < \rho_-(32)^2 \le \rho_-(8m)^2\bigr).
$$

3. **Failure of 4-Cycle Frustration Minimality:** In $\sigma^*$, exactly $25\%$ of the quadrilaterals ($Q_{4k}$) are balanced ($+1$), raising the 4th moment per vertex $\operatorname{tr}(A_\sigma^4)/n$ from $20$ to $24$ while strictly lowering the spectral radius.

## Files

| File | Description |
| --- | --- |
| [`proof.md`](proof.md) | Complete mathematical refutation (Bloch spectrum + Fejér–Riesz SOS certificate) |
| [`SignedCirculantCounterexample.lean`](SignedCirculantCounterexample.lean) | Pure Lean 4 core formalization (zero Mathlib, zero `sorry`, standard axioms only) |
| [`verify.py`](verify.py) | Standalone Python 3.9+ exact verification script |
| [`audit.md`](audit.md) | Independent verification and axiom audit |
| [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf) | Publication-ready LaTeX manuscript and compiled PDF |

## Quick Verification

```bash
python3 verify.py
lean SignedCirculantCounterexample.lean
```
