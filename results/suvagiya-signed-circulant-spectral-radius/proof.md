# Complete Refutation of Suvagiya's Conjecture on Signed Circulants $C_n(1, 2)$

**Author:** Rajath Gadagkar  
**Target:** Global minimum spectral radius conjecture of Vaibhav Suvagiya, *Signed circulants at the Ramanujan bound*, [arXiv:2607.18334v1](https://arxiv.org/abs/2607.18334) (July 19, 2026).

## 1. The Conjecture

Let $C_n(1, 2)$ be the 4-regular circulant graph on $\mathbb{Z}/n\mathbb{Z}$ with step-1 edges $\{i, i+1\}$ and step-2 edges $\{i, i+2\}$. For any edge signing $\sigma : E(C_n(1, 2)) \to \{+1, -1\}$, let $A_\sigma$ be its signed adjacency matrix and $\rho(A_\sigma) = \max\{\lvert \lambda \rvert : \lambda \in \operatorname{spec}(A_\sigma)\}$ its spectral radius.

For even $n \ge 10$, Suvagiya showed that the $\mathbb{F}_2$ system requiring every quadrilateral $Q_i = (i, i+1, i+3, i+2)$ to be unbalanced ($\sigma(Q_i) = -1$) has exactly four switching classes, and that the two twisted classes achieve spectral radius

$$
\rho_-(n) = 2\sqrt{\cos^2(\pi/n) + \cos^2(2\pi/n)} < 2\sqrt{2}.
$$

After verifying by exhaustive enumeration for $n \in \{8, 10, 12, 14, 16, 18\}$ that $\rho_-(n)$ is the global minimum over all $2^{n+1}$ switching classes, Suvagiya conjectured that $\rho(A_\sigma) \ge \rho_-(n)$ for every signing $\sigma$ of $C_n(1, 2)$ and every even $n$.

## 2. The Period-8 Counterexample Family

For every integer $m \ge 1$ and $n = 8m$, define the period-8 signing $\sigma_{8m}^*$ of $C_{8m}(1, 2)$ by:
- $\sigma_{8m}^*(\{i, i+1\}) = +1$ for all $i \in \mathbb{Z}/8m\mathbb{Z}$,
- $\sigma_{8m}^*(\{i, i+2\}) = s_{i \bmod 8}$, where

$$
(s_0, s_1, s_2, s_3, s_4, s_5, s_6, s_7) = (+1, +1, -1, +1, -1, -1, +1, -1).
$$

Note the anti-periodicity $s_{i+4} = -s_i$.

### Quadrilateral Fluxes and 4th Moment

The flux of each quadrilateral $Q_i = (i, i+1, i+3, i+2)$ is $\sigma_{8m}^*(Q_i) = s_{i \bmod 8} s_{(i+1) \bmod 8}$, which takes the periodic sequence

$$
(+1, -1, -1, -1, +1, -1, -1, -1).
$$

Thus exactly $2$ out of every $8$ quadrilaterals ($Q_{4k}$) are balanced ($+1$) and $6$ out of $8$ are unbalanced ($-1$). Every vertex lies in $28$ tree-like closed 4-walks and four quadrilaterals (two directed 4-walks each), so the 4th moment per vertex is

$$
\frac{1}{8m} \operatorname{tr}\bigl(A_{\sigma_{8m}^*}^4\bigr) = 28 + \frac{8}{8}(2 - 6) = 24 > 20,
$$

strictly larger than the minimum 4th moment $20$ achieved by quadrilateral-unbalanced signings.

## 3. Exact Bloch Spectrum

Because $\sigma_{8m}^*$ is invariant under translation by $8$, discrete Fourier transformation across the $m$ blocks of length $8$ unitarily block-diagonalizes $A_{\sigma_{8m}^*}$ into $m$ Hermitian $8 \times 8$ Bloch matrices $H(\theta_k)$ at $\theta_k = \frac{2\pi k}{m}$ ($k = 0, \dots, m-1$):

$$
H(\theta) = H_0 + e^{i\theta} H_1 + e^{-i\theta} H_1^T,
$$

where $H_0$ encodes edges within a block of $8$ vertices and $H_1$ encodes edges crossing from block $b$ to block $b+1$ (namely $(7, 0)$ with weight $+1$, $(6, 0)$ with weight $s_6 = +1$, and $(7, 1)$ with weight $s_7 = -1$).

**Theorem 1 (Exact Characteristic Polynomial).** *For every $z \in \mathbb{C}^\times$ with $c = \frac{1}{2}(z + z^{-1})$,*

$$
\det(\lambda I_8 - H(z)) = P(\lambda^2, c) := y^4 - 16 y^3 + (80 - 4c) y^2 + (32c - 128) y + (38 - 26c + 4c^2)
$$

*where $y = \lambda^2$.*

In particular, at $c = 1$ ($\theta = 0$),

$$
P(y, 1) = y^4 - 16y^3 + 76y^2 - 96y + 16 = (y^2 - 8y + 6)^2 - 20 = \bigl(y^2 - 8y + 6 - 2\sqrt{5}\bigr)\bigl(y^2 - 8y + 6 + 2\sqrt{5}\bigr),
$$

whose largest root is

$$
y_{\max}(1) = 4 + \sqrt{10 + 2\sqrt{5}} \approx 7.8042260652, \qquad \rho_* = \sqrt{y_{\max}(1)} \approx 2.7936044933.
$$

For every $y \ge y_{\max}(1)$ and $c \in [-1, 1]$,

$$
\frac{\partial P}{\partial c}(y, c) = -4(y - 4)^2 + 38 + 8c \le -4(10 + 2\sqrt{5}) + 46 = 6 - 8\sqrt{5} < 0,
$$

so $P(y, c) \ge P(y, 1) \ge 0$ (strictly $> 0$ for $y > y_{\max}(1)$). Because all eigenvalues of $H(\theta)$ are real, $\rho(H(\theta)) \le \rho_*$ for every $\theta \in [0, 2\pi)$, with equality at $\theta = 0$. Therefore, for every $m \ge 1$,

$$
\rho\bigl(A_{\sigma_{8m}^*}\bigr) = \sqrt{4 + \sqrt{10 + 2\sqrt{5}}} \approx 2.7936044933.
$$

## 4. Exact Integer Fejér–Riesz + Gershgorin Certificate

To obtain a completely elementary, real-analysis-free proof suitable for pure Lean 4 core formalization, observe that $H_1^2 = 0$, so $H(z)^2 = S_0 + z S_1 + z^{-1} S_1^T$ has degree only $1$ in $z, z^{-1}$. For $\alpha = \frac{7809}{1000} = 7.809$ and denominator $D = 3000$, let $U_0, U_1 \in \mathbb{Z}^{8 \times 8}$ be the exact integer matrices listed in `SignedCirculantCounterexample.lean` and `verify.py`.

For any $m \ge 1$ and any $8m$-periodic vector $x : \mathbb{Z}/8m\mathbb{Z} \to \mathbb{R}$, decomposing $x$ into blocks $X_b \in \mathbb{R}^8$ ($b = 0, \dots, m-1$) gives the exact algebraic identity

$$
D^2 \bigl(7809 \lVert x \rVert^2 - 1000 \lVert A_{\sigma_{8m}^{\ast}} x \rVert^2\bigr) = 1000 \sum_{b=0}^{m-1} \lVert U_1 X_b + U_0 X_{b+1} \rVert_2^2 + \sum_{b=0}^{m-1} \Bigl(X_b^T E_0 X_b + 2 X_b^T E_1 X_{b+1}\Bigr),
$$

where $E_0, E_1 \in \mathbb{Z}^{8 \times 8}$ are the exact integer residual matrices. Direct integer arithmetic verifies that $E_0 = E_0^T$ and every row $i \in \{0, \dots, 7\}$ satisfies the strict Gershgorin diagonal-dominance condition

$$
E_{0, i, i} - \sum_{j \ne i} \lvert E_{0, i, j} \rvert - \sum_{j=0}^{7} \bigl(\lvert E_{1, i, j} \rvert + \lvert E_{1, j, i} \rvert\bigr) \ge 1{,}508{,}000 > 0.
$$

Applying $2 c a b \ge -\lvert c \rvert(a^2 + b^2)$ to every off-diagonal term and re-indexing $\sum_b X_{b+1, j}^2 = \sum_b X_{b, j}^2$ by periodicity yields $\sum_b (X_b^T E_0 X_b + 2 X_b^T E_1 X_{b+1}) \ge 0$, whence

$$
1000 \lVert A_{\sigma_{8m}^{\ast}} x \rVert^2 \le 7809 \lVert x \rVert^2 \qquad \forall x \in \mathbb{R}^{8m},
$$

and therefore $\rho(A_{\sigma_{8m}^*})^2 \le 7.809$.

## 5. Refutation for All $n = 8m \ge 32$

Since $\cos(\pi/n)$ and $\cos(2\pi/n)$ are strictly increasing for $n \ge 4$, $\rho_-(n)^2 = 4\cos^2(\pi/n) + 4\cos^2(2\pi/n)$ is strictly increasing in $n$. At $n = 32$, half-angle identities give

$$
\rho_-(32)^2 = 4 + 2\cos(\pi/16) + 2\cos(\pi/8) = 4 + \sqrt{2 + \sqrt{2 + \sqrt{2}}} + \sqrt{2 + \sqrt{2}}.
$$

Three exact integer inequalities certify $\rho_-(32)^2 > 7.8092$:
- $14142^2 = 199{,}996{,}164 < 200{,}000{,}000 \implies \sqrt{2} > 1.4142$,
- $18477^2 = 341{,}399{,}529 < 341{,}420{,}000 \implies \sqrt{2 + \sqrt{2}} > 1.8477$,
- $19615^2 = 384{,}748{,}225 < 384{,}770{,}000 \implies \sqrt{2 + \sqrt{2 + \sqrt{2}}} > 1.9615$,

whence $\rho_-(32)^2 > 4 + 1.8477 + 1.9615 = 7.8092 > 7.809 \ge \rho(A_{\sigma_{8m}^*})^2$. Consequently, for every $m \ge 4$ ($n = 8m \ge 32$),

$$
\rho\bigl(A_{\sigma_{8m}^*}\bigr) \le \sqrt{7.809} < \sqrt{7.8092} < \rho_-(32) \le \rho_-(8m),
$$

disproving Suvagiya's conjecture for all $n = 8m \ge 32$, with exact asymptotic gap

$$
\lim_{m \to \infty} \bigl(\rho_-(8m) - \rho(A_{\sigma_{8m}^*})\bigr) = 2\sqrt{2} - \sqrt{4 + \sqrt{10 + 2\sqrt{5}}} \approx 0.03482263 > 0. \qquad \square
$$
