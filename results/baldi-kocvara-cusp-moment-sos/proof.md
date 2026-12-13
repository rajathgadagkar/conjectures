# Exact Moment-SOS Relaxation Value for the Cuspidal Disk Problem

**Target conjecture.** Lorenzo Baldi and Michal Kočvara, *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*, `arXiv:2612.07255v1` (`[math.OC]`, December 4, 2026), Section 3.1, Problem 1.

Consider the polynomial optimization problem on the cuspidal disk $K \subset \mathbb{R}^2$:
$$f^* = \min_{x, y \in \mathbb{R}} \; x \qquad \text{subject to} \qquad g_1(x,y) := x^3 - y^2 \ge 0, \qquad g_2(x,y) := 1 - x^2 - y^2 \ge 0.$$
Since $x^3 \ge y^2 \ge 0$ on $K$, the true global minimum is $f^* = 0$ attained uniquely at the cusp $(0, 0)$. For every relaxation order $\omega \ge 2$, let $f_\omega$ denote the optimal value of the order-$\omega$ Putinar SOS (equivalently, Lasserre moment) relaxation:
$$f_\omega^{\mathrm{sos}} = \sup \left\{ \gamma \in \mathbb{R} : x - \gamma = \sigma_0 + \sigma_1 (x^3 - y^2) + \sigma_2 (1 - x^2 - y^2),\; \sigma_i \in \Sigma[x,y],\; \deg \sigma_0 \le 2\omega,\; \deg \sigma_1 \le 2\omega - 4,\; \deg \sigma_2 \le 2\omega - 2 \right\},$$
$$f_\omega^{\mathrm{mom}} = \inf \left\{ L(x) : L \in \mathbb{R}[x,y]_{2\omega}^*,\; L(1) = 1,\; M_\omega(L) \succeq 0,\; M_{\omega-2}(g_1 L) \succeq 0,\; M_{\omega-1}(g_2 L) \succeq 0 \right\}.$$

---

## Main Theorem

**Theorem.** *For every integer $\omega \ge 2$, the order-$\omega$ Putinar SOS and Lasserre moment relaxations satisfy strong duality with exact optimal value*
$$f_\omega^{\mathrm{sos}} = f_\omega^{\mathrm{mom}} = -\frac{1}{(2\omega - 3)(2\omega - 1)}.$$

In particular, $f_2 = -\frac{1}{3}$, $f_3 = -\frac{1}{15}$, $f_4 = -\frac{1}{35}$, $f_5 = -\frac{1}{63}$, and the convergence rate to $f^* = 0$ is exact $\Theta(\omega^{-2})$.

---

## Proof

Write $m := \omega - 1 \ge 1$, so that $(2\omega - 3)(2\omega - 1) = (2m - 1)(2m + 1) = 4m^2 - 1$.

### 1. Chebyshev-Type Integer Polynomials

Define two sequences of integer polynomials $C_k, S_k \in \mathbb{Z}[x]$ ($k \ge 0$) by
$$C_0(x) = 1, \qquad C_1(x) = 1 - 4x, \qquad C_{k+2}(x) = 2(1 - 2x)\,C_{k+1}(x) - C_k(x),$$
$$S_0(x) = 1, \qquad S_1(x) = 3 - 4x, \qquad S_{k+2}(x) = 2(1 - 2x)\,S_{k+1}(x) - S_k(x).$$
On $x = \sin^2\theta$ ($\theta \in [0, \pi/2]$), standard trigonometric addition formulas give $C_k(\sin^2\theta) = \frac{\cos((2k+1)\theta)}{\cos\theta}$ and $S_k(\sin^2\theta) = \frac{\sin((2k+1)\theta)}{\sin\theta}$.

**Lemma 1 (Pell and cross identities).** *For every $k \ge 0$, in $\mathbb{Z}[x]$:*
1. $\deg C_k = \deg S_k = k$, with odd constant terms and all higher coefficients even.
2. $(1 - x) C_k(x)^2 + x S_k(x)^2 = 1$.
3. $(1 - x) C_k(x) C_{k+1}(x) + x S_k(x) S_{k+1}(x) = 1 - 2x$.
4. $C_k(0) = 1$ and $S_k(0) = 2k + 1$.

*Proof.* Immediate by induction on $k$ using the shared recurrence $U_{k+2} = 2(1 - 2x)U_{k+1} - U_k$. Formally verified in `CuspMomentSOS.lean` (`pell_identity`, `cross_identity`, `C_poly_parity`, `S_poly_parity`, `C_eval_zero`, `S_eval_zero`). $\square$

For each $m \ge 1$, define
$$R_m(x) := \frac{(2m + 1) C_{m-1}(x) - (2m - 1) C_m(x)}{2}, \qquad Q_m(x) := \frac{(2m + 1) S_{m-1}(x) - (2m - 1) S_m(x)}{2}.$$
By Lemma 1(1), both numerators have all even coefficients, so $R_m, Q_m \in \mathbb{Z}[x]$ with $\deg R_m \le m$ and $\deg Q_m \le m$. By Lemma 1(4),
$$2 Q_m(0) = (2m + 1)(2m - 1) - (2m - 1)(2m + 1) = 0,$$
so $Q_m(x) = x P_m(x)$ for a unique integer polynomial $P_m \in \mathbb{Z}[x]$ with $\deg P_m \le m - 1$.

### 2. Primal Lower Bound: Exact Putinar SOS Certificate

**Proposition 2 (Univariate SOS identity).** *For every $m \ge 1$,*
$$(4m^2 - 1) x + 1 = x^3 P_m(x)^2 + (1 - x) R_m(x)^2.$$

*Proof.* Expanding $4\bigl((1 - x) R_m(x)^2 + x Q_m(x)^2\bigr)$ via the definitions of $R_m$ and $Q_m$ yields
$$\begin{aligned}
4\bigl((1 - x) R_m^2 + x Q_m^2\bigr)
&= (2m + 1)^2 \bigl((1 - x) C_{m-1}^2 + x S_{m-1}^2\bigr)
 + (2m - 1)^2 \bigl((1 - x) C_m^2 + x S_m^2\bigr) \\
&\quad - 2(4m^2 - 1)\bigl((1 - x) C_{m-1} C_m + x S_{m-1} S_m\bigr) \\
&= (2m + 1)^2 + (2m - 1)^2 - 2(4m^2 - 1)(1 - 2x)
 = 4\bigl((4m^2 - 1) x + 1\bigr),
\end{aligned}$$
where we substituted Lemma 1(2)–(3). Dividing by $4$ and substituting $Q_m(x) = x P_m(x)$ gives the identity. Formally verified in `CuspMomentSOS.lean` (`univariate_sos_identity`). $\square$

**Corollary 3 (Order-$\omega$ Putinar certificate).** *For every $\omega = m + 1 \ge 2$,*
$$2(4m^2 - 1) x + 2 = \underbrace{((1 - x) R_m(x))^2 + 2(y P_m(x))^2 + (y R_m(x))^2}_{\text{deg} \le 2\omega} + \underbrace{2 P_m(x)^2}_{\text{deg} \le 2\omega - 4} (x^3 - y^2) + \underbrace{R_m(x)^2}_{\text{deg} \le 2\omega - 2} (1 - x^2 - y^2).$$
*Hence $f_\omega^{\mathrm{sos}} \ge -\frac{1}{4m^2 - 1} = -\frac{1}{(2\omega - 3)(2\omega - 1)}$.*

*Proof.* Multiply Proposition 2 by $2$, rewrite $2(1 - x) = (1 - x)^2 + (1 - x^2)$, and add and subtract $(2 P_m(x)^2 + R_m(x)^2) y^2$. Formally verified in `CuspMomentSOS.lean` (`putinar_sos_certificate`, `R_poly_length`, `P_poly_length`). $\square$

### 3. Dual Upper Bound: Exact Discrete Moment Measure

We construct an explicit finitely atomic probability measure $\mu_m$ supported on $[-1, 1] \times \{0\}$ whose truncated moment functional $L(f) = \int f\,d\mu_m$ is feasible for the order-$\omega$ Lasserre moment relaxation and achieves $L(x) = -\frac{1}{4m^2 - 1}$.

#### Step 3.1: Root structure and alternating signs

Consider the complex trigonometric polynomial on $\theta \in [0, \pi/2]$:
$$\Phi_m(\theta) := \frac{(2m + 1) e^{i(2m - 1)\theta} - (2m - 1) e^{i(2m + 1)\theta}}{2} = \cos\theta\, R_m(\sin^2\theta) + i\sin^3\theta\, P_m(\sin^2\theta).$$
Its derivative is $\Phi_m'(\theta) = i\frac{4m^2 - 1}{2}\bigl(e^{i(2m-1)\theta} - e^{i(2m+1)\theta}\bigr) = (4m^2 - 1)\sin\theta\, e^{i 2m\theta}$. A direct calculation gives
$$\operatorname{Im}\!\bigl(\Phi_m'(\theta)\overline{\Phi_m(\theta)}\bigr) = 2m(4m^2 - 1)\sin^2\theta > 0 \qquad \text{for all } \theta \in (0, \pi/2],$$
and $|\Phi_m(\theta)|^2 = (4m^2 - 1)\sin^2\theta + 1 \ge 1 > 0$ on $[0, \pi/2]$. Therefore $\Phi_m(\theta)$ never vanishes on $[0, \pi/2]$ and its continuous argument $\arg \Phi_m(\theta)$ increases strictly from $\arg \Phi_m(0) = 0$ to
$$\Phi_m(\pi/2) = \frac{1}{2}\bigl((2m + 1) i^{2m - 1} - (2m - 1) i^{2m + 1}\bigr) = (-1)^{m-1} 2m\, i, \qquad \arg \Phi_m(\pi/2) = (2m - 1)\frac{\pi}{2}.$$
Hence $\arg \Phi_m(\theta)$ crosses the odd multiples $(2j - 1)\frac{\pi}{2}$ ($j = 1, \dots, m$) at unique angles
$$0 < \psi_1 < \psi_2 < \dots < \psi_{m-1} < \psi_m = \frac{\pi}{2}.$$
Setting $r_j := \sin^2\psi_j$ ($j = 1, \dots, m$), we obtain $0 < r_1 < r_2 < \dots < r_{m-1} < r_m = 1$ such that:
- $R_m(r_j) = 0$ for $j = 1, \dots, m - 1$ (since $\operatorname{Re}\Phi_m(\psi_j) = \cos\psi_j\, R_m(r_j) = 0$ and $\cos\psi_j > 0$), and $1 - r_m = 0$;
- $\operatorname{Im}\Phi_m(\psi_j) = \sin^3\psi_j\, P_m(r_j)$ has sign $(-1)^{j-1}$, so
  $$\operatorname{sgn}\bigl(P_m(r_j)\bigr) = (-1)^{j-1} \qquad (j = 1, \dots, m).$$

Since $\deg P_m \le m - 1$ and $P_m$ alternates sign at the $m$ points $r_1 < \dots < r_m$, all $m - 1$ roots of $P_m$ lie strictly inside $(r_1, r_m)$, so $P_m$ has exact degree $m - 1$ and satisfies
$$P_m(x) > 0 \qquad \text{for all } x \le r_1.$$

Next, we locate the remaining root of $R_m$. By Lemma 1(4), $R_m(0) = 1 > 0$. At $x = -1$, $C_0(-1) = 1$, $C_1(-1) = 5$, and $C_{k+2}(-1) = 6 C_{k+1}(-1) - C_k(-1)$, so by induction $C_k(-1) \ge 1$ and $C_{k+1}(-1) \ge 5 C_k(-1)$ for all $k \ge 0$. Consequently, for every $m \ge 1$,
$$2 R_m(-1) = (2m + 1) C_{m-1}(-1) - (2m - 1) C_m(-1) \le (6 - 8m) C_{m-1}(-1) < 0$$
(formally verified in `CuspMomentSOS.lean` as `R_eval_zero` and `R_eval_neg_one_neg`). By the intermediate value theorem, $R_m$ has a root $r_0 \in (-1, 0)$. Together with $r_1, \dots, r_{m-1} \in (0, 1)$, this accounts for all $m$ roots of $R_m$ (so $\deg R_m = m$ and all $m + 1$ roots of $(1 - x) R_m(x)$ are simple and lie in $(-1, 1]$).

#### Step 3.2: Construction of positive weights and PSD verification

Let $\phi_1, \dots, \phi_m \in \mathbb{R}[x]$ be the Lagrange interpolation basis on the $m$ positive nodes $r_1 < \dots < r_m$:
$$\phi_j(x) = \prod_{\substack{1 \le k \le m \\ k \ne j}} \frac{x - r_k}{r_j - r_k}.$$
At $x = r_0 < r_1 < \dots < r_m$, every numerator factor $r_0 - r_k$ is negative ($m - 1$ factors), while the denominator has $j - 1$ positive factors ($k < j$) and $m - j$ negative factors ($k > j$). Thus
$$\operatorname{sgn}\bigl(\phi_j(r_0)\bigr) = (-1)^{(m - 1) - (m - j)} = (-1)^{j - 1} = \operatorname{sgn}\bigl(P_m(r_j)\bigr) \qquad (j = 1, \dots, m).$$
Therefore the quantities
$$c_0 := \frac{1}{P_m(r_0)} > 0, \qquad c_j := \frac{\phi_j(r_0)}{P_m(r_j)} > 0 \quad (j = 1, \dots, m)$$
are all strictly positive! Define positive weights
$$w_0 := \frac{c_0}{-r_0^3} > 0, \qquad w_j := \frac{c_j}{r_j^3} > 0 \quad (j = 1, \dots, m), \qquad \tilde{w}_j := \frac{w_j}{\sum_{k=0}^m w_k} > 0,$$
and let $L$ be the linear functional of the discrete probability measure $\mu_m = \sum_{j=0}^m \tilde{w}_j \delta_{(r_j, 0)}$:
$$L(x^a y^b) = \delta_{b, 0} \sum_{j=0}^m \tilde{w}_j r_j^a.$$

We verify all three moment/localizing PSD conditions for order $\omega = m + 1$:
1. **$M_\omega(L) \succeq 0$:** Immediate because $\mu_m$ is a positive measure ($\tilde{w}_j > 0$ for all $j = 0, \dots, m$).
2. **$M_{\omega-1}((1 - x^2 - y^2) L) \succeq 0$:** Immediate because every support point $(r_j, 0)$ lies in $(-1, 1] \times \{0\}$, where $1 - r_j^2 - 0^2 \ge 0$.
3. **$M_{\omega-2}((x^3 - y^2) L) \succeq 0$:** For any bivariate polynomial $q(x, y)$ of degree $\le \omega - 2 = m - 1$, write $p(x) := q(x, 0)$ (so $\deg p \le m - 1$). Since $\mu_m$ is supported on $y = 0$,
   $$L\bigl((x^3 - y^2)\, q(x,y)^2\bigr) = \frac{1}{\sum_{k=0}^m w_k}\left(\sum_{j=1}^m c_j\, p(r_j)^2 - c_0\, p(r_0)^2\right).$$
   Because $\deg p \le m - 1$ and $\deg P_m = m - 1$, Lagrange interpolation on $r_1, \dots, r_m$ gives both
   $$p(r_0) = \sum_{j=1}^m \phi_j(r_0)\, p(r_j) \qquad \text{and} \qquad P_m(r_0) = \sum_{j=1}^m \phi_j(r_0)\, P_m(r_j) = \sum_{j=1}^m \frac{\phi_j(r_0)^2}{c_j}.$$
   Applying the weighted Cauchy–Schwarz inequality (formally verified over $\mathbb{Z}$ in `CuspMomentSOS.lean` as `weighted_cauchy_schwarz`) yields
   $$p(r_0)^2 = \left(\sum_{j=1}^m \phi_j(r_0)\, p(r_j)\right)^2 \le \left(\sum_{j=1}^m c_j\, p(r_j)^2\right)\left(\sum_{j=1}^m \frac{\phi_j(r_0)^2}{c_j}\right) = \left(\sum_{j=1}^m c_j\, p(r_j)^2\right) P_m(r_0).$$
   Dividing by $P_m(r_0) = 1/c_0 > 0$ gives $\sum_{j=1}^m c_j\, p(r_j)^2 \ge c_0\, p(r_0)^2$, with equality at $p = P_m$. Thus $L((x^3 - y^2) q^2) \ge 0$ for all $\deg q \le \omega - 2$, i.e. $M_{\omega-2}((x^3 - y^2) L) \succeq 0$.

#### Step 3.3: Exact objective value

Applying $L$ to the Putinar SOS identity of Corollary 3, every term on the right-hand side vanishes under $L$:
- $L\bigl(((1 - x) R_m(x))^2\bigr) = 0$ because $(1 - r_j) R_m(r_j) = 0$ for all $j = 0, \dots, m$;
- $L\bigl((y P_m(x))^2\bigr) = L\bigl((y R_m(x))^2\bigr) = 0$ because $y = 0$ on $\operatorname{supp}(\mu_m)$;
- $L\bigl(P_m(x)^2 (x^3 - y^2)\bigr) = 0$ by equality in Cauchy–Schwarz at $p = P_m$;
- $L\bigl(R_m(x)^2 (1 - x^2 - y^2)\bigr) = 0$ because $R_m(r_j) = 0$ for $j < m$ and $1 - r_m^2 = 0$ for $j = m$.

Therefore $2(4m^2 - 1) L(x) + 2 = 0$, so
$$f_\omega^{\mathrm{mom}} \le L(x) = -\frac{1}{4m^2 - 1} = -\frac{1}{(2\omega - 3)(2\omega - 1)}.$$
Combining this with Corollary 3 and weak duality $f_\omega^{\mathrm{sos}} \le f_\omega^{\mathrm{mom}}$ completes the proof. $\blacksquare$

---

## Remark (Necessity of the Ball Constraint)

If the ball constraint $1 - x^2 - y^2 \ge 0$ is omitted (minimizing $x$ over the unbounded cuspidal region $x^3 - y^2 \ge 0$ alone), then every finite-order Putinar relaxation is $-\infty$: setting $y = 0$ in $x - \gamma = \sigma_0(x,y) + \sigma_1(x,y)(x^3 - y^2)$ gives $x - \gamma = \sigma_0(x, 0) + x^3 \sigma_1(x, 0)$, where $\sigma_0(x,0)$ has even degree and $x^3 \sigma_1(x,0)$ has odd degree $\ge 3$ unless $\sigma_1(x,0) \equiv 0$, forcing $\sigma_0(x,0) = x - \gamma$, which is impossible for a sum of squares.

---

## Verification Scope

- **Lean 4 (`CuspMomentSOS.lean`, pure Lean 4 core v4.36.0, zero Mathlib, zero `sorry`, standard axioms only):** Formally verifies the Chebyshev-type integer polynomial recurrences `C_poly`, `S_poly`, the Pell and cross identities (`pell_identity`, `cross_identity`), exact parity and divisibility by $2$ and by $x$, the degree bounds (`R_poly_length`, `P_poly_length`), the exact univariate SOS identity (`univariate_sos_identity`), the exact 2D Putinar SOS certificate (`putinar_sos_certificate`), the sign change of $R_m$ on $(-1, 0)$ (`R_eval_zero`, `R_eval_neg_one_neg`), and the weighted Lagrange–Cauchy–Schwarz inequality over $\mathbb{Z}$ (`weighted_cauchy_schwarz`).
- **Analytic steps proved on paper and verified numerically in `verify.py`:** Strict monotonicity of $\arg \Phi_m(\theta)$ on $[0, \pi/2]$, interlacing of the real roots of $R_m$ and $P_m$, real Lagrange interpolation, and PSD of the dual moment/localizing matrices (checked explicitly in `verify.py` for $m = 1, \dots, 10$, $\omega = 2, \dots, 11$, with objective error $\le 6.81 \times 10^{-15}$ and worst minimum eigenvalue $-8.67 \times 10^{-19}$).
