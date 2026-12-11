# Verification & Audit Report — Result #25

**Problem:** Section 6, Remark 1 (Exact Least Period of $G_k(q)$) of George E. Andrews and Mohamed El Bachraoui, *Periodicity of two-color partitions and their limits*, `arXiv:2612.08279v1` (`[math.NT]`, 04 Dec 2026).

**Author:** Rajath Gadagkar

---

## 1. Statement Fidelity Audit

- **Definition of $G_k(q)$, $T_k(q)$, and $S_k(x)$:** Checked verbatim against Section 3 (Eq. 3.2) of `arXiv:2612.08279v1`:
  $$G_k(q) = q T_k(q) = q S_k(q^2), \qquad S_2(x) = \frac{1}{1 - x}, \qquad (1 - x^{2k-1}) S_{k+1}(x) = (1 - x^{k-1}) S_k(x) + x^{k-1} \quad (k \ge 2).$$
  In `ExactLeastPeriod.lean`, the integer coefficient sequences `c k n = [x^n] S_k(x)` and `G k n = [q^n] G_k(q)` are defined directly from this recurrence with no intermediate shortcuts.
- **Theorem 2 & Remark 1 of `arXiv:2612.08279v1`:** Theorem 2 proves $G_k(q)$ has period $2 N_k = 2 \operatorname{lcm}(1, 3, \dots, 2k - 3)$. Section 6, Remark 1 observes that $G_5(q)$ has period $70 < 210 = 2 N_5$ and explicitly states *"We do not consider the least-period problem here."*
- **Formalized Theorem:** `ExactLeastPeriod.exact_least_period_G` proves unconditionally for every integer $k \ge 2$:
  1. $G_k(n + 2 M_k) = G_k(n)$ for all $n \in \mathbb{N}$;
  2. For every positive integer $P > 0$, if $G_k(n + P) = G_k(n)$ for all $n \in \mathbb{N}$, then $(2 M_k) \mid P$;
  where $M_k = \operatorname{lcm}(\{1\} \cup \{d \ge 3 \text{ odd} : \lfloor (2k - 3)/d \rfloor \text{ is odd}\})$.

---

## 2. Lean 4 Kernel & Axiom Audit

- **File:** `ExactLeastPeriod.lean` (4,901 lines, pure Lean 4 core, zero external dependencies / no Mathlib).
- **Toolchain:** `leanprover/lean4:v4.36.0`.
- **Command:** `lean ExactLeastPeriod.lean`
- **Result:** Exit code `0`, zero warnings, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
- **Axiom Output (`#print axioms ExactLeastPeriod.exact_least_period_G`):**
  ```text
  'ExactLeastPeriod.exact_least_period_G' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Formalization Architecture (Self-Contained in Pure Lean 4 Core):**
  - **Part 1–2:** Abstract fields (`KField`), characteristic-zero fields (`CharZeroField`), quotient rationals `Q` with strict positivity `Q.isPos` and canonical embedding `Q.embed`, polynomial ring `Poly K` (degree, evaluation, formal derivative, Euclidean division, Bézout's identity, irreducibility, UFD prime-power divisibility `Poly.dvd_of_all_irred_pow_dvd`).
  - **Part 3A–3B:** Quotient fields `QuotField F = Q[x]/(F)`, `mapPoly`, separability of irreducibles over `Q`, valuation bridge `mapPoly.pow_dvd_iff_linear_pow_dvd`, primitive roots `IsPrimRoot`, squarefreeness of $X^d - 1$, Euler totient $\phi$ with $\sum_{k \mid d} \phi(k) = d$, cyclotomic polynomial existence `exists_cycPoly`, and `exists_primRoot_field`.
  - **Part 3C:** Canonical polynomials `Q_poly`, `P_poly`, exact Taylor valuations `ExactVal`, pole at $x = 1$ (`rho_seq`, `local_val_at_one`), finite $q$-Chu-Vandermonde (`q_chu_vandermonde`, `q_chu_vandermonde_spec`), cycle constants `omega1`, `omega2` (`omega1_mul_omega2`), positive rational sequence `u_seq` (`u_seq_pos`), and Cyclotomic Phase-Switching Theorem (`local_val_at_prim_odd`).
  - **Part 3D:** `leastPeriodS`, `poly_dvd_iff_leastPeriodS_dvd`, formal power series Cauchy product `fpsMul`, exact recurrence `c`, `G`, `Q_poly_fpsMul_c`, `c_periodic_iff_poly_dvd`, and main theorem `exact_least_period_G`.

---

## 3. Independent Python 3 Verification Audit

- **File:** `verify.py` (standalone, zero external dependencies).
- **Command:** `python3 verify.py`
- **Result:** Exit code `0`, all 5 test suites passed:
  1. **Direct power-series least-period check (`k = 2..9`, length `20,000`):** Verified exact periodicity with period $M_k$ and strict failure of every maximal proper divisor of $M_k$ directly on the integer coefficients $c_k(n)$, confirming $P_{\min}(G_k) = 2, 6, 30, 70, 630, 1386, 18018, 12870$.
  2. **Finite $q$-Chu-Vandermonde & specialization (`m = 0..7`):** Verified both the general identity and specialized form over exact rationals `Fraction` across multiple $(q, b)$ choices.
  3. **Exact cyclotomic-ring Laurent evolution (`odd d = 3, 5, ..., 15`, 4 full cycles):** Verified $\omega_1 \omega_2 = 1$, $N_0(\zeta) = \omega_1 (-\zeta^{-m})^m \ne 0$, and $N_a(\zeta) = u_a N_0(\zeta)$ inside $\mathbb{Q}[x]/(\Phi_d(x))$ across 4 complete phase cycles.
  4. **Pole at $x = 1$ & period averages (`k = 2..9`):** Verified that $\rho_k$ equals the exact rational average $\frac{1}{M_k} \sum_{n=0}^{M_k - 1} c_k(n)$ for every $2 \le k \le 9$.
  5. **Comparison with Andrews–El Bachraoui bound $2 N_k$ (`k = 2..500`):** Verified $P_{\min}(G_k) \mid 2 N_k$ for all $2 \le k \le 500$, exact equality $P_{\min}(G_k) = 2 N_k \iff k \in \{2, 3, 4, 6\}$ in this range, and the non-monotonic drop $P_{\min}(G_9) = 12870 < 18018 = P_{\min}(G_8)$.
