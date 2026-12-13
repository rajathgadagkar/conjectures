# Verification & Audit Report: Result #27

- **Target Preprint:** Shourya Viren, *Uniform Average Mixing on Paths: Computer-Assisted Certificates and Classification up to 63 Vertices*, [`arXiv:2612.12347`](https://arxiv.org/abs/2612.12347) (`[quant-ph]`, December 2026), Conjecture 1.5.
- **Claimed Resolution:** Unconditional proof of Uniform Average Mixing (UAM) on $P_{p^k - 1}$ for **every odd prime power $q = p^k$** ($p \ge 3$ prime, $k \ge 1$), realized both by an exact finite-support probability measure on $\mathbb{R}$ and by a compactly supported $C^\infty$ probability density on $\mathbb{R}$.

---

## 1. Statement Fidelity

- **Definitions checked verbatim against `arXiv:2612.12347`:**
  - $P_{q-1}$ has $n = q - 1$ vertices, eigenvalues $\theta_r = 2\cos(r\pi/q)$, eigenvectors $v_r(u) = \sqrt{2/q}\sin(ru\pi/q)$ ($1 \le r, u \le n$), and mixing matrix $M(t) = U(t) \circ \overline{U(t)}$ where $U(t) = e^{itA}$.
  - UAM requires a Borel probability measure $\mu$ on $\mathbb{R}$ with $\int_{\mathbb{R}} M(t)\,d\mu(t) = \frac{1}{n} J$.
  - Scope honesty: Conjecture 1.5 covers all $q \ge 3$ with no Bohr-frequency parity collision (i.e., $6 \nmid q$ for $q \ge 12$, $15 \nmid q$, $21 \nmid q$). Our proof unconditionally resolves the entire infinite two-parameter family of **all odd prime powers $q = p^k$** ($p \ge 3$ prime, $k \ge 1$); even multiples and composite odd moduli with $\ge 2$ distinct prime factors remain open for $q > 64$.

---

## 2. Lean 4 Formalization Scope & Axiom Audit

- **File:** `PathUAMPrimePowers.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0` (zero Mathlib, zero `sorry`, zero `native_decide`)
- **Formally verified in Lean 4:**
  - `odd_index_partition`: $M(p, k) = B_0(p) + p \cdot B(p, k)$ for all odd $p \ge 3$, $k \ge 1$.
  - `torus_dimension_eq`: $2(B_0 + (p-1)B) = p^{k-1}(p-1)$ for all odd $p \ge 3$.
  - `B0_le_B` and `B_ge_three_of_ne_9_25`: injection feasibility $B_0 \le B$ ($k \ge 2$) and exact classification of $B \ge 3$ vs. $q \in \{9, 25\}$.
  - `prime_case_weights`, `universal_weight_sum_and_slack`, `universal_class_matching`, and `q25_exact_weights`: exact cleared-denominator rational weight sums and strictly positive Haar slack $w_0 > 0$ for every odd prime power $q = p^k$ ($k = 1$, $q = 25$, and all other $k \ge 2$).
  - `class2ShiftVec_length`, `class2ShiftVec_sum`, `class2ShiftVec_not_div`: explicit Class-2 shift vector of length $p$, zero sum, and non-divisibility by every $B \ge 3$.
  - `orbitStep_odd`, `gcd_two_odd`, `mixing_matrix_algebra`: orbit parity preservation, $\gcd(2, p) = 1$, and cleared-denominator mixing-matrix algebra.
- **Proved on paper (`proof.md`, `paper.tex`) and checked numerically (`verify.py`):**
  - Cyclotomic field degree $[\mathbb{Q}(\zeta_{2p^k})^+ : \mathbb{Q}] = \varphi(2p^k)/2$, Chebyshev generation, and Kronecker's theorem yielding $G_{p^k} = \mathbb{T}^{B_0} \times (H_p)^B$.
  - Haar expectation computations on $H_p$ and the calculus / Separating Hyperplane / Carathéodory / mollification bridge from $\mathbf{c} \in \operatorname{int}(K)$ to finite-support and $C^\infty$ measures on $\mathbb{R}$.
- **Axiom check (`#print axioms`):** Only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); `q25_exact_weights` uses zero axioms.

---

## 3. Standalone Python 3 Verification (`verify.py`)

- **Command:** `python3 results/viren-path-uam-prime-powers/verify.py` (stdlib only)
- **Checks passed:**
  1. Target coherence $\implies M = J/(q-1)$: max error $2.22 \times 10^{-16}$ across $q \in \{3, 5, 7, 9, 11, 25, 27, 49\}$.
  2. Exact orbit decomposition (all $+1$ signs, $\sum_{\text{free}} \theta_r = 1$, zero block sums) and exact rational weights with $w_0 > 0$ for all tested odd prime powers up to $q = 343$.
  3. Direct finite-subgroup exact summation on $G_9$: max coherence error $1.07 \times 10^{-16}$, max $|\mathbb{E}[M_{uw}] - 1/8| = 3.19 \times 10^{-16}$.
  4. Exact Class-2 permutation-average and diagonal-shift Fourier identities verified to $< 10^{-14}$.
