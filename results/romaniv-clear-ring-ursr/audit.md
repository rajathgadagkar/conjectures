# Audit Report: Refutation of Question 2.4 of Romaniv (`arXiv:2612.09557v1`)

## 1. Statement Fidelity
- **Source preprint:** Oleh Romaniv, *Clear Rings, Unit-Regular Stable Range One, and Peirce--Schur Decompositions*, `arXiv:2612.09557v1` (December 6, 2026), Section 2, Question 2.4:
  > *"Does every commutative clear ring $R$ of stable range one satisfy $\mathrm{ursr}(R) = 1$?"*
- **Definitions verified verbatim against `arXiv:2612.09557v1`:**
  - Associative ring $R$ with identity $1 \neq 0$; unit group $U(R)$; unit-regular elements $U_{\mathrm{reg}}(R) = \{r \in R : \exists v \in U(R),\; rvr = r\}$.
  - Clear ring: every $a \in R$ satisfies $a = r + u$ with $r \in U_{\mathrm{reg}}(R)$ and $u \in U(R)$.
  - Stable range one ($\mathrm{sr}(R) = 1$): $Ra + Rb = R \implies \exists z \in R,\; a + bz \in U(R)$.
  - Unit-regular stable range one ($\mathrm{ursr}(R) = 1$, left-right symmetric by Theorem 2.5): $Ra + Rb = R \implies \exists r \in U_{\mathrm{reg}}(R),\; a + br \in U(R)$.
- **Resolution:** Answered in the **negative** by constructing a countable commutative $2$-good integral domain $R$ ($\mathbb{Q}$-algebra, ascending union of countable UFDs) with $\mathrm{sr}(R) = 1$ and $\mathrm{ursr}(R) \neq 1$.

## 2. Lean 4 Formalization Audit
- **File:** `ClearRingURSR.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0` (zero Mathlib, zero `sorry`, zero warnings).
- **Verified theorems & `#print axioms` output:**
  - `ClearRingURSR.CommDomain.domain_unitReg_iff`: no axioms
  - `ClearRingURSR.CommDomain.twoGood_imp_clear`: no axioms
  - `ClearRingURSR.CommDomain.witness_not_ursr1`: `[propext]`
  - `ClearRingURSR.CommDomain.linear_primitive_unit_factor`: no axioms
  - `ClearRingURSR.Poly.binomial_eq_oneMinusXPow`: `[propext, Quot.sound]`
  - `ClearRingURSR.Poly.cleared_three_term_classification`: `[propext, Quot.sound]`
  - `ClearRingURSR.Poly.stepA_laurent_forces_unit`: `[propext, Quot.sound]`
  - `ClearRingURSR.Poly.stepB_laurent_impossible`: `[propext, Quot.sound]`
  - `ClearRingURSR.Poly.t_not_assoc_x_minus_t`: no axioms
  - `ClearRingURSR.Poly.linear_poly_not_unit`: `[propext, Quot.sound]`
  - `ClearRingURSR.ascending_union_counterexample`: `[propext, Quot.sound]`
- **Scope boundary (explicitly stated in `paper.tex` Intro & Remark 2):** Pure Lean 4 formally proves the domain characterization, trinomial lemma, six-case Step A Laurent classification and unit-forcing deduction, Step B Laurent binomial impossibility, irreducibility/non-associativity/base-case lemmas, and ascending-union assembly theorem. Standard textbook UFD facts (Gauss's Lemma for $R_n[t]$ and the unit group of a localization of a UFD at primes) and the countable dovetailing schedule are proved on paper.

## 3. Python 3 Verification Audit
- **File:** `verify.py` (Python 3 stdlib only: `fractions`, `itertools`).
- **Results:**
  - Step A exhaustive check on $[-4, 4]^4$ ($6{,}480$ tuples with $(k, m) \neq (0, 0)$): **exactly 6** $S_3$ solutions found, all forcing $p \in U(R_n)$ or $1 + pq \in U(R_n)$.
  - Step B exhaustive check on $[-6, 6]^2$ ($156$ tuples with $k \neq 0$): **zero** solutions.
  - Concrete 3-stage birational simulation $R_0 \subset R_1 \subset R_2 \subset R_3$ ($3{,}125$ unit exponent vectors in $[-2, 2]^5$): $1 + p(q - w)$ always retains $\ge 3$ distinct Laurent monomials in $(U_1, \dots, U_5)$, never a unit.
  - Characteristic-$p$ remark verified for $p \in \{3, 5\}$: $(1 - s)^p = 1 - s^p$ in $\mathbb{F}_p[s]$.

## 4. Bibliographic Audit
Every bibliography entry in `paper.tex` was verified against primary publisher/repository records:
- `[GM88]` K. R. Goodearl & P. Menal, *J. Pure Appl. Algebra* 54 (1988), no. 2–3, 261–287.
- `[Rom26]` O. M. Romaniv, `arXiv:2612.09557v1` (Dec 6, 2026), Section 2, Question 2.4 & Theorems 2.2, 2.5.
- `[Vam05]` P. Vámos, *Q. J. Math.* 56 (2005), no. 3, 417–430.
- `[Vas84]` L. N. Vaserstein, *J. Pure Appl. Algebra* 34 (1984), no. 2–3, 319–330.
- `[ZDR21]` B. V. Zabavsky, O. V. Domsha & O. M. Romaniv, *Mat. Stud.* 55 (2021), no. 1, 3–9.
