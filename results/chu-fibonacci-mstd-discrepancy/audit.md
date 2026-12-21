# Verification Audit — Chu Questions 3.3 & 3.4 (Fibonacci MSTD Discrepancy)

**Target Preprint:** Hùng Việt Chu, *When Undergraduates Become Discoverers: Finite Reduction, MSTD Sets, and Fibonacci Numbers*, [arXiv:2612.25432v1](https://arxiv.org/abs/2612.25432) [math.NT], December 15, 2026.  
**Author:** Rajath Gadagkar

---

## 1. Statement Fidelity Check

| Item | Preprint Definition / Question (`arXiv:2612.25432v1`) | Our Resolution & Scope |
| :--- | :--- | :--- |
| Fibonacci set $\mathcal{F}$ | $F_0 = 0, F_1 = 1, F_{n+2} = F_{n+1} + F_n$; $\mathcal{F} = \{0, 1, 2, 3, 5, 8, \dots\}$; $f_i = F_{i+1}$ ($i \ge 1$) | Exact match (`pfib 0 = 1, pfib 1 = 2, ...`, $0$ handled explicitly via $B = (A \cap \mathcal{F}) \setminus \{0\}$) |
| MSTD set | Finite nonempty $A \subset \mathbb{Z}$ with $|A + A| > |A - A|$ | Exact match (`isMSTD A := (diffset A).length < (sumset A).length`) |
| **Question 3.3** | Determine $\beta(\mathcal{F}) := \inf_{(A_n)} \liminf_{n \to \infty} |A_n \setminus \mathcal{F}|/|A_n|$. *Is $\beta(\mathcal{F}) = 1 - \alpha_0$?* ($\alpha_0 = 0.5969682832\ldots$, root of $\alpha^2(2 - \alpha) = 1/2$) | **Answered in the negative:** $\beta(\mathcal{F}) \ge 1 - \alpha_1 = 0.4209252841\ldots > 0.4030317168\ldots = 1 - \alpha_0$ ($\alpha_1^2(13 - 7\alpha_1) = 3$) |
| **Question 3.4** | Determine $M(r) := \max\{|A \cap \mathcal{F}| : A \text{ MSTD}, |A \setminus \mathcal{F}| = r\}$ for $r \ge 3$ (esp. $M(3)$). *How does $M(r)$ grow as $r \to \infty$?* | **Asymptotic growth resolved:** $M(r) = \Theta(r)$, with $\lfloor r/10^{10} \rfloor \le M(r)$ ($r \ge 10^{10}\cdot 8^{18}$), $M(r) \le 3r + 10$ ($r \ge 3$), and $\limsup M(r)/r \le 1.3757185364\ldots$. Exact finite value $M(3)$ explicitly noted as open. |

---

## 2. Lean 4 Kernel & Axiom Audit

- **Toolchain:** `leanprover/lean4:v4.36.0` (zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`)
- **Command:** `lean results/chu-fibonacci-mstd-discrepancy/FibonacciMSTDDiscrepancy.lean`
- **Exit Code:** `0`
- **Axiom Output:**
```text
'FibonacciMSTDDiscrepancy.pfib_sum_summands_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'FibonacciMSTDDiscrepancy.mstd_symmetry_collision_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FibonacciMSTDDiscrepancy.mstd_fibonacci_six_seven_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FibonacciMSTDDiscrepancy.root_separation_exact' does not depend on any axioms
'FibonacciMSTDDiscrepancy.hegartyPow_props' depends on axioms: [propext, Classical.choice, Quot.sound]
'FibonacciMSTDDiscrepancy.hegarty_pow18_doubling_gap' does not depend on any axioms
'FibonacciMSTDDiscrepancy.sidon3_sumset_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'FibonacciMSTDDiscrepancy.linear_lower_bound_M' depends on axioms: [propext, Classical.choice, Quot.sound]
'FibonacciMSTDDiscrepancy.linear_upper_bound_M' depends on axioms: [propext, Quot.sound]
'FibonacciMSTDDiscrepancy.linear_upper_bound_M_with_zero' depends on axioms: [propext, Quot.sound]
```
Every declaration depends exclusively on standard Lean 4 core axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## 3. Standalone Python 3 Verification Log

- **Command:** `python3 results/chu-fibonacci-mstd-discrepancy/verify.py`
- **Exit Code:** `0`
- **Output:**
```text
[PASS] Lemma A: max positive Fibonacci sum-summand multiplicity over f_1..f_30 is 3 (28 sums attain 3; first 5: [4, 6, 10, 16, 26]).
[PASS] Lemma B: 6|B-B| + 7|U| + 6 <= 6*C(|A|+1, 2) verified on Chu Example 2.1 (150 <= 216) and 20 total MSTD instances.
[PASS] Question 3.3 roots: alpha_1 = 0.5790747159 < 0.58 < 0.59 < 0.5969682832 = alpha_0;
       beta(F) >= 1 - alpha_1 = 0.4209252841 > 0.4030317168 = 1 - alpha_0 (gain +0.0178935674);
       limsup M(r)/r <= alpha_1/(1 - alpha_1) = 1.3757185364 (improving 1.4811943041).
[PASS] Question 3.4 construction: |H|=8, |H+H|=26, |H-H|=25; H^2+S_4 verified (256, 6760, 8125);
       k=18 minimal (26^18 - 2*25^18 = 375679743280215251127326 > 0), Lean margin verified, c_* ~ 2.894131e-10.
ALL CHECKS PASSED.
```
