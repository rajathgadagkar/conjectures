# Audit Report: Alanazi–Kalita–Mahanta–Saikia Conjecture 10.3 (First Part)

**Target:** `arXiv:2611.38934v1` (28 November 2026), *Inequalities and Parity Biases involving Partitions with Parts Separated by Parity*, Conjecture 10.3 (first part).

**Author:** Rajath Gadagkar

---

## 1. Statement Fidelity

- **Conjecture 10.3 (first part, Convention (A)):** Verified verbatim against `arXiv:2611.38934v1`:
  $$q_{eu}^{od}(n) > 5\,q_{od}^{eu}(n) \qquad \text{for all even } n \ge 2.$$
- **Table 1 cross-check ($n = 1, \dots, 8$):** `verify.py` reproduces Table 1 of `arXiv:2611.38934v1` verbatim:
  - $`q_{eu}^{od}(1..8) = [0, 1, 1, 2, 2, 3, 3, 6]`$
  - $`q_{od}^{eu,\mathrm{(A)}}(1..8) = [0, 0, 1, 0, 1, 0, 2, 1]`$
- **Remark 10.4 / Theorem 1.7:** Verified computationally for all $1 \le m \le 200$: $`q_{eu}^{od}(2m) \ge q_{od}^{eu}(2m) + p(m)`$.

## 2. Independent Python Verification (`verify.py`)

Executed with Python 3 standard library only (`python3 verify.py` -> `ALL CHECKS PASSED`):

1. **Table 1 & Remark 10.4:** Exact DP matches Table 1 ($n = 1 \dots 8$) and verifies Remark 10.4 for $1 \le m \le 200$.
2. **Bijection & $`\Psi_1`$ + $`\Psi_1^{-1}`$:** Exhaustively verified on all $1{,}038$ partitions of $`Q_{od}^{eu,\mathrm{(A)}}(2m)`$ for $1 \le m \le 24$ (0 collisions, 100% left-inverse recovery).
3. **Three-Copy Injection $`\Gamma`$ + $`\Gamma^{-1}`$ & Strictness Witness:** Exhaustively verified on all $310{,}962$ partitions of $`P_2(66)`$ ($932{,}886$ total images across Copies 0, 1, 2; 0 collisions; 100% left-inverse recovery; witness $`(49, 2, 2, 1^{12})`$ verified in $S(66)$ and outside $`\mathrm{im}(\Gamma)`$).
4. **Finite Range & Extended DP:** Verified $`4\,q_{od}^{eu}(2m) < p(m)`$ and $`q_{eu}^{od}(2m) > 5\,q_{od}^{eu}(2m)`$ for all $1 \le m \le 200$ (tightest ratio is $6.00$ at $2m = 8$; at $2m = 130$, $4\,q_{od} = 472{,}020 < 2{,}012{,}558 = p(65)$; at $2m = 200$, $4\,q_{od} = 28{,}029{,}460 < 190{,}569{,}292 = p(100)$).

## 3. Lean 4 Formalization (`AlanaziFivefoldBound.lean`)

- **Toolchain:** Pure Lean 4 core (`leanprover/lean4:v4.36.0`), zero Mathlib imports, zero `sorry`, zero `admit`, zero `native_decide`.
- **Formalized Components:**
  - Universal reduction theorems (`fivefold_from_fourfold`, `fourfold_from_injections`, `conjecture_10_3_part1`).
  - Complete $`\Psi_1`$ sum preservation across all branches and strict disjointness / unique $(r, s)$ recovery of the $`m_2`$-intervals (`psi1M2_ge_three`, `psi1M2_injective`, `psi1_sum_general`, `psi1_sum_s0`, `psi1_sum_r2_s4_sub1..5`).
  - Complete validity and $S(m)$-membership proofs for all 8 small families (`family_F1_F2_valid` through `family_F8_valid`), Copy 1 special image (`copy1_special_valid`), and strictness witness (`strictness_witness_valid`) for all $m \ge 66$.
  - Kernel-checked exact DP verification of $p(0..12)$ and $p(20) = 627$ via `decide`.
- **Axiom Policy:** Only standard Lean axioms (`propext`, `Quot.sound`); `#print axioms` audited by CI.

## 4. LaTeX Manuscript (`paper.tex` / `paper.pdf`)

- Compiles cleanly with `pdflatex` with zero errors and zero undefined references.
