# Verification Audit — Gaiser–Zavhorodko Open Problem 5.1 (`arXiv:2612.02949v1`)

## 1. Statement Fidelity

Source preprint: Collier Gaiser and Mykyta Zavhorodko, *Off-diagonal Rado numbers for equations with unit fractions*, `arXiv:2612.02949v1` (`math.CO`, December 2, 2026), Section 5, **Open Problem 5.1**:

> **Open Problem 5.1.** *Let $k \in \mathbb{N} \setminus \{1\}$. Is it true that $f(\mathcal{L}_k, \mathcal{U}_\ell) \le (k+1)\ell$ for all sufficiently large $\ell$?*

Definitions verified verbatim against Section 1 of `arXiv:2612.02949v1`:
- $\mathcal{L}_k$: the linear equation $x_1 + x_2 + \dots + x_k = y$ in positive integers (elements may repeat).
- $\mathcal{U}_\ell$: the unit-fraction equation $\frac{1}{x_1} + \frac{1}{x_2} + \dots + \frac{1}{x_\ell} = \frac{1}{y}$ in positive integers (elements may repeat).
- $f(\mathcal{L}_k, \mathcal{U}_\ell)$: the least positive integer $N$ such that every 2-coloring $\Delta : \{1, 2, \dots, N\} \to \{\text{Red}, \text{Blue}\}$ admits either a Red solution to $\mathcal{L}_k$ or a Blue solution to $\mathcal{U}_\ell$.

Our theorem establishes the stronger explicit bound:
- For every integer $k \ge 2$ and every integer $\ell \ge k^3 + 12k^2 + 10$, every 2-coloring of $\{1, \dots, (k+1)\ell\}$ contains a Red solution to $\mathcal{L}_k$ or a Blue solution to $\mathcal{U}_\ell$, hence $f(\mathcal{L}_k, \mathcal{U}_\ell) \le (k+1)\ell$.
- Combined with Theorem 4.1 of `arXiv:2612.02949v1`, this pins $f(\mathcal{L}_k, \mathcal{U}_\ell)$ to the width-$\ell$ interval $[k\ell + k - 1,\ (k+1)\ell]$ for all $k \ge 2$ and $\ell \ge k^3 + 12k^2 + 10$.

## 2. Lean 4 Kernel & Axiom Audit

- **File:** `OffDiagonalRadoUnitFractions.lean` (1,088 lines, pure Lean 4 core, zero Mathlib).
- **Toolchain:** `leanprover/lean4:v4.36.0` (pinned in repository root `lean-toolchain`).
- **Command:** `lean results/gaiser-zavhorodko-off-diagonal-rado/OffDiagonalRadoUnitFractions.lean`
- **Result:** Exit code `0`, zero errors, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`.
- **Main Theorem Signature:**
  ```lean
  theorem open_problem_5_1 (k l : Nat) (hk : 2 ≤ k) (hl : k ^ 3 + 12 * k ^ 2 + 10 ≤ l)
      (col : Nat → Bool) :
      HasRedLk k ((k + 1) * l) col ∨ HasBlueUl l ((k + 1) * l) col
  ```
- **Exact Axiom Output (`#print axioms`):**
  ```text
  'OffDiagonalRadoUnitFractions.open_problem_5_1' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Faithfulness of Formalized Predicates:**
  - `HasRedLk k N col`: exists a list `xs` of length `k` with all entries in `[1, N]` colored Red (`false`) whose sum `xs.sum` lies in `[1, N]` and is colored Red (`false`).
  - `HasBlueUl l N col`: exists a list `xs` of length `l` with all entries in `[1, N]` colored Blue (`true`) and `y ∈ [1, N]` colored Blue (`true`) such that the cross-multiplied integer equation `y * ∑_i (∏_{j ≠ i} xs_j) = ∏_i xs_i` holds (exact equivalent of `∑ 1/x_i = 1/y` over `ℚ` since all `x_i, y ≥ 1`, and verified directly via the 1-term and 2-term specializations `blue_ul_one_term` and `blue_ul_two_term`).

## 3. Independent Python 3 Verification Audit

- **File:** `verify.py` (309 lines, Python 3 standard library only: `fractions.Fraction`).
- **Command:** `python3 results/gaiser-zavhorodko-off-diagonal-rado/verify.py`
- **Checks Performed:**
  1. **Symbolic branch & exact rational verification:** Across all 168 pairs `(k, l)` with `2 ≤ k ≤ 15` and all 12 residue classes of `l mod 12` (at `l = k³ + 12k² + 10 + r`), independently verifies every unit-fraction identity in exact `Fraction` arithmetic, every range bound `1 ≤ x ≤ (k+1)l`, and every Case 1 / Case 2 subcase (`b ≥ 3`, `(3,3)`, `(5,3)`, and `b = 2` with Even-Straddle).
  2. **Direct DPLL SAT verification:** Runs an exact DPLL solver restricting Blue to 1-term and 2-term $\mathcal{U}_\ell$ solutions on 4 small instances, confirming UNSAT (every 2-coloring of `[1, (k+1)l]` has a Red $\mathcal{L}_k$ or a 1-/2-term Blue $\mathcal{U}_\ell$).
- **Result:** Exit code `0`, `ALL CHECKS PASSED.`

## 4. Manuscript Audit

- **File:** `paper.tex` (237 lines) → `paper.pdf` (6 pages, 239,307 bytes via two-pass `pdflatex`).
- **Bibliography:** All 5 entries (`[BR91]`, `[Gai24]`, `[GZ26]`, `[LR14]`, `[RS01]`) verified verbatim against the source preprint `arXiv:2612.02949v1`.
