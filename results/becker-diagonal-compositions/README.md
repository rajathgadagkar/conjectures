# Improved Diagonal Compositions over ℚ for Degrees d = 3 and d = 5 (arXiv:2611.11750)

**Source:** Hua-Lin Huang, Yiming Liu, Huajun Lu, and Yilun Tang, [*Becker's Conjecture on Compositions of Higher Degree Diagonal Forms*](https://arxiv.org/abs/2611.11750) (`arXiv:2611.11750v1`, November 9, 2026), Theorem 3.2 & Section 5.

**Open Question (Section 5):** *Theorem 3.2 gives polynomial compositions of size `[r, s, 2^(d-1)]` over `ℚ` for odd `d > 2` (`4` summands for `d = 3`, `16` for `d = 5`). Reducing the number of summands over `ℚ` was left open.*

**Outcome:** **Improved sharply for both `d = 3` and `d = 5` over every characteristic-zero field `F` (including `ℚ`):**

| Degree d | Theorem 3.2 bound (`arXiv:2611.11750`) | New bound over `ℚ` | Type | Smallest refuted `[r, s, n]` |
| :-: | :-: | :-: | :--- | :-: |
| `d = 3` | `n = 4` (`2²`) | **`n = 3`** | Rational (`ℚ(X, Y)`) | **`[2, 2, 3]`** (minimal nontrivial!) |
| `d = 5` | `n = 16` (`2⁴`) | **`n = 6`** | Polynomial (`ℚ[X, Y]`) | **`[2, 4, 6]`, `[3, 3, 6]`** (`rs ≥ 7`) |

## Identities

- **Degree `d = 3` (Ryley identity):** With `p = N² + 3`, `q = N² - 3`, `r = 36 N²`,
  `(p³ + qr)³ + (-p³ + pr)³ + (-qr)³ = N · (6 N p²)³`.
  Substituting `N = S₃(X) S₃(Y)` and dividing by `(6 N p²)³` gives a `[r, s, 3]` rational composition over `ℚ(X, Y)`.
- **Degree `d = 5` (Choudhry multigrade identity):** With `(a, b, c) = (-225478523, -172632729, 112165576)` and `(d, e, f) = (-291996273, 277027261, 100192381)`, all moments `k ∈ {0, 1, 2, 3, 5}` cancel and
  `(T + a)⁵ + (T + b)⁵ + (2T + 2c)⁵ + (-T - d)⁵ + (-T - e)⁵ + (-2T - 2f)⁵ = C₁ · T`
  with `C₁ = -39,229,512,181,325,041,564,326,437,290,620,000 ≠ 0`. Substituting `T = S₅(X) S₅(Y) / C₁` gives a `[r, s, 6]` polynomial composition over `ℚ[X, Y]`.

## Files

- [`verify.py`](verify.py) — Exact symbolic polynomial verification in `ℤ[N]` and `ℤ[T]` plus concrete rational checks.
- [`BeckerCompositions.lean`](BeckerCompositions.lean) — Pure Lean 4 formalization of both identities over `ℤ` (zero Mathlib, zero `sorry`, standard axioms only).
- [`paper.tex`](paper.tex) — Self-contained LaTeX note.

## Reproduce

```bash
python3 verify.py
lean BeckerCompositions.lean
```
