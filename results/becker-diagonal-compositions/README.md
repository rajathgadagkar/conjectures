# Improved Diagonal Compositions over ℚ for Degrees d = 3 and d = 5 (arXiv:2611.11750)

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)

**Source:** Hua-Lin Huang, Yiming Liu, Huajun Lu, and Yilun Tang, [*Becker's Conjecture on Compositions of Higher Degree Diagonal Forms*](https://arxiv.org/abs/2611.11750) (`arXiv:2611.11750v1`, November 9, 2026), Theorem 3.2 & Section 5.

**Background & Open Question (Section 5):** A **composition of degree-`d` diagonal forms of size `[r, s, n]`** over a field `F` is an identity
```text
(X₁^d + … + Xᵣ^d)(Y₁^d + … + Yₛ^d) = Z₁^d + … + Zₙ^d
```
where `Z₁, …, Zₙ` lie in `F[X, Y]` (polynomial composition) or `F(X, Y)` (rational composition). Becker conjectured in 1974 that for `d ≥ 3` no composition with `n < r · s` exists (at least when `Zₖ` are bilinear or low-degree forms). In Theorem 3.2 of `arXiv:2611.11750v1`, Huang, Liu, Lu, and Tang construct polynomial compositions of size `[r, s, 2^(d-1)]` over `ℚ` for every odd `d > 2`—giving `n = 4` for `d = 3` and `n = 16` for `d = 5`—and explicitly leave open the problem of reducing the number of summands `n` over `ℚ` (Section 5).

**Outcome:** **Improved sharply for both `d = 3` and `d = 5` over every characteristic-zero field `F` (including `ℚ`):**

<p align="center">
  <img src="../../assets/becker_bounds.svg" alt="Sharp Diagonal Composition Bounds for d=3 and d=5" width="880" />
</p>

| Degree d | Theorem 3.2 bound (`arXiv:2611.11750`) | New bound over `ℚ` | Type | Smallest refuted `[r, s, n]` |
| :-: | :-: | :-: | :--- | :-: |
| `d = 3` | `n = 4` (`2²`) | **`n = 3`** | Rational (`ℚ(X, Y)`) | **`[2, 2, 3]`** (minimal nontrivial!) |
| `d = 5` | `n = 16` (`2⁴`) | **`n = 6`** | Polynomial (`ℚ[X, Y]`) | **`[2, 4, 6]`, `[3, 3, 6]`** (`rs ≥ 7`) |

---

## Proof Mechanism: Reduction to Universal Univariate Identities

Both bounds follow from a single reduction principle: if a univariate polynomial or rational identity represents an arbitrary indeterminate `N` (or `c · T` with `c ≠ 0`) as a sum of `n` `d`-th powers in `ℚ(N)` or `ℚ[T]`,
```text
N = ∑_{k=1}^n gₖ(N)^d,
```
then substituting `N = S_d(X) · S_d(Y)` where `S_d(X) = X₁^d + … + Xᵣ^d` and `S_d(Y) = Y₁^d + … + Yₛ^d` immediately produces a composition of size `[r, s, n]` for **all** `r, s ≥ 1` simultaneously.

---

## Proof 1: Degree `d = 3` — Size `[r, s, 3]` over `ℚ(X, Y)`

Set `p = N² + 3`, `q = N² - 3`, and `r = 36 N²`. We claim that in `ℤ[N]`,
```text
(p³ + qr)³ + (-p³ + pr)³ + (-qr)³ = N · (6 N p²)³.
```

### Step-by-Step Algebraic Verification
1. **Expand and cancel the leading cubes.** For any `A, B, C ∈ ℤ`,
   ```text
   (A + B)³ + (-A + C)³ + (-B)³
     = (A³ + 3A²B + 3AB² + B³) + (-A³ + 3A²C - 3AC² + C³) - B³
     = 3A²B + 3AB² + 3A²C - 3AC² + C³.
   ```
   Both `A³` and `B³` cancel identically.
2. **Factor out `p³ r`.** Substituting `A = p³`, `B = qr`, `C = pr` yields
   ```text
   LHS = 3p⁶qr + 3p³q²r² + 3p⁷r - 3p⁵r² + p³r³
       = p³ r · [ 3p³(p + q) + r(r - 3(p² - q²)) ].
   ```
3. **Evaluate the two auxiliary relations.** From `p = N² + 3` and `q = N² - 3`:
   - `p + q = 2 N²`,
   - `p² - q² = (p - q)(p + q) = 6 · (2 N²) = 12 N²`, so `3(p² - q²) = 36 N² = r`.
4. **Collapse the bracket.** The second term `r(r - 3(p² - q²))` vanishes identically, leaving
   ```text
   LHS = p³ · (36 N²) · (3 p³ · 2 N²) = 216 N⁴ p⁶ = N · (6 N p²)³.
   ```
5. **Conclude `[r, s, 3]` over `ℚ(X, Y)`.** Because `6 N p² = 6 N (N² + 3)² ≠ 0` in `ℚ[X, Y]` when `N = S₃(X) S₃(Y)`, dividing by `(6 N p²)³` yields
   ```text
   Z₁ = (p³ + qr) / (6 N p²),   Z₂ = (-p³ + pr) / (6 N p²),   Z₃ = -qr / (6 N p²),
   ```
   satisfying `Z₁³ + Z₂³ + Z₃³ = S₃(X) S₃(Y)`. At `r = s = 2`, this gives a `[2, 2, 3]` rational composition over `ℚ` (`n = 3 < 4 = r · s`), which is the smallest possible nontrivial counterexample since `r, s ≥ 2` forces `r · s ≥ 4`.

---

## Proof 2: Degree `d = 5` — Polynomial Size `[r, s, 6]` over `ℚ[X, Y]`

Consider the six integers (Choudhry's weighted multigrade parameters):
```text
(a, b, c) = (-225478523, -172632729, 112165576)
(d, e, f) = (-291996273,  277027261, 100192381)
```
and define the six linear polynomials in `ℤ[T]`:
```text
P₁(T) = T + a,     P₂(T) = T + b,     P₃(T) = 2T + 2c,
P₄(T) = -T - d,    P₅(T) = -T - e,    P₆(T) = -2T - 2f.
```

### Step-by-Step Algebraic Verification
1. **Use oddness and homogeneity of 5th powers.** Since `(-y)⁵ = -y⁵` and `(2y)⁵ = 32 y⁵`,
   ```text
   ∑_{j=1}^6 P_j(T)⁵
     = (T + a)⁵ + (T + b)⁵ + 32(T + c)⁵ - (T + d)⁵ - (T + e)⁵ - 32(T + f)⁵.
   ```
2. **Collect coefficients of `T^{5-k}` via the binomial theorem.** For each `k ∈ {0, 1, 2, 3, 4, 5}`, the coefficient of `T^{5-k}` is `C(5, k) · M_k`, where
   ```text
   M_k = a^k + b^k + 32 c^k - d^k - e^k - 32 f^k.
   ```
3. **Exact multigrade moment cancellation:**

   | Moment `k` | Binomial weight `C(5, k)` | Term | Exact value of `M_k` |
   | :-: | :-: | :-: | :--- |
   | `k = 0` | `1` | `T⁵` | `1 + 1 + 32 - 1 - 1 - 32 = 0` |
   | `k = 1` | `5` | `T⁴` | `0` |
   | `k = 2` | `10` | `T³` | `0` |
   | `k = 3` | `10` | `T²` | `0` |
   | `k = 4` | `5` | `T¹` | `M₄ = -7,845,902,436,265,008,312,865,287,458,124,000 ≠ 0` |
   | `k = 5` | `1` | `T⁰` | `0` |

4. **Collapse to a pure linear identity.** Every power `T⁵, T⁴, T³, T², T⁰` vanishes identically, leaving
   ```text
   (T + a)⁵ + (T + b)⁵ + (2T + 2c)⁵ + (-T - d)⁵ + (-T - e)⁵ + (-2T - 2f)⁵ = C₁ · T,
   ```
   where `C₁ = 5 M₄ = -39,229,512,181,325,041,564,326,437,290,620,000 ≠ 0`.
5. **Conclude `[r, s, 6]` over `ℚ[X, Y]`.** Setting `T = S₅(X) S₅(Y) / C₁ ∈ ℚ[X, Y]` gives six **polynomials** `Z_j(X, Y) = P_j(T) ∈ ℚ[X, Y]` satisfying `∑_{j=1}^6 Z_j⁵ = S₅(X) S₅(Y)`. This reduces Theorem 3.2's bound from `16` to `6` (a 62.5% reduction) and refutes Becker's conjecture over `ℚ` for every pair `(r, s)` with `r · s ≥ 7` (such as `[3, 3, 6]` and `[2, 4, 6]`).

---

## Files

- [`verify.py`](verify.py) — Exact symbolic polynomial verification in `ℤ[N]` and `ℤ[T]` plus concrete `[2, 2, 3]` and `[3, 3, 6]` rational checks.
- [`BeckerCompositions.lean`](BeckerCompositions.lean) — Pure Lean 4 formalization of `ryley_cube_identity`, `moments_cancel`, `C1_ne_zero`, and `choudhry_fifth_power_identity` over `ℤ` (zero Mathlib, zero `sorry`, axioms `[propext, Quot.sound]` only).
- [`paper.tex`](paper.tex) — Self-contained LaTeX note with full algebraic proofs.

## Reproduce

```bash
python3 verify.py
lean BeckerCompositions.lean
```
