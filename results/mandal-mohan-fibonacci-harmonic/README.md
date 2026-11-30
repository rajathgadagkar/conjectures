# Proof of Conjecture 1.19 of Mandal and Mohan (arXiv:2611.32519)

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)

**Source:** Sagar Mandal and Mohan, [*Integral Means of Fibonacci Numbers: Divisibility, Density, and Arithmetic Structure*](https://arxiv.org/abs/2611.32519) (`arXiv:2611.32519v1`, November 24, 2026).

**Conjecture 1.19:** *Let k ≥ 3. Then `n^k / (1/F₁^k + 1/F₂^k + … + 1/Fₙ^k) ∈ ℕ` if and only if `n ∈ {1, 2}`.*

**Outcome:** **Proved** (completely, for all `k ≥ 3` and all `n ≥ 1`).

![Combined 2-adic and 3-adic Valuation Proof of Conjecture 1.19](../../assets/fibonacci_valuations.svg)

## Key Idea

In `arXiv:2611.32519v1` (Theorem 1.18), the authors settled `k = 1, 2` using the 2-adic valuation of the reduced denominator `V_{n,k}` of `S_{n,k} = ∑_{i=1}^n 1/F_i^k = U_{n,k}/V_{n,k}`, and noted that the 2-adic lower bound alone stalls for `k ≥ 3` because `S_{n,k} < 2.3 < (3/2)³`.

Combining the **2-adic** and **3-adic** valuations resolves all `k ≥ 3` simultaneously:

1. **2-adic factor (`n ≥ 6`):** With `6 · 2^{h₂} ≤ n < 12 · 2^{h₂}`, `ν₂(V_{n,k}) = k(h₂ + 3)`, giving `2^{h₂ + 3} > (2/3)n`.
2. **3-adic factor (`n ≥ 4`):** With `4 · 3^{h₃} ≤ n < 12 · 3^{h₃}`, at most two indices (`R = 4 · 3^{h₃}` and `2R = 8 · 3^{h₃}`) maximize `ν₃(F_i) = h₃ + 1`. When both occur, `F_{2R} = F_R L_R` with `R ≡ 4 (mod 8)`, so `L_R ≡ L₄ = 7 ≡ 1 (mod 3)` and `L_R^k + 1 ≡ 2 ≢ 0 (mod 3)` — **never cancelling mod 3**. Hence `ν₃(V_{n,k}) = k(h₃ + 1)`, giving `3^{h₃ + 1} > n/4`.
3. **Product bound (`n ≥ 6`):** Multiplying coprime prime powers gives `V_{n,k} ≥ (2^{h₂+3} · 3^{h₃+1})^k > (n²/6)^k ≥ n^k`, hence `U_{n,k} = S_{n,k} V_{n,k} > 2n^k > n^k`, so `U_{n,k} ∤ n^k`.
4. **Small cases (`n = 3, 4, 5`):** For `n = 4, 5`, `U_{n,k} > n^k` directly; for `n = 3`, `2^{k+1} + 1 = 3^a` with `k ≥ 3` forces `16 ∣ 3^a - 1 ⇒ 4 ∣ a ⇒ a = 2b`, yielding `2^{k+1} = (3^b - 1)(3^b + 1)` with both factors `≥ 8`, impossible since they differ by `2`.

## Files

- [`verify.py`](verify.py) — Standalone zero-dependency Python 3 verifier.
- [`MandalMohanHarmonic.lean`](MandalMohanHarmonic.lean) — Pure Lean 4 formalization (zero Mathlib, zero `sorry`, standard axioms only).
- [`paper.tex`](paper.tex) — Self-contained LaTeX proof note.

## Reproduce

```bash
python3 verify.py
lean MandalMohanHarmonic.lean
```
