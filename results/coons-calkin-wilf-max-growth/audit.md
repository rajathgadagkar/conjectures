# Formal Verification Audit: Calkin–Wilf Open Problem CW2 & Limit-Inferior Monotonicity

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Source Preprint:** Michael Coons, [*The Calkin–Wilf problems on $\ell$-ary partition functions*](https://arxiv.org/abs/2611.08109) (`arXiv:2611.08109v1`, November 5, 2026), Sections 1 and 3.

---

## 1. Statement Fidelity

| Open Problem in `arXiv:2611.08109v1` | Formalized Statement (`CalkinWilfMaxGrowth.lean`) | Verdict |
|---|---|---|
| **CW2 (Section 1 & Section 3):** Is $k = \ell^2 - 1$ the first time we get linear maximum growth for $b_{k,\ell}(n)$? | `b_linear_at_l2_minus_1` proves $b_{\ell^2-1,\ell}(n) = n/\ell + 1$; `upper_bound_b` and `exact_max_attained` prove $\max_{n < \ell^{m+1}} b_{\ell^2-2,\ell}(n) = A_\ell(m)$; `cw2_resolved` proves $(\ell+1)^m b_{k,\ell}(n) \le 2(\ell^2+\ell-1)^m$ with $\ell^2+\ell-1 < \ell(\ell+1)$ for all $\ell \ge 2$, $k \le \ell^2 - 2$, $n < \ell^{m+1}$. | **Resolved Affirmatively (All $\ell \ge 2$)** |
| **Section 3 Question (Limit Inferiors):** Does $\liminf_{n\to\infty} \frac{\log b_{k,\ell}(n)}{\log n} < \liminf_{n\to\infty} \frac{\log b_{k+1,\ell}(n)}{\log n}$ hold for all $k \ge \ell - 1$? | `b_liminf_one` proves $b_{k,\ell}(\ell^m - 1) = 1$ for all $\ell \ge 2$, all $\ell - 1 \le k \le 2\ell - 2$, and all $m \ge 0$, forcing $\liminf = 0$ on the entire plateau $[\ell - 1, 2\ell - 2]$. | **Refuted (All $\ell \ge 2$)** |

---

## 2. Lean 4 Axiom Audit (`CalkinWilfMaxGrowth.lean`)

- **Toolchain:** Pure Lean 4 core (`v4.36.0`), zero Mathlib, zero external imports.
- **Forbidden constructs check:** `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`.
- **Printed axioms (`#print axioms`):**

| Theorem | Axioms |
|---|---|
| `CalkinWilfMaxGrowth.b_mono_k` | `[propext, Classical.choice, Quot.sound]` |
| `CalkinWilfMaxGrowth.b_linear_at_l2_minus_1` | `[propext, Classical.choice, Quot.sound]` |
| `CalkinWilfMaxGrowth.upper_bound_b` | `[propext, Classical.choice, Quot.sound]` |
| `CalkinWilfMaxGrowth.exact_max_attained` | `[propext, Classical.choice, Quot.sound]` |
| `CalkinWilfMaxGrowth.A_exp_bound` | `[propext, Classical.choice, Quot.sound]` |
| `CalkinWilfMaxGrowth.cw2_resolved` | `[propext, Classical.choice, Quot.sound]` |
| `CalkinWilfMaxGrowth.b_liminf_one` | `[propext, Classical.choice, Quot.sound]` |

All theorems depend solely on Lean's standard core axioms.

---

## 3. Standalone Python Verification (`verify.py`)

Executed with Python 3.9+ standard library only (`python3 verify.py`):
1. **Recurrence vs. Generating Function:** Verified exact agreement between the Mahler recurrence and direct polynomial product expansion across $\ell \in \{2, 3, 4\}$ and $k \in \{\ell-1, \ell, 2\ell-2, \ell^2-2, \ell^2-1\}$.
2. **Block-Constancy & Transition Laws:** Verified exact block constancy on $\{\ell q, \dots, \ell q + \ell - 2\}$ and all five transition identities for $\ell = 2, \dots, 7$.
3. **Exact Finite-Interval Maxima:** Verified $\max_{n < \ell^{m+1}} b_{\ell^2-2,\ell}(n) = A_\ell(m) = b_{\ell^2-2,\ell}(\ell q_m)$ exhaustively for $(\ell, m_{\max}) \in \{(2,11), (3,7), (4,5), (5,4), (6,3)\}$.
4. **Algebraic Certificate & Exponential Bound:** Verified $(\ell^2+\ell-1)^2 - (\ell-1)(\ell+1)(\ell^2+2\ell) = 1$ and $(\ell+1)^m A_\ell(m) \le 2(\ell^2+\ell-1)^m$ for $\ell = 2, \dots, 50$ and $m = 0, \dots, 25$.
5. **Linear Threshold:** Verified $b_{\ell^2-1,\ell}(n) = \lfloor n/\ell \rfloor + 1$ for $\ell = 2, \dots, 7$.
6. **Liminf Plateau & Sharp Jump:** Verified $b_{k,\ell}(\ell^m - 1) = 1$ for all $\ell - 1 \le k \le 2\ell - 2$ and $b_{2\ell-1,\ell}(\ell^{m+1}-1) = 2^m$ for $\ell = 2, \dots, 7$.

---

## 4. Artifacts

- [README.md](README.md) — Overview and visual summary
- [proof.md](proof.md) — Complete self-contained mathematical proof
- [paper.pdf](paper.pdf) ([paper.tex](paper.tex)) — Typeset LaTeX manuscript
- [CalkinWilfMaxGrowth.lean](CalkinWilfMaxGrowth.lean) — Pure Lean 4 core formalization
- [verify.py](verify.py) — Standalone Python 3.9+ verifier
- [Diagram](../../assets/calkin_wilf_max_growth.svg) — Exact growth exponent & alternating-digit maximizer chart
