# Verification & Audit Report — Result #24

**Problem:** Conjecture 6.12 and Question 1 ($k = 3$) of Bipul Kumar Sarmah and Gitartha Kalita, *Higher 2-adic Congruences for the parity bias of missing integers in overpartitions*, `arXiv:2612.14686v1` (`[math.NT]`, 09 Dec 2026).

**Author:** Rajath Gadagkar

---

## 1. Statement Fidelity Audit

- **Definition of $c(N)$:** Matches Eq. (6.2) and Section 6.2 of `arXiv:2612.14686v1` verbatim:
  $$c(N) = \sum_{k=1}^{\lfloor \sqrt{N-1} \rfloor} (-1)^k d(N - k^2),$$
  with upper limit $k^2 < N$ (strictly excluding $k^2 = N$ when $N$ is a square, i.e., $n$ even).
- **Conjecture 6.12:** Checked verbatim against `arXiv:2612.14686v1`: for all $n \ge 2$, $c(2^n) \equiv 0, 1, 2, 1 \pmod 4$ for $n \equiv 0, 1, 2, 3 \pmod 4$, respectively.
- **Definition of $\overline{\mathcal{M}}(n)$ and Question 1 ($k = 3$):** Checked verbatim against Section 1 and Section 6 of `arXiv:2612.14686v1`: $\sum_{n \ge 0} \overline{\mathcal{M}}(n) q^n = (-3q; q)_\infty / (-q; q)_\infty$, and Question 1 asks for $\overline{\mathcal{M}}(2^{n+2^k}) \equiv \overline{\mathcal{M}}(2^n) \pmod{2^{2+k}}$ for $k \ge 3$; at $k = 3$ this is $\overline{\mathcal{M}}(2^{n+8}) \equiv \overline{\mathcal{M}}(2^n) \pmod{32}$ for all $n \ge 2$.

---

## 2. Lean 4 Kernel & Axiom Audit

- **File:** `OverpartitionMissingCongruence.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0` (pure Lean 4 core, zero external dependencies / no Mathlib).
- **Command:** `lean OverpartitionMissingCongruence.lean`
- **Result:** Exit code `0`, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`.
- **Axiom Output (`#print axioms`):**
  - `sum_two_squares_pow2_even`: `[propext, Classical.choice, Quot.sound]`
  - `sum_two_squares_pow2_odd`: `[propext, Classical.choice, Quot.sound]`
  - `no_sq_plus_two_sq_pow2`: `[propext, Classical.choice, Quot.sound]`
  - `oddPart_is_square_iff`: `[propext, Classical.choice, Quot.sound]`
  - `tToKUW_mem`, `kuwToT_mem`: `[propext, Classical.choice, Quot.sound]`
  - `phiToA_mem`, `phiFromA_mem`: `[propext, Classical.choice, Quot.sound]`
  - `phiBlt_from_Bgt_mem`, `phiBlt_from_Blt_mem`: `[propext, Classical.choice, Quot.sound]`
  - `beq_pow2_unique`, `beq_one_empty`: `[propext, Classical.choice, Quot.sound]`
  - `conjecture_6_12_recurrence`: `[propext, Quot.sound]`
  - `mod32_periodicity`: `[propext, Quot.sound]`

All 14 formalized theorems depend exclusively on standard Lean 4 core axioms.

---

## 3. Independent Python 3 Verification Audit

- **File:** `verify.py` (standalone, zero external dependencies).
- **Command:** `python3 verify.py`
- **Result:** Exit code `0`, all 5 test suites passed:
  1. **Divisor identity & parity characterization (`1 ≤ m ≤ 2000`):** Verified $d(4m) = d(m) + 2\,d(\mathrm{odd}(m))$ and $d(\mathrm{odd}(m)) \equiv 1 \pmod 2 \iff m = y^2 \text{ or } m = 2y^2$.
  2. **Diophantine descent counts (`0 ≤ m ≤ 17`):** Verified $\#\{(j,y) \in \mathbb{Z}_{>0}^2 : j^2 + y^2 = 2^m\} = \mathbf{1}_{m \text{ odd}}$ and $\#\{(j,y) \in \mathbb{Z}_{>0}^2 : j^2 + 2y^2 = 2^m\} = 0$.
  3. **Universal bijection $\Phi$ & exact integer identity (`1 ≤ M ≤ 300`, 7,244 triples):** Verified exact invertibility of $T_M \leftrightarrow \mathrm{KUW}_M$ and $\Phi : B_{>}(M) \xrightarrow{\sim} A(M) \sqcup B_{<}(M)$ and the exact integer identity $S_{\mathrm{odd}}(M) = \mathbf{1}_{M = s^2} \cdot s + |B_{\mathrm{eq}}(M)| + 2|B_{>}(M)|$ for every $1 \le M \le 300$.
  4. **Direct evaluation of $c(2^n) \pmod 4$ and recurrence (`2 ≤ n ≤ 20`):** Verified $s_{\mathrm{odd}}(n) \equiv 2 \pmod 4$, the exact $s_{\mathrm{even}}(n) \pmod 4$ recurrence, and $c(2^n) \equiv 0, 1, 2, 1 \pmod 4$ for $n \equiv 0, 1, 2, 3 \pmod 4$.
  5. **Direct generating function check of $\overline{\mathcal{M}}(2^n) \pmod{32}$ (`2 ≤ n ≤ 13`):** Computed $(-3q; q)_\infty / (-q; q)_\infty \pmod{32}$ up to $q^{8192}$ and verified the exact period-8 cycle `30, 8, 6, 0, 14, 24, 22, 16, 30, 8, 6, 0`.
