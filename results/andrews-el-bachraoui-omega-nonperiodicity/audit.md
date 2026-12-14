# Audit: Result #28 — Andrews–El Bachraoui Conjecture 1 (Nonperiodicity of $q\omega(q)$ Modulo Every $m \ge 2$)

## 1. Statement Fidelity Audit

- **Source Preprint:** George E. Andrews and Mohamed El Bachraoui, *Periodicity of two-color partitions and their limits*, `arXiv:2612.08279v1` (`[math.NT]`, December 4, 2026), Section 6, Conjecture 1.
- **Exact Statement in Source:** *"Conjecture 1. For every odd prime $p$, the coefficients of $q\omega(q)$ are not eventually periodic modulo $p$."* (Following Section 5, Corollary 3, which proves nonperiodicity modulo $2$.)
- **Definition Check:** $\omega(q) = \sum_{n=0}^{\infty} q^{2n^2 + 2n} / (q; q^2)_{n+1}^2$ is Watson's third-order mock theta function, with $q\omega(q) = q + 2q^2 + 3q^3 + 4q^4 + 6q^5 + 8q^6 + 10q^7 + \cdots$. Eventual periodicity modulo $m$ means $a(n + T) \equiv a(n) \pmod m$ for all $n \ge N_0$ for some $T \ge 1, N_0 \ge 1$.
- **Resolution Scope:** Proved unconditionally for **every integer $m \ge 2$** (reducing to $p \mid m$ prime, resolving Conjecture 1 for all odd primes $p$ and recovering Corollary 3 for $p = 2$ within the same pentagonal-gap framework).

## 2. Lean 4 Kernel & Axiom Audit

- **File:** `MockThetaOmegaNonperiodicity.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0` (zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`).
- **Command:** `/opt/homebrew/bin/lean results/andrews-el-bachraoui-omega-nonperiodicity/MockThetaOmegaNonperiodicity.lean`
- **Axioms verified via `#print axioms`:** Only standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`):
  - `watson_exp_to_divisor`, `divisor_to_watson_exp` (exact bijection between Watson's Appell–Lerch exponents and divisors $d \mid (4M-1)$ with $3d^2 \le 4M-1$)
  - `cDiv_eq_cCancel`, `cCancel_prime_eq_one` (exact cancellation at $M_k = 3k^2+3k+1$ for all odd $N = 2k+1$ with $3 \nmid N$, and $c(M_k) = 1$ for primes $q > 3, q \equiv 1 \pmod 4$)
  - `pentExp_lt_Mval_of_le`, `pentExp_gt_Mval_of_gt` (zero-boundary pentagonal cutoff around $M_k$)
  - `pentExp_shift_mod`, `Mval_shift_mod`, `symSum_shift_mod` ($2T$-periodicity of weights and exact telescoping shift $S(k + 2pT) \equiv S(k) \pmod p$)
  - `minimal_pair_unique` ($a, b \ge 1$ and uniqueness of the $L^1$-minimal pair $(x_0, y_0)$ in $[-a, a] \times [-b, b]$)
  - `one_ne_three_mod_odd`, `Mval_add_T_not_Mval` (final odd-prime and $p = 2$ contradictions)
- **Paper-Only Steps (Transparently Scoped):** Watson's classical Appell–Lerch identity for $(q^2; q^2)_\infty \omega(q)$ (Watson 1936, pp. 64–66), Euler's pentagonal number theorem, the reduction from eventual periodicity to the difference equation and its assembly into Theorem 1, elementary cyclotomic existence of infinitely many primes $q \equiv 1 \pmod Q$, and the pigeonhole nonemptiness of $\mathcal{S} = \{(x, y) \in \mathbb{Z}^2 : 1/3 < q_1^x q_2^y < 1\}$ are proved on paper in `proof.md` / `paper.tex` and independently checked in `verify.py`.

## 3. Independent Python 3 Verification Audit

- **File:** `verify.py` (Python 3 standard library only).
- **Checks Executed and Passed:**
  1. Raw $q$-series expansion of $q\omega(q)$ and $(q^2; q^2)_\infty$, verifying Watson's identity and the exact divisor-sum formula `c_divisor(M)` for all $M = 1, \dots, 500$.
  2. Exact parity characterization ($c(M)$ odd $\iff M = 3k^2 + 3k + 1$) for all $M = 1, \dots, 500$.
  3. Exact cancellation identity `c_divisor((3N^2+1)/4) == c_cancel(N)` for all $133$ odd integers $N \le 400$ with $3 \nmid N$.
  4. Telescoping periodicity `c_synth(M_{k+2pT}) == c_synth(M_k) (mod p)` on synthetic eventually-periodic models across $(p, T, D) \in \{(3,2,3),(3,3,4),(5,2,3),(5,3,4),(7,2,3)\}$.
  5. Explicit assertions for all $6$ rows of Table 1 in `paper.tex`, verifying primality, $q_1 \equiv q_2 \equiv 1 \pmod{4pT}$, exact $L^1$-minimality and uniqueness of $(x_0, y_0)$ in $[-a, a] \times [-b, b]$, $c(M_{k_1}) = 1$, and $c(M_{k_2}) = 3$.
  6. Additional non-$(1,1)$ minimal-pair checks confirming `c_divisor((3N_2^2+1)/4) == 3`.
