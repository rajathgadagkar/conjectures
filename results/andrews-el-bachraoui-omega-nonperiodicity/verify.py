#!/usr/bin/env python3
"""
Standalone zero-dependency Python 3 verifier for Result #28:
Unconditional resolution of Andrews--El Bachraoui Conjecture 1
(arXiv:2612.08279v1, Section 6): for every integer m >= 2 (in particular
every odd prime p), the coefficients of q*omega(q) are not eventually
periodic modulo m.
"""

import math


def chi4(d: int) -> int:
    assert d % 2 == 1
    return 1 if d % 4 == 1 else -1


def compute_q_omega(Nmax: int) -> list[int]:
    """Compute coefficients [q^0 .. q^Nmax] of q*omega(q) from raw definition."""
    w = [0] * (Nmax + 1)
    n = 0
    while True:
        start = 2 * n * n + 2 * n + 1
        if start > Nmax:
            break
        term = [0] * (Nmax + 1)
        term[start] = 1
        for j in range(n + 1):
            d = 2 * j + 1
            for _ in range(2):
                for k in range(d, Nmax + 1):
                    term[k] += term[k - d]
        for k in range(Nmax + 1):
            w[k] += term[k]
        n += 1
    return w


def compute_euler_q2(Nmax: int) -> list[int]:
    """Compute (q^2; q^2)_inf = sum_{j in Z} (-1)^j q^{j(3j-1)} up to q^Nmax."""
    e2 = [0] * (Nmax + 1)
    j = 0
    while True:
        e_pos = j * (3 * j - 1)
        e_neg = (-j) * (-3 * j - 1)
        if e_pos > Nmax and e_neg > Nmax:
            break
        s = 1 if j % 2 == 0 else -1
        if e_pos <= Nmax:
            e2[e_pos] += s
        if j > 0 and e_neg <= Nmax:
            e2[e_neg] += s
        j += 1
    return e2


def poly_mul_trunc(a: list[int], b: list[int], Nmax: int) -> list[int]:
    out = [0] * (Nmax + 1)
    for i in range(Nmax + 1):
        ai = a[i]
        if ai:
            for j in range(Nmax + 1 - i):
                out[i + j] += ai * b[j]
    return out


def compute_watson_rhs(Nmax: int) -> list[int]:
    """Compute sum_{n>=0} (-1)^n q^{3n^2+3n+1} (1 + q^{2n+1}) / (1 - q^{2n+1})."""
    rhs = [0] * (Nmax + 1)
    n = 0
    while True:
        e0 = 3 * n * n + 3 * n + 1
        if e0 > Nmax:
            break
        d = 2 * n + 1
        s = 1 if n % 2 == 0 else -1
        rhs[e0] += s
        e = e0 + d
        while e <= Nmax:
            rhs[e] += 2 * s
            e += d
        n += 1
    return rhs


def c_divisor(M: int) -> int:
    """Exact divisor-sum formula for c(M) = [q^M]((q^2; q^2)_inf * q*omega(q))."""
    val = 4 * M - 1
    s = 0
    d = 1
    while 3 * d * d <= val:
        if val % d == 0:
            if 3 * d * d == val:
                s += chi4(d)
            else:
                s += 2 * chi4(d)
        d += 2
    return s


def c_cancel(N: int) -> int:
    """Exact cancellation formula for c((3N^2+1)/4) when N is odd and 3 ∤ N."""
    assert N % 2 == 1 and N % 3 != 0
    N2 = N * N
    s = chi4(N)
    for u in range(N // 3 + 1, N):
        if N2 % u == 0:
            s += 2 * chi4(u)
    return s


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def find_minimal_pair(q1: int, q2: int, max_sum: int = 50):
    """Find (a, b, x0, y0) minimizing |x| + |y| with 1/3 < q1^x * q2^y < 1."""
    for s in range(2, max_sum + 1):
        for a in range(1, s):
            b = s - a
            if q2**b < 3 * (q1**a) and q1**a < q2**b:
                return (a, b, a, -b)
            if q1**a < 3 * (q2**b) and q2**b < q1**a:
                return (a, b, -a, b)
    raise RuntimeError(f"No minimal pair found up to sum {max_sum} for ({q1}, {q2})")


def count_strip_solutions(q1: int, q2: int, a: int, b: int) -> list[tuple[int, int]]:
    sols = []
    for x in range(-a, a + 1):
        for y in range(-b, b + 1):
            num = (q1 ** max(x, 0)) * (q2 ** max(y, 0))
            den = (q1 ** max(-x, 0)) * (q2 ** max(-y, 0))
            if den < 3 * num and num < den:
                sols.append((x, y))
    return sols


def main() -> None:
    print("=== Result #28 Verification: Andrews--El Bachraoui Conjecture 1 ===")

    # 1. Watson's identity and divisor-sum characterization up to M = 500
    Nmax = 500
    w = compute_q_omega(Nmax)
    e2 = compute_euler_q2(Nmax)
    prod = poly_mul_trunc(w, e2, Nmax)
    rhs = compute_watson_rhs(Nmax)

    assert w[:15] == [0, 1, 2, 3, 4, 6, 8, 10, 14, 18, 22, 29, 36, 44, 56], "Initial q*omega(q) mismatch"
    assert prod == rhs, "Watson identity mismatch!"
    for M in range(1, Nmax + 1):
        assert prod[M] == c_divisor(M), f"Divisor formula mismatch at M={M}"
    print(f"[PASS] 1. Watson identity & exact divisor-sum formula verified for all M = 1..{Nmax}.")

    # 2. Parity characterization for p = 2
    mk_set = {3 * k * k + 3 * k + 1 for k in range(30) if 3 * k * k + 3 * k + 1 <= Nmax}
    for M in range(1, Nmax + 1):
        assert (prod[M] % 2 == 1) == (M in mk_set), f"Parity mismatch at M={M}"
    print(f"[PASS] 2. Parity characterization (c(M) odd iff M = 3k^2+3k+1) verified for M = 1..{Nmax}.")

    # 3. Exact cancellation formula for all odd N <= 400 with 3 ∤ N
    checked_N = 0
    for N in range(1, 401, 2):
        if N % 3 == 0:
            continue
        M = (3 * N * N + 1) // 4
        assert c_divisor(M) == c_cancel(N), f"Cancellation mismatch at N={N}"
        checked_N += 1
    print(f"[PASS] 3. Exact cancellation formula verified for all {checked_N} odd N <= 400 with 3 ∤ N.")

    # 4. Telescoping periodicity check on synthetic eventually-periodic series mod p
    for p, T, D in [(3, 2, 3), (3, 3, 4), (5, 2, 3), (5, 3, 4), (7, 2, 3)]:
        Kmax = 2 * p * T + (D // 2) + 3
        Mmax = 3 * Kmax * Kmax + 3 * Kmax + 1
        # Deterministic polynomial P(q) of degree D with p_0 = 0
        P = [0] + [(i * i + 2 * i + 1) % p for i in range(1, D + 1)]
        e2_big = compute_euler_q2(Mmax)
        PE = [0] * (Mmax + 1)
        for j in range(Mmax + 1):
            ej = e2_big[j]
            if ej:
                for i in range(D + 1):
                    if j + i <= Mmax:
                        PE[j + i] = (PE[j + i] + ej * P[i]) % p
        # Reconstruct c_synth(m) from c_synth(m) - c_synth(m - T) = PE[m] (mod p)
        c_synth = [0] * (Mmax + 1)
        for m in range(1, Mmax + 1):
            c_synth[m] = ((c_synth[m - T] if m >= T else 0) + PE[m]) % p
        for k in range(D // 2 + 1, Kmax - 2 * p * T + 1):
            Mk = 3 * k * k + 3 * k + 1
            Mk_shift = 3 * (k + 2 * p * T) ** 2 + 3 * (k + 2 * p * T) + 1
            assert c_synth[Mk] == c_synth[Mk_shift], (
                f"Telescoping periodicity failed for p={p}, T={T}, D={D}, k={k}"
            )
    print("[PASS] 4. Telescoping periodicity c(M_{k+2pT}) ≡ c(M_k) (mod p) verified on synthetic periodic models.")

    # 5. Concrete minimal-pair witnesses matching Table 1 of paper.tex
    # Each tuple: (p, T, Q=4pT, q1, q2, a, b, x0, y0, N2)
    table1_rows = [
        (3, 1, 12, 13, 37, 1, 1, 1, -1, 481),
        (3, 2, 24, 73, 97, 1, 1, 1, -1, 7081),
        (5, 1, 20, 41, 61, 1, 1, 1, -1, 2501),
        (5, 2, 40, 41, 241, 3, 2, -3, 2, 4003000601),
        (7, 1, 28, 29, 113, 3, 2, -3, 2, 311423141),
        (11, 1, 44, 89, 353, 4, 3, -4, 3, 2759841511795457),
    ]
    for p, T, Q, q1, q2, exp_a, exp_b, exp_x0, exp_y0, exp_N2 in table1_rows:
        assert Q == 4 * p * T
        assert is_prime(q1) and is_prime(q2) and q1 > 3 and q2 > 3
        assert q1 % Q == 1 and q2 % Q == 1
        a, b, x0, y0 = find_minimal_pair(q1, q2)
        assert (a, b, x0, y0) == (exp_a, exp_b, exp_x0, exp_y0), (
            f"Table 1 mismatch for (p={p}, T={T}): got {(a, b, x0, y0)}"
        )
        sols = count_strip_solutions(q1, q2, a, b)
        assert sols == [(x0, y0)], f"Uniqueness failed for ({q1}, {q2}): {sols}"
        N1 = q1
        N2 = (q1**a) * (q2**b)
        assert N2 == exp_N2
        assert N1 % Q == 1 and N2 % Q == 1
        # Verify c(M_{k1}) = 1 directly via c_divisor
        M1 = (3 * N1 * N1 + 1) // 4
        assert c_divisor(M1) == 1
        # Verify c(M_{k2}) = 3 directly via c_divisor when N2 <= 10000, and via
        # exact factorization check (unique strip divisor) for all rows
        if N2 <= 10000:
            M2 = (3 * N2 * N2 + 1) // 4
            assert c_divisor(M2) == 3, f"c_divisor(M2) != 3 for N2={N2}"
        # Also verify via all divisors of N2^2 = q1^{2a} q2^{2b}
        div_count = 0
        for i in range(2 * a + 1):
            for j in range(2 * b + 1):
                u = (q1**i) * (q2**j)
                if N2 < 3 * u and u < N2:
                    div_count += 1
        assert 1 + 2 * div_count == 3
    print(f"[PASS] 5. All {len(table1_rows)} Table 1 minimal-pair witnesses verified (c(M_k1) = 1 vs c(M_k2) = 3).")

    # Extra non-(1,1) deep minimal pair check: (q1, q2) = (13, 157) -> (a, b) = (2, 1)
    # and (5, 193) -> let's test several pairs with a+b >= 3
    for q1, q2 in [(5, 13), (5, 17), (5, 29), (13, 109), (17, 113)]:
        a, b, x0, y0 = find_minimal_pair(q1, q2)
        sols = count_strip_solutions(q1, q2, a, b)
        assert sols == [(x0, y0)]
        N2 = (q1**a) * (q2**b)
        if N2 <= 20000:
            assert c_divisor((3 * N2 * N2 + 1) // 4) == 3
    print("[PASS] 6. Additional minimal-pair uniqueness and c(M_k2) = 3 checks passed.")
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
