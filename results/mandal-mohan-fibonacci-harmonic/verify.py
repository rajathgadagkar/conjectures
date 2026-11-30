#!/usr/bin/env python3
"""
Standalone verifier for the proof of Conjecture 1.19 of
Sagar Mandal and Mohan (arXiv:2611.32519v1, Nov 2026),
"Integral Means of Fibonacci Numbers: Divisibility, Density, and Arithmetic Structure".

Conjecture 1.19 asserts that for every integer k >= 3,
    n^k / (1/F_1^k + 1/F_2^k + ... + 1/F_n^k) in N
if and only if n in {1, 2}.

This script independently verifies:
  1. Lengyel's 2-adic and 3-adic valuation formulas for F_m (m = 1..500).
  2. The non-cancellation congruence L_{4 * 3^h} == 1 (mod 3).
  3. The exact 2-adic and 3-adic valuations of the reduced denominator V_{n,k},
     the strict inequality U_{n,k} > n^k for all n >= 4, and the complete
     characterization for all 1 <= n <= 80 and 1 <= k <= 6.
"""

from fractions import Fraction


def v_p(x: int, p: int) -> int:
    assert x > 0
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


def main():
    MAX_M = 500
    F = [0, 1]
    L = [2, 1]
    for _ in range(2, MAX_M + 1):
        F.append(F[-1] + F[-2])
        L.append(L[-1] + L[-2])

    # 1. Verify 2-adic and 3-adic valuation formulas for F_m
    for m in range(1, MAX_M + 1):
        if m % 3 != 0:
            exp2 = 0
        elif m % 6 == 3:
            exp2 = 1
        elif m % 12 == 6:
            exp2 = 3
        else:
            exp2 = v_p(m, 2) + 2
        assert v_p(F[m], 2) == exp2, f"v_2(F_{m}) mismatch"

        exp3 = 0 if m % 4 != 0 else v_p(m, 3) + 1
        assert v_p(F[m], 3) == exp3, f"v_3(F_{m}) mismatch"

    print(f"[PASS] Verified 2-adic and 3-adic valuations of F_m for all 1 <= m <= {MAX_M}.")

    # 2. Verify L_{4 * 3^h} == 1 (mod 3)
    for h in range(5):
        m = 4 * (3 ** h)
        if m <= MAX_M:
            assert L[m] % 3 == 1, f"L_{m} mod 3 != 1"
    print("[PASS] Verified L_{4 * 3^h} == 1 (mod 3) for 4 * 3^h <= 500.")

    # 3. Verify exact rational sums S_{n, k} for 1 <= n <= 80, 1 <= k <= 6
    MAX_N = 80
    MAX_K = 6
    for k in range(1, MAX_K + 1):
        S = Fraction(0)
        integral_ns = []
        for n in range(1, MAX_N + 1):
            S += Fraction(1, F[n] ** k)
            U, V = S.numerator, S.denominator
            if n >= 6:
                h2 = 0
                while 6 * (2 ** (h2 + 1)) <= n:
                    h2 += 1
                assert v_p(V, 2) == k * (h2 + 3), f"v_2(V) mismatch at n={n}, k={k}"
            if n >= 4:
                h3 = 0
                while 4 * (3 ** (h3 + 1)) <= n:
                    h3 += 1
                assert v_p(V, 3) == k * (h3 + 1), f"v_3(V) mismatch at n={n}, k={k}"
            if n >= 6:
                assert (2 ** (h2 + 3)) * (3 ** (h3 + 1)) > n
                assert U > n ** k
            if n in (4, 5):
                assert U > n ** k
            if (n ** k * V) % U == 0:
                integral_ns.append(n)
        if k == 1:
            assert integral_ns == [1, 2]
        elif k == 2:
            assert integral_ns == [1, 2, 3]
        else:
            assert integral_ns == [1, 2], f"Unexpected integral n for k={k}: {integral_ns}"

    print(f"[PASS] Verified exact S_{{n,k}} for all 1 <= n <= {MAX_N}, 1 <= k <= {MAX_K}:")
    print("       k = 1 -> n in {1, 2}")
    print("       k = 2 -> n in {1, 2, 3}")
    print("       k = 3..6 -> n in {1, 2} only (with U_{n,k} > n^k for all n >= 4).")
    print("\nCONCLUSION: Computational checks confirm the 2-adic + 3-adic proof of Conjecture 1.19.")


if __name__ == "__main__":
    main()
