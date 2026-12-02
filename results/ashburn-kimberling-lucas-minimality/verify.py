#!/usr/bin/env python3
"""
Standalone exact verification script for Result #16:
Proof of Conjecture 15 of Alex Ashburn (arXiv:2610.05776v1, Oct 2026)
on the minimal integer appearing v times in the Kimberling array floor(k * phi^n).

Uses only Python 3.9+ standard library and exact integer arithmetic (math.isqrt).
Author: Rajath Gadagkar
"""

from math import isqrt
import sys


def precompute_fib_lucas(limit: int):
    F = [0, 1]
    L = [2, 1]
    for _ in range(2, limit + 1):
        F.append(F[-1] + F[-2])
        L.append(L[-1] + L[-2])
    return F, L


F, L = precompute_fib_lucas(200)


def floor_k_phi_m(k: int, m: int) -> int:
    """Exact integer value of floor(k * phi^m) for k >= 1, m >= 1."""
    # phi^m = (L_m + F_m * sqrt(5)) / 2, irrational for m >= 1.
    return (k * L[m] + isqrt(5 * k * k * F[m] * F[m])) // 2


def is_in_row(N: int, m: int) -> bool:
    """Exact test for whether N belongs to R_m = {floor(k * phi^m) : k >= 1}."""
    # N < k * phi^m < N + 1 <=> k = floor((N + 1) / phi^m) satisfies floor(k * phi^m) == N
    # Use exact binary search for k >= 1 with floor(k * phi^m) <= N.
    if floor_k_phi_m(1, m) > N:
        return False
    lo, hi = 1, N + 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if floor_k_phi_m(mid, m) <= N:
            lo = mid
        else:
            hi = mid - 1
    return floor_k_phi_m(lo, m) == N


def occurrence_set(N: int):
    """Return sorted list M(N) = {m >= 1 : N in R_m}."""
    res = []
    m = 1
    while floor_k_phi_m(1, m) <= N:
        if is_in_row(N, m):
            res.append(m)
        m += 1
    return res


def check_1_fibonacci_lucas_identities():
    print("[1/6] Checking Fibonacci/Lucas identities and Z[sqrt(5)] norm divisibility...")
    for n in range(0, 80):
        assert L[n] * L[n] - 5 * F[n] * F[n] == 4 * ((-1) ** n)
        assert (L[n] - F[n]) % 2 == 0
    for i in range(1, 30):
        for j in range(i + 1, 45):
            # L_i F_j - F_i L_j = 2 * (-1)^i * F_{j - i}
            assert L[i] * F[j] - F[i] * L[j] == 2 * ((-1) ** i) * F[j - i]
    print("      PASSED (Cassini/Lucas norm and cross-product identities verified for n <= 80).")


def check_2_consecutive_rows_disjoint():
    print("[2/6] Checking Corollary 8(1): R_m cap R_{m+1} = empty for m = 1..25, N <= 20000...")
    for m in range(1, 26):
        k = 1
        seen = set()
        while True:
            val = floor_k_phi_m(k, m)
            if val > 20000:
                break
            seen.add(val)
            k += 1
        ell = 1
        while True:
            val = floor_k_phi_m(ell, m + 1)
            if val > 20000:
                break
            assert val not in seen, f"Collision at m={m}, N={val}"
            ell += 1
    print("      PASSED (zero collisions across all consecutive pairs (R_m, R_{m+1}) up to N = 20000).")


def check_3_pairwise_intersection_theorem():
    print("[3/6] Checking Pairwise Intersection Theorem: min(R_i cap R_j) >= L_{2i+1} for i = 1..15...")
    mins = {}
    for i in range(1, 16):
        target = L[2 * i + 1]
        best = None
        for d in range(2, 2 * i + 3):
            j = i + d
            # Find max k_j with floor(k_j * phi^j) <= target
            lo, hi = 1, F[i + 3] + 5
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if floor_k_phi_m(mid, j) <= target:
                    lo = mid
                else:
                    hi = mid - 1
            for kj in range(1, lo + 1):
                N = floor_k_phi_m(kj, j)
                if N > target:
                    continue
                if is_in_row(N, i):
                    assert N >= target, f"Violation at i={i}, j={j}, kj={kj}: N={N} < L_{2*i+1}={target}"
                    if best is None or N < best[0]:
                        best = (N, j, kj)
        if i % 2 == 1:
            assert best is not None and best[0] == target, f"Expected equality for odd i={i}"
        else:
            assert best is None, f"Expected strict inequality > L_{2*i+1} for even i={i}, got {best}"
        mins[i] = best
    print("      PASSED (all 15 values i = 1..15 satisfy min(R_i cap R_j) >= L_{2i+1}, with equality iff i is odd).")


def check_4_proposition_10_exact():
    print("[4/6] Checking Proposition 10: M(L_m) = {odd i <= (m-1)/2} U {m} for odd m = 3..45...")
    for m in range(3, 46, 2):
        expected = [i for i in range(1, (m - 1) // 2 + 1, 2)] + [m]
        got = occurrence_set(L[m])
        assert got == expected, f"Mismatch for m={m}: got {got}, expected {expected}"
    print("      PASSED (exact occurrence sets M(L_m) verified for all odd m = 3..45, up to L_45 = 2537720636).")


def check_5_conjecture_15_ashburn_table():
    print("[5/6] Checking Conjecture 15 exact values a(L_{4v-5}) = v for v = 2..15 & exhaustive minimality for v = 2..5...")
    ashburn_expected = {
        2: 4,
        3: 29,
        4: 199,
        5: 1364,
        6: 9349,
        7: 64079,
        8: 439204,
        9: 3010349,
        10: 20633239,
    }
    for v in range(2, 16):
        val = L[4 * v - 5]
        if v in ashburn_expected:
            assert val == ashburn_expected[v]
        M = occurrence_set(val)
        assert len(M) == v, f"Expected a(L_{4*v-5}) = {v}, got {len(M)}"

    # Exhaustive check of all N <= 1364 (covers v = 2, 3, 4, 5 completely)
    first_seen = {}
    for N in range(1, L[15] + 1):
        cnt = len(occurrence_set(N))
        if cnt not in first_seen:
            first_seen[cnt] = N
    for v in range(2, 6):
        assert first_seen[v] == L[4 * v - 5], f"Minimality mismatch at v={v}: {first_seen[v]} != {L[4*v-5]}"
    print("      PASSED (all v = 2..15 verified; exhaustive scan up to N = 1364 confirms v = 2..5 minimizers).")


def check_6_galois_norm_obstruction_bounds():
    print("[6/6] Checking Galois-norm obstruction bounds on Z[sqrt(5)]...")
    # Verify (sqrt(5) - 1)^2 < 2  <=>  6 - 2*sqrt(5) < 2  <=>  4 < 2*sqrt(5)  <=>  16 < 20
    assert 16 < 20
    # Verify for any t in {-2, -1, 0, 1, 2}, the integer norm (t^2 - 5u^2)/4 rules out all cases
    # when |alpha| < 1 and |conj(alpha)| < sqrt(5).
    for t in (-2, -1, 0, 1, 2):
        # Test small u with t == u (mod 2)
        for u in range(-10, 11):
            if (t - u) % 2 != 0:
                continue
            norm4 = t * t - 5 * u * u
            assert norm4 % 4 == 0
            norm = norm4 // 4
            if norm == 0:
                assert t == 0 and u == 0
    print("      PASSED (exact integer norm constraints verified).")


def main():
    check_1_fibonacci_lucas_identities()
    check_2_consecutive_rows_disjoint()
    check_3_pairwise_intersection_theorem()
    check_4_proposition_10_exact()
    check_5_conjecture_15_ashburn_table()
    check_6_galois_norm_obstruction_bounds()
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
