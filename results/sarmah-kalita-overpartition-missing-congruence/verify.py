#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verifier for Result #24:
Unconditional proof of Conjecture 6.12 (and Question 1 for k = 3) of
Bipul Kumar Sarmah and Gitartha Kalita,
"Higher 2-adic Congruences for the parity bias of missing integers in overpartitions",
arXiv:2612.14686v1 [math.NT], December 2026.

Verifies:
  [1/5] Exact divisor identity d(4m) = d(m) + 2*d(odd(m)) and odd-part square characterization.
  [2/5] Diophantine descent counts for j^2 + y^2 = 2^m and j^2 + 2*y^2 = 2^m.
  [3/5] Exact bijection Phi: B_gt(M) <-> A(M) U B_lt(M) and exact integer identity
        S_odd(M) = (s if M = s^2 else 0) + |B_eq(M)| + 2*|B_gt(M)| for all 1 <= M <= 300.
  [4/5] Direct evaluation of c(2^n) = sum_{k=1}^{floor(sqrt(2^n-1))} (-1)^k d(2^n - k^2)
        for 2 <= n <= 20 against Conjecture 6.12 (and recurrence for s_even(n) mod 4).
  [5/5] Direct generating-function check of M_bar(2^n) mod 32 for 2 <= n <= 13
        confirming M_bar(2^{n+8}) === M_bar(2^n) (mod 32) (Question 1, k = 3).
"""

import math
import sys


def d(m: int) -> int:
    cnt = 0
    r = math.isqrt(m)
    for i in range(1, r + 1):
        if m % i == 0:
            cnt += 1 if i * i == m else 2
    return cnt


def odd_part(m: int) -> int:
    while m % 2 == 0:
        m //= 2
    return m


def is_square(m: int) -> bool:
    r = math.isqrt(m)
    return r * r == m


def test_divisor_identities():
    for m in range(1, 2001):
        assert d(4 * m) == d(m) + 2 * d(odd_part(m)), f"d(4m) failed at m={m}"
        lhs = (d(odd_part(m)) % 2 == 1)
        rhs = is_square(m) or (m % 2 == 0 and is_square(m // 2))
        assert lhs == rhs, f"odd-part square char failed at m={m}"
    print("[1/5] Divisor identity d(4m) = d(m) + 2*d(odd(m)) & parity characterization (m <= 2000): PASS")


def test_diophantine_descent():
    for m in range(0, 18):
        N = 1 << m
        # Count j, y >= 1 with j^2 + y^2 = 2^m
        sol1 = []
        for j in range(1, math.isqrt(N) + 1):
            rem = N - j * j
            if rem > 0 and is_square(rem):
                sol1.append((j, math.isqrt(rem)))
        expected1 = 1 if (m % 2 == 1) else 0
        assert len(sol1) == expected1, f"j^2+y^2=2^{m}: got {sol1}"
        if m % 2 == 1:
            half = 1 << ((m - 1) // 2)
            assert sol1 == [(half, half)]

        # Count j, y >= 1 with j^2 + 2*y^2 = 2^m
        sol2 = []
        for y in range(1, math.isqrt(N // 2) + 1):
            rem = N - 2 * y * y
            if rem > 0 and is_square(rem):
                sol2.append((math.isqrt(rem), y))
        assert len(sol2) == 0, f"j^2+2y^2=2^{m}: got {sol2}"
    print("[2/5] Diophantine descent counts for j^2+y^2=2^m and j^2+2y^2=2^m (0 <= m <= 17): PASS")


def test_exact_bijection():
    total_triples = 0
    for M in range(1, 301):
        # Raw T_M = {(k, a, b) : k, a, b > 0 odd, a < b, k^2 + a*b = 4M}
        T_M = set()
        for k in range(1, math.isqrt(4 * M - 1) + 1, 2):
            rem = 4 * M - k * k
            r = math.isqrt(rem)
            for a in range(1, r + 1, 2):
                if rem % a == 0:
                    b = rem // a
                    if a < b:
                        T_M.add((k, a, b))

        # Construct A(M), B_lt(M), B_eq(M), B_gt(M)
        A = set()
        B_lt = set()
        B_eq = set()
        B_gt = set()
        # Bounds: for A, e*o < M so e <= M, o <= M
        for e in range(2, M + 1, 2):
            for o in range(1, M // e + 1, 2):
                val = M - e * o
                if val > 0 and is_square(val):
                    w = math.isqrt(val)
                    if abs(e - o) < 2 * w:
                        A.add((e, o, w))
        # For B: e+o < 2w and w^2 - eo = M => (e-o)^2 < 4M => |e-o| < 2*sqrt(M),
        # and also eo = w^2 - M, with 2w > e+o => (e+o)^2 < 4(M + eo) (always |e-o|<2sqrt(M)).
        # Better: bound w from 4w^2 - u^2 = 4M - k^2 => w <= M (since e+o < 2w => e,o < 2w and eo = w^2 - M >= 2w - 1 - ... wait:
        # for e >= 2, o >= 1, e+o < 2w, w^2 - eo = M: max(e,o) <= 2w - 1, min(e,o) >= 1,
        # in fact e*o >= 2*(w - ?) No: e+o <= 2w - 1 => e*o <= (e+o)^2/4 < w^2, and e >= 2, o >= 1 => (2w - 1 - e)*e:
        # actually from k < u < 2w and k >= 1, u = e+o <= 2w-1, (2w)^2 - u^2 = 4M - k^2 < 4M => (2w-u)(2w+u) < 4M => 2w < 4M => w < 2M.
        for w in range(1, 2 * M):
            eo = w * w - M
            if eo <= 0:
                continue
            # Factor eo = e * o with e even, o odd
            r = math.isqrt(eo)
            for f in range(1, r + 1):
                if eo % f == 0:
                    g = eo // f
                    for e, o in ((f, g), (g, f)):
                        if e % 2 == 0 and o % 2 == 1 and e + o < 2 * w:
                            if w < e:
                                B_lt.add((e, o, w))
                            elif w == e:
                                B_eq.add((e, o, w))
                            else:
                                B_gt.add((e, o, w))

        # Verify Phi: B_gt -> A U B_lt is an exact bijection
        img_A = set()
        img_Blt = set()
        for (e, o, w) in B_gt:
            assert 4 * w != 4 * e + o
            if 4 * w > 4 * e + o:
                t = (e, 2 * w - e - o, w - e)
                assert t in A, f"Phi(B_gt) not in A at M={M}: {(e,o,w)} -> {t}"
                img_A.add(t)
            else:
                t = (e, 4 * e + o - 4 * w, 2 * e - w)
                assert t in B_lt, f"Phi(B_gt) not in B_lt at M={M}: {(e,o,w)} -> {t}"
                img_Blt.add(t)
        assert img_A == A, f"Phi not surjective onto A at M={M}"
        assert img_Blt == B_lt, f"Phi not surjective onto B_lt at M={M}"
        assert len(B_gt) == len(A) + len(B_lt)

        # Verify B_eq matches {d | M : d odd, M/d even, d^2 < M}
        expected_Beq = sum(
            1 for div in range(1, M + 1, 2)
            if M % div == 0 and (M // div) % 2 == 0 and div * div < M
        )
        assert len(B_eq) == expected_Beq, f"|B_eq| mismatch at M={M}"

        # Verify exact integer identity
        sq_term = math.isqrt(M) if is_square(M) else 0
        assert len(T_M) == sq_term + len(B_eq) + 2 * len(B_gt), (
            f"Exact identity failed at M={M}: {len(T_M)} vs {sq_term}+{len(B_eq)}+2*{len(B_gt)}"
        )
        total_triples += len(T_M)

    print(f"[3/5] Exact bijection Phi & integer identity for all 1 <= M <= 300 ({total_triples} triples): PASS")


def test_conjecture_6_12():
    s_even_prev = {}
    s_odd_prev = {}
    for n in range(1, 21):
        N = 1 << n
        s_even = 0
        s_odd = 0
        lim = math.isqrt(N - 1)
        for k in range(1, lim + 1):
            val = d(N - k * k)
            if k % 2 == 0:
                s_even += val
            else:
                s_odd += val
        c_val = s_even - s_odd
        s_even_prev[n] = s_even
        s_odd_prev[n] = s_odd

        if n >= 2:
            assert s_odd % 4 == 2, f"s_odd(2^{n}) mod 4 != 2"
            expected = 0 if n % 4 == 0 else (2 if n % 4 == 2 else 1)
            assert c_val % 4 == expected, f"Conjecture 6.12 failed at n={n}: got {c_val % 4}, expected {expected}"
        if n >= 3:
            rec = (s_even_prev[n - 2] + s_odd_prev[n - 2] + (2 if n % 2 == 1 else 0)) % 4
            assert s_even % 4 == rec, f"s_even recurrence failed at n={n}"
    print("[4/5] Direct evaluation of c(2^n) mod 4 & s_even recurrence (2 <= n <= 20): PASS")


def test_mod32_periodicity():
    # Compute M_bar(q) = prod_{k>=1} (1 + 3 q^k) / (1 + q^k) mod 32 up to q^{2^13 = 8192}
    # Use truncated polynomial arithmetic mod 32
    max_n = 13
    Nmax = 1 << max_n
    coeffs = [0] * (Nmax + 1)
    coeffs[0] = 1
    # Multiply by (1 + 3 q^k) / (1 + q^k) = 1 + 2 q^k - 2 q^{2k} + 2 q^{3k} - ...
    # Equivalently: multiply by (1 + 3 q^k), then divide by (1 + q^k)
    for k in range(1, Nmax + 1):
        # Multiply by (1 + 3 q^k) mod 32
        for i in range(Nmax, k - 1, -1):
            coeffs[i] = (coeffs[i] + 3 * coeffs[i - k]) & 31
        # Divide by (1 + q^k) mod 32: c[i] -= c[i - k]
        for i in range(k, Nmax + 1):
            coeffs[i] = (coeffs[i] - coeffs[i - k]) & 31

    vals = {n: coeffs[1 << n] for n in range(1, max_n + 1)}
    for n in range(2, max_n - 7):
        assert vals[n + 8] == vals[n], f"M_bar(2^{n+8}) != M_bar(2^{n}) mod 32: {vals[n+8]} vs {vals[n]}"
    seq_str = ", ".join(f"2^{n}:{vals[n]}" for n in range(2, max_n + 1))
    print(f"[5/5] Direct M_bar(2^n) mod 32 periodicity (Question 1, k=3, 2 <= n <= {max_n}): PASS ({seq_str})")


if __name__ == "__main__":
    test_divisor_identities()
    test_diophantine_descent()
    test_exact_bijection()
    test_conjecture_6_12()
    test_mod32_periodicity()
    print("ALL CHECKS PASSED.")
