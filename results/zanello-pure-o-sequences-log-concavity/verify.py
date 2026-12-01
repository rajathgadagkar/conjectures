#!/usr/bin/env python3
"""Standalone verification script for Result #14:
Log-Concavity Failure for Pure O-Sequences in Every Codimension r >= 3
(Zanello, arXiv:2210.09447v2 / J. Commut. Algebra 16 (2024), Question 9(2)-(3)).

Author: Rajath Gadagkar (rajathgadagkar@gmail.com)
Requires: Python 3.9+ standard library only (zero external dependencies).
"""
from __future__ import annotations

from math import comb
from typing import List, Tuple


def count_deg_k_union(mons: List[Tuple[int, ...]], k: int) -> int:
    """Exact count of degree-k monomial divisors of a list of degree-e monomials."""
    r = len(mons[0])
    e = sum(mons[0])
    rem = e - k
    divs = set()
    for m in mons:
        def rec(idx: int, left: int, cur: List[int]) -> None:
            if idx == r - 1:
                if left <= m[idx]:
                    cur.append(m[idx] - left)
                    divs.add(tuple(cur))
                    cur.pop()
                return
            lim = min(left, m[idx])
            for take in range(lim + 1):
                cur.append(m[idx] - take)
                rec(idx + 1, left - take, cur)
                cur.pop()
        rec(0, rem, [])
    return len(divs)


def build_r3(t: int) -> Tuple[List[Tuple[int, int, int]], int, int, int]:
    """Build explicit non-log-concave pure O-sequence generators for r = 3, t >= 4.
    Returns (monomials, e, K, a_pred) where failure occurs at (e-K, e-K+1, e-K+2).
    """
    assert t >= 4
    if t == 4:
        e = 14
        mons = [(4, 4, e - 8), (e - 2, 1, 1), (1, e - 2, 1), (1, 1, e - 2)]
        return mons, e, 4, 12
    if t == 5:
        e = 14
        mons = [(4, 4, e - 8), (e - 2, 1, 1), (1, e - 2, 1), (1, 0, e - 1), (0, 1, e - 1)]
        return mons, e, 4, 11
    rem = t - 4
    d1 = rem // 3
    d2 = (rem + 1) // 3
    d3 = (rem + 2) // 3
    d = d3
    e = 4 * d + 10
    mons = [(d + 2, d + 2, e - 2 * d - 4)]
    for j in range(d1 + 1):
        mons.append((e - d1, j, d1 - j))
    for j in range(d2 + 1):
        mons.append((j, e - d2, d2 - j))
    for j in range(d3 + 1):
        mons.append((j, d3 - j, e - d3))
    a_pred = comb(d1 + 2, 2) + comb(d2 + 2, 2) + comb(d3 + 2, 2)
    return mons, e, d + 2, a_pred


def build_r_ge_4(r: int, t: int) -> Tuple[List[Tuple[int, ...]], int, int, int]:
    """Build explicit non-log-concave pure O-sequence generators for r >= 4, t >= 2.
    Returns (monomials, e, K, a_pred) where failure occurs at (e-K, e-K+1, e-K+2).
    """
    assert r >= 4 and t >= 2
    d = t - 2
    K = d + r + 10
    e = 3 * K
    f_vec = [0] * r
    f_vec[0], f_vec[1], f_vec[2] = K, K, e - 2 * K
    mons: List[Tuple[int, ...]] = [tuple(f_vec)]
    for j in range(d + 1):
        g_vec = [1] * r
        g_vec[0] = e - d - r - 8
        g_vec[1] = 4 + j
        g_vec[2] = 4 + d - j
        g_vec[3] = 4
        mons.append(tuple(g_vec))
    a_pred = 5 * (2 ** (r - 4)) * (comb(d + 10, 2) - 20)
    return mons, e, K, a_pred


def check_1_zanello_lemma3() -> None:
    print("[1/5] Checking Zanello's Lemma 3 algebraic equivalence for k = 1..50...")
    for k in range(1, 51):
        tk = comb(k + 1, 2)
        tk1 = comb(k + 2, 2)
        tk2 = comb(k + 3, 2)
        for a in (tk1 - 1, tk1, tk1 + 1, tk1 + 10):
            lhs = (tk1 + a) ** 2
            rhs = (tk2 + a) * (tk + a)
            assert (lhs < rhs) == (a > tk1)
    print("      PASSED (exact equivalence (T_{k+1}+a)^2 < (T_{k+2}+a)(T_k+a) <=> a > T_{k+1} verified).")


def check_2_r3_exact_enumeration() -> None:
    print("[2/5] Checking exact monomial divisor counts for r = 3, t = 4..14...")
    for t in range(4, 15):
        mons, e, K, a_pred = build_r3(t)
        assert len(set(mons)) == t
        assert all(sum(m) == e and all(x >= 0 for x in m) for m in mons)
        # Check codimension r = 3 (h_1 = 3)
        assert count_deg_k_union(mons, 1) == 3
        h_prev = count_deg_k_union(mons, e - K)
        h_mid = count_deg_k_union(mons, e - (K - 1))
        h_next = count_deg_k_union(mons, e - (K - 2))
        assert h_prev == comb(K + 2, 2) + a_pred
        assert h_mid == comb(K + 1, 2) + a_pred
        assert h_next == comb(K, 2) + a_pred
        assert h_mid * h_mid < h_prev * h_next
    print("      PASSED (all 11 types t = 4..14 in codimension r = 3 match exact closed forms & fail log-concavity).")


def check_3_r_ge_4_exact_enumeration() -> None:
    print("[3/5] Checking exact monomial divisor counts for r = 4, 5, 6 and t >= 2...")
    cases = [
        (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7),
        (5, 2), (5, 3), (5, 4), (5, 5),
        (6, 2), (6, 3),
    ]
    for r, t in cases:
        mons, e, K, a_pred = build_r_ge_4(r, t)
        assert len(set(mons)) == t
        assert all(sum(m) == e and all(x >= 0 for x in m) for m in mons)
        assert count_deg_k_union(mons, 1) == r
        h_prev = count_deg_k_union(mons, e - K)
        h_mid = count_deg_k_union(mons, e - (K - 1))
        h_next = count_deg_k_union(mons, e - (K - 2))
        assert h_prev == comb(K + 2, 2) + a_pred
        assert h_mid == comb(K + 1, 2) + a_pred
        assert h_next == comb(K, 2) + a_pred
        assert h_mid * h_mid < h_prev * h_next
    print(f"      PASSED (all {len(cases)} (r, t) pairs match exact closed forms, codim r, and fail log-concavity).")


def check_4_box_simplex_count() -> None:
    print("[4/5] Checking exact (a2, a3) plateau count C(d+10, 2) - 20 for d = 0..40...")
    for d in range(41):
        exact = sum(
            1
            for a2 in range(d + 5)
            for a3 in range(d + 5)
            if a2 + a3 <= d + 8
        )
        assert exact == comb(d + 10, 2) - 20
        # Also verify equivalence with existence of j in [0, d] such that a2 <= 4+j and a3 <= 4+d-j
        if d <= 15:
            union_cnt = sum(
                1
                for a2 in range(d + 9)
                for a3 in range(d + 9)
                if any(a2 <= 4 + j and a3 <= 4 + d - j for j in range(d + 1))
            )
            assert union_cnt == exact
    print("      PASSED (exact plateau count and union characterization verified for d = 0..40).")


def check_5_asymptotic_inequalities() -> None:
    print("[5/5] Checking strict plateau inequalities across large (r, t) grid...")
    # r = 3, t = 6..500
    for t in range(6, 501):
        rem = t - 4
        d1, d2, d3 = rem // 3, (rem + 1) // 3, (rem + 2) // 3
        a = comb(d1 + 2, 2) + comb(d2 + 2, 2) + comb(d3 + 2, 2)
        assert a > comb(d3 + 3, 2)
    # r = 4..40, t = 2..100
    for r in range(4, 41):
        for t in range(2, 101):
            d = t - 2
            K = d + r + 10
            a = 5 * (2 ** (r - 4)) * (comb(d + 10, 2) - 20)
            assert a > comb(K + 1, 2)
    print("      PASSED (strict inequalities verified across 495 r=3 types and 3,663 r>=4 pairs).")


def main() -> None:
    check_1_zanello_lemma3()
    check_2_r3_exact_enumeration()
    check_3_r_ge_4_exact_enumeration()
    check_4_box_simplex_count()
    check_5_asymptotic_inequalities()
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
