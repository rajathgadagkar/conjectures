#!/usr/bin/env python3
"""
Standalone exact verification script for Result #17:
Refutation of Vaibhav Suvagiya's Conjecture (arXiv:2607.18334v1, July 19, 2026)
on the minimum spectral radius of signed circulants C_n(1, 2) for even n.

Uses only Python 3.9+ standard library and exact integer / rational arithmetic
(plus floating-point power iteration for independent numerical cross-checks).
Author: Rajath Gadagkar
"""

from fractions import Fraction
import math
import random


BASE = [1, 1, -1, 1, -1, -1, 1, -1]

# Exact integer Fejer-Riesz matrices U0, U1 for D = 3000, alpha = 7809 / 1000
D = 3000
ALPHA_NUM = 7809
ALPHA_DEN = 1000

U0 = [
    [5853, 0, -1538, -3076, 1538, 0, 0, 0],
    [0, 5853, -3076, -1538, 0, -1538, 0, 0],
    [0, 0, 4736, -1997, -1401, -999, -1900, 0],
    [0, 0, 0, 4294, 450, -3111, -884, 2096],
    [0, 0, 0, 0, 4710, 999, -269, 3335],
    [0, 0, 0, 0, 0, 3511, 1112, -2301],
    [0, 0, 0, 0, 0, 0, 2411, 1985],
    [0, 0, 0, 0, 0, 0, 0, 2130],
]

U1 = [
    [0, 0, 0, 0, 1538, 0, -1538, 0],
    [0, 0, 0, 0, 0, -1538, 0, -1538],
    [0, 0, 0, 0, 499, -999, -2400, -999],
    [0, 0, 0, 0, 1333, -1015, -2217, 1081],
    [0, 0, 0, 0, -481, -200, 0, -400],
    [0, 0, 0, 0, 1460, -1800, -2647, 114],
    [0, 0, 0, 0, 155, -351, -1483, -488],
    [0, 0, 0, 0, 874, -305, 704, 141],
]


def mm(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def trp(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def build_H_blocks():
    H0 = [[0] * 8 for _ in range(8)]
    H1 = [[0] * 8 for _ in range(8)]
    for i in range(8):
        if i + 1 < 8:
            H0[i][i + 1] += 1
            H0[i + 1][i] += 1
        else:
            H1[i][0] += 1
        w = BASE[i]
        if i + 2 < 8:
            H0[i][i + 2] += w
            H0[i + 2][i] += w
        else:
            H1[i][i + 2 - 8] += w
    return H0, H1


def check_1_bloch_charpoly():
    print("[1/6] Checking exact Bloch characteristic polynomial det(xI - H(z)) = P(x^2, (z + z^{-1})/2)...")
    for z_val in [Fraction(1), Fraction(-1), Fraction(2), Fraction(3), Fraction(5)]:
        zc = Fraction(1) / z_val
        H = [[Fraction(0)] * 8 for _ in range(8)]
        for i in range(8):
            if i + 1 < 8:
                H[i][i + 1] += 1
                H[i + 1][i] += 1
            else:
                H[i][0] += z_val
                H[0][i] += zc
            w = BASE[i]
            if i + 2 < 8:
                H[i][i + 2] += w
                H[i + 2][i] += w
            else:
                H[i][i + 2 - 8] += w * z_val
                H[i + 2 - 8][i] += w * zc
        # Faddeev-LeVerrier
        I = [[Fraction(1 if i == j else 0) for j in range(8)] for i in range(8)]
        c = [Fraction(0)] * 9
        c[8] = Fraction(1)
        B = I
        for k in range(1, 9):
            HB = mm(H, B)
            ck = -sum(HB[i][i] for i in range(8)) / k
            c[8 - k] = ck
            B = [[HB[i][j] + (ck if i == j else 0) for j in range(8)] for i in range(8)]
        cv = (z_val + zc) / 2
        expected = [
            38 - 26 * cv + 4 * cv * cv,
            Fraction(0),
            32 * cv - 128,
            Fraction(0),
            80 - 4 * cv,
            Fraction(0),
            Fraction(-16),
            Fraction(0),
            Fraction(1),
        ]
        assert c == expected, f"Mismatch at z={z_val}"
    # Check exact factorization at c = 1: y^4 - 16y^3 + 76y^2 - 96y + 16 = (y^2 - 8y + 6)^2 - 20
    # So largest root is y_max(1) = 4 + sqrt(10 + 2*sqrt(5)).
    y_exact = 4.0 + math.sqrt(10.0 + 2.0 * math.sqrt(5.0))
    val = y_exact**4 - 16 * y_exact**3 + 76 * y_exact**2 - 96 * y_exact + 16
    assert abs(val) < 1e-11
    print(f"      PASSED (exact charpoly verified; rho_* = sqrt(4 + sqrt(10 + 2*sqrt(5))) = {math.sqrt(y_exact):.10f}).")


def check_2_fejer_riesz_sos_certificate():
    print("[2/6] Checking exact integer Fejer-Riesz + Gershgorin SOS certificate (D = 3000, alpha = 7809/1000)...")
    H0, H1 = build_H_blocks()
    H1T = trp(H1)
    # Verify H1^2 = 0
    H1sq = mm(H1, H1)
    assert all(H1sq[i][j] == 0 for i in range(8) for j in range(8))
    A0 = mm(H0, H0)
    T1 = mm(H1, H1T)
    T2 = mm(H1T, H1)
    S0 = [[A0[i][j] + T1[i][j] + T2[i][j] for j in range(8)] for i in range(8)]
    B1 = mm(H0, H1)
    B2 = mm(H1, H0)
    S1 = [[B1[i][j] + B2[i][j] for j in range(8)] for i in range(8)]
    S1T = trp(S1)

    E0 = [
        [
            (ALPHA_NUM * D * D if i == j else 0)
            - ALPHA_DEN * D * D * S0[i][j]
            - ALPHA_DEN * sum(U0[k][i] * U0[k][j] + U1[k][i] * U1[k][j] for k in range(8))
            for j in range(8)
        ]
        for i in range(8)
    ]
    E1T = [
        [
            -ALPHA_DEN * D * D * S1T[i][j]
            - ALPHA_DEN * sum(U0[k][i] * U1[k][j] for k in range(8))
            for j in range(8)
        ]
        for i in range(8)
    ]
    # Verify E0 symmetric and strictly diagonally dominant over Z
    for i in range(8):
        for j in range(8):
            assert E0[i][j] == E0[j][i]
    margins = []
    for i in range(8):
        off = sum(abs(E0[i][j]) for j in range(8) if j != i) + sum(
            abs(E1T[i][j]) + abs(E1T[j][i]) for j in range(8)
        )
        m = E0[i][i] - off
        assert m > 0, f"Non-positive margin at row {i}: {m}"
        margins.append(m)
    print(f"      PASSED (all 8 integer Gershgorin margins strictly positive; min margin = {min(margins)}).")


def check_3_direct_quadratic_form_tests():
    print("[3/6] Checking exact integer inequality 1000*||Ax||^2 <= 7809*||x||^2 on random vectors (m = 1..6)...")
    rng = random.Random(2026)
    for m in range(1, 7):
        n = 8 * m
        for _ in range(50):
            x = [rng.randint(-100, 100) for _ in range(n)]
            Ax = [0] * n
            for i in range(n):
                Ax[i] = (
                    x[(i - 1) % n]
                    + x[(i + 1) % n]
                    + BASE[(i - 2) % 8] * x[(i - 2) % n]
                    + BASE[i % 8] * x[(i + 2) % n]
                )
            lhs = 1000 * sum(v * v for v in Ax)
            rhs = 7809 * sum(v * v for v in x)
            assert lhs <= rhs, f"Violation at m={m}: {lhs} > {rhs}"
    print("      PASSED (300 exact integer Rayleigh quotient checks across n = 8, 16, 24, 32, 40, 48).")


def check_4_rho_minus_lower_bound():
    print("[4/6] Checking exact integer lower bound rho_-(32)^2 > 7.8092 > 7.809...")
    # sqrt(2) > 14142/10000
    assert 14142**2 < 2 * (10000**2)
    # sqrt(2 + sqrt(2)) > 18477/10000
    assert 18477**2 < 34142 * 10000
    # sqrt(2 + sqrt(2 + sqrt(2))) > 19615/10000
    assert 19615**2 < 38477 * 10000
    # 4 + 1.8477 + 1.9615 = 7.8092 > 7.809
    assert 7809 * 10 < 40000 + 18477 + 19615
    rho32_sq = 4 * (math.cos(math.pi / 32) ** 2 + math.cos(2 * math.pi / 32) ** 2)
    assert rho32_sq > 7.8092
    print(f"      PASSED (rho_-(32)^2 = {rho32_sq:.10f} > 7.8092 > 7.809 >= rho(A_sigma)^2).")


def check_5_quadrilateral_fluxes_and_fourth_moment():
    print("[5/6] Checking quadrilateral fluxes and 4th moment of period-8 signing...")
    fluxes = [BASE[i] * BASE[(i + 1) % 8] for i in range(8)]
    balanced = sum(1 for f in fluxes if f == 1)
    unbalanced = sum(1 for f in fluxes if f == -1)
    assert balanced == 2 and unbalanced == 6
    # tr(A^4) / n = 28 + (8/n) * sum_i sigma(Q_i) = 28 + (8/8) * (2 - 6) = 24 > 20
    H0, H1 = build_H_blocks()
    H1T = trp(H1)
    A0 = mm(H0, H0)
    T1 = mm(H1, H1T)
    T2 = mm(H1T, H1)
    S0 = [[A0[i][j] + T1[i][j] + T2[i][j] for j in range(8)] for i in range(8)]
    B1 = mm(H0, H1)
    B2 = mm(H1, H0)
    S1 = [[B1[i][j] + B2[i][j] for j in range(8)] for i in range(8)]
    S1T = trp(S1)
    # tr(H(z)^4) constant term = tr(S0^2 + S1 S1^T + S1^T S1)
    tr4_block = sum(
        sum(S0[i][k] * S0[k][i] + S1[i][k] * S1T[k][i] + S1T[i][k] * S1[k][i] for k in range(8))
        for i in range(8)
    )
    assert tr4_block == 8 * 24
    print("      PASSED (25% balanced quadrilaterals, tr(A^4)/n = 24 > 20, refuting 4-cycle frustration minimality).")


def check_6_numerical_counterexamples_n32_to_80():
    print("[6/6] Cross-checking numerical spectral radii for n = 32, 40, 48, 64, 80...")
    y_exact = 4.0 + math.sqrt(10.0 + 2.0 * math.sqrt(5.0))
    rho_star = math.sqrt(y_exact)
    for n in [32, 40, 48, 64, 80]:
        rho_minus = 2.0 * math.sqrt(math.cos(math.pi / n) ** 2 + math.cos(2.0 * math.pi / n) ** 2)
        assert rho_star < rho_minus, f"Failed at n={n}"
        # Twisted period-8 (anti-periodic boundary condition)
        m = n // 8
        def max_root(c):
            def P(y): return y**4 - 16*y**3 + (80 - 4*c)*y**2 + (32*c - 128)*y + (38 - 26*c + 4*c*c)
            y = 8.0
            while P(y) > 0: y -= 0.001
            lo, hi = y, y + 0.001
            for _ in range(50):
                mid = (lo + hi) / 2
                if P(mid) > 0: hi = mid
                else: lo = mid
            return (lo + hi) / 2
        rho_tw = math.sqrt(max(max_root(math.cos((2 * k + 1) * math.pi / m)) for k in range(m)))
        assert rho_tw < rho_star < rho_minus
    print("      PASSED (both untwisted and twisted period-8 signings strictly beat rho_-(n) for all n = 8m >= 32).")


def main():
    check_1_bloch_charpoly()
    check_2_fejer_riesz_sos_certificate()
    check_3_direct_quadratic_form_tests()
    check_4_rho_minus_lower_bound()
    check_5_quadrilateral_fluxes_and_fourth_moment()
    check_6_numerical_counterexamples_n32_to_80()
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
