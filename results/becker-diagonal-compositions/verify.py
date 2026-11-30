#!/usr/bin/env python3
"""
Standalone verifier for sharp diagonal composition bounds improving Theorem 3.2
and addressing Section 5 of Huang, Liu, Lu, and Tang (arXiv:2611.11750v1, Nov 2026),
"Becker's Conjecture on Compositions of Higher Degree Diagonal Forms".

Over any characteristic-zero field F (in particular Q), Theorem 3.2 of arXiv:2611.11750v1
gives compositions of size [r, s, 2^(d-1)] for odd d > 2 (4 cubes for d=3; 16 fifth powers
for d=5). We improve these bounds to:
  - d = 3: explicit rational composition of size [r, s, 3] over Q(X, Y) (matching the
    algebraically-closed bound d = 3 with no field extension, refuting Becker's conjecture
    over Q already at the minimal nontrivial size [2, 2, 3]).
  - d = 5: explicit polynomial composition of size [r, s, 6] over Q[X, Y] (slashing the
    polynomial bound from 16 to 6, refuting Becker's conjecture over Q for all rs >= 7).

This script verifies both polynomial identities by exact coefficient arithmetic in Z[T]
and checks concrete rational evaluations of S_d(X) * S_d(Y).
"""

from fractions import Fraction


def poly_add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def poly_sub(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) - (q[i] if i < len(q) else 0) for i in range(n)]


def poly_mul(p, q):
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly_pow(p, e):
    res = [1]
    for _ in range(e):
        res = poly_mul(res, p)
    return res


def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def main():
    # 1. Exact symbolic verification in Z[N] of Ryley's 3-cube identity:
    #    p = N^2 + 3, q = N^2 - 3, r = 36*N^2
    #    (p^3 + q*r)^3 + (-p^3 + p*r)^3 + (-q*r)^3 == N * (6*N*p^2)^3
    p = [3, 0, 1]
    q = [-3, 0, 1]
    r = [0, 0, 36]
    p3 = poly_pow(p, 3)
    qr = poly_mul(q, r)
    pr = poly_mul(p, r)

    z1_num = poly_add(p3, qr)
    z2_num = poly_sub(pr, p3)
    z3_num = [-c for c in qr]
    den = poly_mul([0, 6], poly_pow(p, 2))  # 6 * N * p^2

    lhs = poly_add(poly_add(poly_pow(z1_num, 3), poly_pow(z2_num, 3)), poly_pow(z3_num, 3))
    rhs = poly_mul([0, 1], poly_pow(den, 3))
    assert poly_trim(lhs) == poly_trim(rhs), "Ryley polynomial identity failed!"
    print("[PASS] Degree d = 3: exact polynomial identity in Z[N] verified (size [r, s, 3] over Q).")

    # Concrete [2, 2, 3] rational check on (x1^3 + x2^3)(y1^3 + y2^3)
    x1, x2, y1, y2 = Fraction(2, 3), Fraction(5, 7), Fraction(-1, 2), Fraction(4, 5)
    N = (x1**3 + x2**3) * (y1**3 + y2**3)
    pv, qv, rv = N**2 + 3, N**2 - 3, 36 * N**2
    dv = 6 * N * pv**2
    z1, z2, z3 = (pv**3 + qv * rv) / dv, (-pv**3 + pv * rv) / dv, (-qv * rv) / dv
    assert z1 != 0 and z2 != 0 and z3 != 0
    assert z1**3 + z2**3 + z3**3 == N
    print("[PASS] Concrete [2, 2, 3] rational composition check over Q passed.")

    # 2. Exact symbolic verification in Z[T] of the 6-term 5th-power identity:
    a, b, c = -225478523, -172632729, 112165576
    d, e, f = -291996273, 277027261, 100192381
    terms = [
        [a, 1],
        [b, 1],
        [2 * c, 2],
        [-d, -1],
        [-e, -1],
        [-2 * f, -2],
    ]
    total = [0]
    for term in terms:
        total = poly_add(total, poly_pow(term, 5))
    total = poly_trim(total)
    C1 = -39229512181325041564326437290620000
    assert total == [0, C1], f"5th-power identity failed: {total}"
    assert C1 != 0
    print(f"[PASS] Degree d = 5: exact 6-term polynomial identity in Z[T] verified (C1 = {C1}).")

    # Concrete [3, 3, 6] check over Q
    X = [Fraction(1, 2), Fraction(-2, 3), Fraction(3, 5)]
    Y = [Fraction(2, 5), Fraction(1, 3), Fraction(-1, 4)]
    P = sum(x**5 for x in X) * sum(y**5 for y in Y)
    T = P / C1
    zs = [T + a, T + b, 2 * T + 2 * c, -T - d, -T - e, -2 * T - 2 * f]
    assert all(z != 0 for z in zs)
    assert sum(z**5 for z in zs) == P
    print("[PASS] Concrete [3, 3, 6] polynomial composition check over Q passed.")
    print("\nCONCLUSION: Theorem 3.2 bounds over Q are improved from [r,s,4] to [r,s,3] (d=3)")
    print("            and from [r,s,16] to [r,s,6] (d=5).")


if __name__ == "__main__":
    main()
