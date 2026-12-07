#!/usr/bin/env python3
"""
Independent verifier for the proof of Byun-Poznanovic Conjecture 1.1(a)-(b)
(arXiv:2604.14639v1, April 16, 2026) for l = 2 and ALL a in R_+, plus the exact
threshold of finite-m log-concavity failure for l >= 5.

Zero third-party dependencies; uses exact int and fractions.Fraction arithmetic only.
"""

from fractions import Fraction
from math import comb


def poly_mul(p, q):
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    res[i + j] += a * b
    return res


def poly_sub(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) - (q[i] if i < len(q) else 0) for i in range(n)]


def poly_add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def poly_scale(c, p):
    return [c * v for v in p]


def D2_poly(r):
    return [comb(r, i) ** 2 for i in range(r + 1)]


def eval_g(m, l, a):
    """Exact sequence g_{m, l, a}(r) for r = 0..m as Fraction list."""
    x = a ** l
    num = Fraction(0)
    vals = []
    for r in range(m + 1):
        num += (comb(m, r) ** l) * (x ** r)
        den = sum((comb(r, i) ** l) * (x ** i) for i in range(r + 1))
        vals.append(num / den)
    return vals


def is_unimodal(seq):
    i = 0
    while i + 1 < len(seq) and seq[i] <= seq[i + 1]:
        i += 1
    while i + 1 < len(seq) and seq[i] >= seq[i + 1]:
        i += 1
    return i == len(seq) - 1


def main():
    # ------------------------------------------------------------------
    # [1/5] Exact 3-term recurrence & Legendre-Turan identity for D_2(r; x)
    # ------------------------------------------------------------------
    print("[1/5] Checking exact 3-term recurrence & Legendre-Turan identity for D_2(r; x) (r = 1..25)...")
    for r in range(1, 26):
        Dm = D2_poly(r - 1)
        Dr = D2_poly(r)
        Dp = D2_poly(r + 1)
        lhs = poly_scale(r + 1, Dp)
        rhs = poly_sub(
            poly_scale(2 * r + 1, poly_mul([1, 1], Dr)),
            poly_scale(r, poly_mul([1, -2, 1], Dm)),
        )
        assert lhs == rhs, f"3-term recurrence failed at r={r}"
        Tr = poly_sub(poly_mul(Dm, Dp), poly_mul(Dr, Dr))
        assert all(c >= 0 for c in Tr) and any(c > 0 for c in Tr), f"T_r not nonnegative at r={r}"
        growth = poly_sub(Dr, poly_mul([1, 1], Dm))
        assert all(c >= 0 for c in growth), f"Growth bound failed at r={r}"
        if r >= 2:
            Trm1 = poly_sub(poly_mul(D2_poly(r - 2), Dr), poly_mul(Dm, Dm))
            lhs_t = poly_scale(r * (r + 1), Tr)
            rhs_t = poly_add(
                poly_scale(r * r - 1, poly_mul([1, -2, 1], Trm1)),
                poly_mul(Dm, poly_sub(poly_mul([1, 1], Dr), poly_mul([1, -2, 1], Dm))),
            )
            assert lhs_t == rhs_t, f"Turan identity failed at r={r}"
    print("      PASSED (all 25 polynomial identities & coefficientwise Turan positivity verified).")

    # ------------------------------------------------------------------
    # [2/5] Theorem 3: strict log-concavity & unimodality for l = 2, all a > 0
    # ------------------------------------------------------------------
    print("[2/5] Checking strict log-concavity & unimodality of g_{m, 2, a}(r) for m = 2..25, 8 values of a...")
    a_vals = [
        Fraction(1, 10), Fraction(1, 3), Fraction(1, 2), Fraction(1),
        Fraction(2), Fraction(3), Fraction(5), Fraction(10),
    ]
    checked = 0
    for a in a_vals:
        for m in range(2, 26):
            seq = eval_g(m, 2, a)
            assert is_unimodal(seq), f"Not unimodal at m={m}, a={a}"
            for r in range(1, m):
                assert seq[r] * seq[r] > seq[r - 1] * seq[r + 1], f"Not strictly LC at m={m}, a={a}, r={r}"
            checked += 1
    print(f"      PASSED ({checked} exact rational sequences strictly log-concave and unimodal).")

    # ------------------------------------------------------------------
    # [3/5] Theorem 2: strict log-concavity of weighted partial sums N_l(m, r; a)
    # ------------------------------------------------------------------
    print("[3/5] Checking strict log-concavity of weighted partial sums N_l(m, r; a) (l = 1..6)...")
    for l in range(1, 7):
        for a in [Fraction(1, 2), Fraction(1), Fraction(2)]:
            x = a ** l
            for m in range(2, 16):
                S = []
                cur = Fraction(0)
                for r in range(m + 1):
                    cur += (comb(m, r) ** l) * (x ** r)
                    S.append(cur)
                for r in range(1, m):
                    assert S[r] * S[r] > S[r - 1] * S[r + 1], f"N_l not strictly LC at l={l}, a={a}, m={m}, r={r}"
    print("      PASSED (all tested N_l(m, r; a) strictly log-concave).")

    # ------------------------------------------------------------------
    # [4/5] Theorem 4: exact threshold l >= 5 for D_l failure & l >= 8 at m = 3
    # ------------------------------------------------------------------
    print("[4/5] Checking exact threshold for D_l(2; 1) log-convexity failure (l >= 5) & m = 3 failure (l >= 8)...")
    for l in range(1, 31):
        d1 = 2
        d2 = 2 + (2 ** l)
        d3 = 2 + 2 * (3 ** l)
        diff = d2 * d2 - d1 * d3
        assert diff == (4 ** l) + 4 * (2 ** l) - 4 * (3 ** l)
        if l == 1:
            assert diff == 0
        elif l <= 4:
            assert diff < 0, f"Expected D_l strictly log-convex at r=2 for l={l}"
        else:
            assert diff > 0, f"Expected D_l NOT log-convex at r=2 for l={l}"

    for l in range(1, 31):
        seq = eval_g(3, l, Fraction(1))
        if l <= 7:
            assert seq[2] * seq[2] > seq[1] * seq[3], f"Expected m=3 LC for l={l}"
        else:
            assert seq[2] * seq[2] < seq[1] * seq[3], f"Expected m=3 LC failure for l={l}"
    for l in [6, 7]:
        seq = eval_g(5, l, Fraction(1))
        assert seq[4] * seq[4] < seq[3] * seq[5], f"Expected m=5, r=4 LC failure at l={l}"
    print("      PASSED (D_l fails at r=2 iff l >= 5; g_{3,l,1} fails at r=2 iff l >= 8; m=5 fails at l=6,7).")

    # ------------------------------------------------------------------
    # [5/5] Exact 2-line algebraic identity behind the 3-term recurrence
    # ------------------------------------------------------------------
    print("[5/5] Checking algebraic kernel identity for the Legendre 3-term recurrence (r = 1..30)...")
    for r in range(1, 31):
        for k in range(0, r + 2):
            A = comb(r - 1, k) if k <= r - 1 else 0
            B = comb(r - 1, k - 1) if 1 <= k <= r else 0
            C = comb(r - 1, k - 2) if 2 <= k <= r + 1 else 0
            assert (r + 1) * A * C + A * B + B * C - (r - 1) * B * B == 0
    print("      PASSED (all 525 (r, k) pairs satisfy (r+1)AC + AB + BC = (r-1)B^2 identically).")
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
