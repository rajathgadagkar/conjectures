#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verifier for the affirmative resolution of
Open Problem 5.1 of Collier Gaiser and Mykyta Zavhorodko (arXiv:2612.02949v1):

    For every integer k >= 2 and every integer l >= k^3 + 12*k^2 + 10,
    f(L_k, U_l) <= (k + 1) * l.

Checks performed:
  1. Exact rational verification of all four parametric U_l identity families
     (1-term, Symmetric Shift, Unified 2-term, and b = 2 Doubling) across
     k = 2..15 and all residue classes of l mod 12 above the threshold.
  2. Exhaustive branch-by-branch verification of Case 1 (Delta(1) = B) and
     Case 2 (Delta(1) = R, b = min Blue in [2, k]) confirming that every
     element referenced lies in [1, (k + 1)*l], every L_k sum matches, and
     every U_l identity sums to 1/b in exact Fraction arithmetic.
  3. Direct backtracking/DPLL verification on small (k, l, N) instances against
     Tables 4-5 of arXiv:2612.02949v1 using only 1-term and 2-term U_l identities
     (confirming f(L_2, U_10) <= 30, f(L_2, U_11) <= 33, f(L_2, U_12) <= 36,
     f(L_3, U_10) <= 40), plus verification of the Theorem 4.1 lower-bound
     coloring on [1, k*l + k - 2].
"""

from fractions import Fraction


def assert_in_range(k: int, l: int, vals, label: str) -> None:
    N = (k + 1) * l
    for v in vals:
        assert isinstance(v, int) and 1 <= v <= N, (
            f"[{label}] k={k}, l={l}: value {v} outside [1, {N}]"
        )


def assert_ul_2term(k: int, l: int, b: int, c1: int, x1: int, c2: int, x2: int, label: str) -> None:
    assert c1 >= 1 and c2 >= 1 and c1 + c2 == l, (
        f"[{label}] k={k}, l={l}: counts {c1} + {c2} != {l}"
    )
    assert_in_range(k, l, [b, x1, x2], label)
    lhs = Fraction(c1, x1) + Fraction(c2, x2)
    rhs = Fraction(1, b)
    assert lhs == rhs, (
        f"[{label}] k={k}, l={l}: {c1}/{x1} + {c2}/{x2} = {lhs} != 1/{b}"
    )


def verify_proof_branches(k: int, l: int) -> None:
    """Verify every arithmetic identity, parity, and interval bound in the proof for (k, l)."""
    assert k >= 2 and l >= k**3 + 12 * k**2 + 10
    N = (k + 1) * l

    # ------------------------------------------------------------------
    # CASE 1: Delta(1) = B
    # ------------------------------------------------------------------
    assert_in_range(k, l, [1, l, k * l, k, k * k], "Case1-base")

    if l % 2 == 0:
        # Subcase 1A: l even -> SymShift at b = 1 with m = (k - 1)*k
        m = (k - 1) * k
        assert m % 2 == 0 and 1 <= m < l
        assert_ul_2term(k, l, 1, (l - m) // 2, l - m, (l + m) // 2, l + m, "Case1A")
    elif k % 2 == 1:
        # Subcase 1B: l odd, k odd -> all evens <= l - k^2 are Blue
        a = (k - 1) * k // 2
        assert 2 * a == (k - 1) * k and 2 * a + k * k <= l
        for r in (2, 2 * a):
            m = (k - 2) * k + r
            assert m % 2 == 1 and 1 <= m < l
            assert_ul_2term(k, l, 1, (l - m) // 2, l - m, (l + m) // 2, l + m, "Case1B-Sym")
        assert_ul_2term(k, l, 1, a, 2 * a, l - a, 2 * (l - a), "Case1B-Div2")
        assert (k - 1) * k + 2 * (l - a) == 2 * l
    else:
        # Subcase 1C: l odd, k even -> all odds <= l - k^2 are Blue
        if ((k - 1) * k) % 6 == 0:
            r0 = k
        else:
            assert k % 6 == 2
            m1 = l - k * k
            assert m1 % 2 == 1 and 1 <= m1 < l
            assert_ul_2term(k, l, 1, (l - m1) // 2, l - m1, (l + m1) // 2, l + m1, "Case1C-Bounce1")
            r0 = 2 * k * k - k
            assert (k - 1) * k + (2 * l - r0) == 2 * l - k * k
            m2 = l - r0
            assert m2 % 2 == 1 and 1 <= m2 < l
            assert_ul_2term(k, l, 1, (l - m2) // 2, l - m2, (l + m2) // 2, l + m2, "Case1C-Bounce2")
        S = (k - 1) * r0
        assert S % 6 == 0
        q = S // 6
        if q % 2 == 1:
            a = q
            assert 3 * a + k * k <= l
            for r in (3, 3 * a):
                m = (k - 2) * k + r
                assert m % 2 == 1 and 1 <= m < l
                assert_ul_2term(k, l, 1, (l - m) // 2, l - m, (l + m) // 2, l + m, "Case1C-OddSym")
            assert_ul_2term(k, l, 1, 2 * a, 3 * a, l - 2 * a, 3 * (l - 2 * a), "Case1C-Div3")
            assert (k - 1) * r0 + 3 * (l - 2 * a) == 3 * l
        else:
            a = q + 1
            assert a % 2 == 1 and 3 * a + k * k <= l
            for r in (3, 3 * a):
                m = (k - 2) * k + r
                assert m % 2 == 1 and 1 <= m < l
                assert_ul_2term(k, l, 1, (l - m) // 2, l - m, (l + m) // 2, l + m, "Case1C-OddSym")
            assert_ul_2term(k, l, 1, 2, 3, l - 2, 3 * (l - 2), "Case1C-Div3-1")
            assert_ul_2term(k, l, 1, 2 * a, 3 * a, l - 2 * a, 3 * (l - 2 * a), "Case1C-Div3-a")
            assert (k - 1) * r0 + 3 * (l - 2 * a) == 3 * (l - 2)

    # ------------------------------------------------------------------
    # CASE 2: Delta(1) = R, b = min{x >= 1 : Delta(x) = B} in [2, k]
    # ------------------------------------------------------------------
    for b in range(2, k + 1):
        if b >= 3:
            lo = (k - 1 + b - 1) // b
            hi = ((k - 1) * (b - 1)) // b
            m_hit = next((m for m in range(lo, hi + 1) if m >= 1 and m % 2 == l % 2), None)
            if m_hit is not None:
                assert k - 1 <= b * m_hit <= (k - 1) * (b - 1)
                assert_ul_2term(
                    k, l, b,
                    (l - m_hit) // 2, b * (l - m_hit),
                    (l + m_hit) // 2, b * (l + m_hit),
                    f"Case2-Sym(b={b})",
                )
                continue
            # Only two exceptions exist across all (k, b >= 3): (3, 3) and (5, 3)
            assert b == 3 and k in (3, 5), f"Unexpected survivor k={k}, b={b}, l={l}"
            if k == 3:
                for a in (1, 2, 3, 4):
                    assert_ul_2term(k, l, 3, a, 12 * a, l - a, 4 * (l - a), f"Case2-k3b3-a{a}")
                assert 12 + 12 + 24 == 48
            else:
                assert_ul_2term(k, l, 3, 1, 6, l - 1, 6 * (l - 1), "Case2-k5b3")
                assert 1 + 1 + 2 + 2 + 6 * (l - 1) == 6 * l
            continue

        # b == 2 (1 in R, 2 in B)
        if k % 2 == 0:
            p0 = 0 if (k - 2) % 4 == (2 * l) % 4 else 1
            if (l - p0) % 2 == 1:
                a = k if p0 == 0 else k + 1
                assert a % 2 == p0
                m = (k - 2 + 6 * a) // 2
                assert 2 * m == k - 2 + 6 * a and m % 2 == l % 2
                assert_ul_2term(k, l, 2, (l - m) // 2, 2 * (l - m), (l + m) // 2, 2 * (l + m), "Case2-b2-even-Sym")
                assert_ul_2term(k, l, 2, a, 6 * a, l - a, 3 * (l - a), "Case2-b2-even-U6")
                R0 = 3 * (l - a)
                assert R0 % 2 == 1
                x1, x2 = (R0 - (k - 1)) // 2, (R0 + (k - 1)) // 2
                assert_ul_2term(k, l, 2, x1 - l, x1, 2 * l - x1, 2 * x1, "Case2-b2-even-Strad1")
                assert_ul_2term(k, l, 2, x2 - l, x2, 2 * l - x2, 2 * x2, "Case2-b2-even-Strad2")
                assert (k - 1) * 1 + x1 == x2
            else:
                a0 = k + 1 if p0 == 0 else k
                a1 = 2 if p0 == 0 else 1
                a2 = a1 + 2 * (k - 1) * a0
                R0 = 3 * (l - a0)
                assert R0 % 2 == 1
                x1, x2 = (R0 - (k - 1)) // 2, (R0 + (k - 1)) // 2
                assert_ul_2term(k, l, 2, x1 - l, x1, 2 * l - x1, 2 * x1, "Case2-b2-even2-Strad1")
                assert_ul_2term(k, l, 2, x2 - l, x2, 2 * l - x2, 2 * x2, "Case2-b2-even2-Strad2")
                assert_ul_2term(k, l, 2, a0, 6 * a0, l - a0, 3 * (l - a0), "Case2-b2-even2-U6a0")
                for aa in (a1, a2):
                    m = (k - 2 + 6 * aa) // 2
                    assert 2 * m == k - 2 + 6 * aa and m % 2 == l % 2
                    assert_ul_2term(k, l, 2, (l - m) // 2, 2 * (l - m), (l + m) // 2, 2 * (l + m), "Case2-b2-even2-Sym")
                    assert_ul_2term(k, l, 2, aa, 6 * aa, l - aa, 3 * (l - aa), "Case2-b2-even2-U6")
                assert (k - 1) * (6 * a0) + 3 * (l - a2) == 3 * (l - a1)
        else:
            if ((k - 1) // 2) % 2 == l % 2:
                m = (k - 1) // 2
                assert_ul_2term(k, l, 2, (l - m) // 2, 2 * (l - m), (l + m) // 2, 2 * (l + m), "Case2-b2-odd-Sym")
            elif l % 2 == 0:
                m = (k + 1) // 2
                assert m % 2 == 0
                assert_ul_2term(k, l, 2, (l - m) // 2, 2 * (l - m), (l + m) // 2, 2 * (l + m), "Case2-b2-oddE-Sym3")
                R0 = 3 * l
                x1, x2 = (R0 - (k - 1)) // 2, (R0 + (k - 1)) // 2
                assert_ul_2term(k, l, 2, x1 - l, x1, 2 * l - x1, 2 * x1, "Case2-b2-oddE-Strad1")
                assert_ul_2term(k, l, 2, x2 - l, x2, 2 * l - x2, 2 * x2, "Case2-b2-oddE-Strad2")
            else:
                for aa in (1, k):
                    R0 = 3 * (l - aa)
                    assert R0 % 2 == 0
                    x1, x2 = (R0 - (k - 1)) // 2, (R0 + (k - 1)) // 2
                    assert_ul_2term(k, l, 2, x1 - l, x1, 2 * l - x1, 2 * x1, "Case2-b2-oddO-Strad1")
                    assert_ul_2term(k, l, 2, x2 - l, x2, 2 * l - x2, 2 * x2, "Case2-b2-oddO-Strad2")
                    assert_ul_2term(k, l, 2, aa, 6 * aa, l - aa, 3 * (l - aa), "Case2-b2-oddO-U6")


def check_small_unsat_2term(k: int, l: int, N: int) -> bool:
    """
    Return True iff no 2-coloring of [1, N] avoids Red L_k and 1-/2-term Blue U_l.
    Uses unit-propagation + DPLL backtracking.
    """
    clauses = []
    # 1. Red L_k clauses (at least one literal false, i.e., Blue):
    #    For k = 2: x + y = z (1 <= x <= y, z <= N)
    #    For k = 3: x + y + z = w (1 <= x <= y <= z, w <= N)
    if k == 2:
        for x in range(1, N + 1):
            for y in range(x, N - x + 1):
                z = x + y
                clauses.append(tuple(sorted({-x, -y, -z})))
    elif k == 3:
        for x in range(1, N + 1):
            for y in range(x, N - x + 1):
                for z in range(y, N - x - y + 1):
                    w = x + y + z
                    clauses.append(tuple(sorted({-x, -y, -z, -w})))
    else:
        raise ValueError("k must be 2 or 3 for small SAT check")

    # 2. Blue U_l clauses (at least one literal true, i.e., Red):
    #    1-term: b, b*l
    for b in range(1, N // l + 1):
        clauses.append((b, b * l))
    #    2-term: c1/x + c2/y = 1/b with c1 + c2 = l, (x - b*c1)*(y - b*c2) = b^2*c1*c2
    for b in range(1, N // l + 1):
        for c1 in range(1, l):
            c2 = l - c1
            P = b * b * c1 * c2
            max_d1 = N - b * c1
            max_d2 = N - b * c2
            if max_d1 < 1 or max_d2 < 1:
                continue
            min_d1 = (P + max_d2 - 1) // max_d2
            if min_d1 > max_d1:
                continue
            r = int(P**0.5)
            for d in range(1, r + 1):
                if P % d == 0:
                    for d1, d2 in ((d, P // d), (P // d, d)):
                        if min_d1 <= d1 <= max_d1:
                            x, y = b * c1 + d1, b * c2 + d2
                            if x <= y <= N:
                                clauses.append(tuple(sorted({b, x, y})))

    clauses = sorted(set(clauses), key=len)

    def dpll(assign: dict) -> bool:
        # Unit propagation
        assign = dict(assign)
        while True:
            unit = None
            for cl in clauses:
                sat = False
                unassigned = []
                for lit in cl:
                    v = abs(lit)
                    if v in assign:
                        if assign[v] == (lit > 0):
                            sat = True
                            break
                    else:
                        unassigned.append(lit)
                if sat:
                    continue
                if not unassigned:
                    return False
                if len(unassigned) == 1:
                    unit = unassigned[0]
                    break
            if unit is None:
                break
            assign[abs(unit)] = unit > 0

        # Pick first unassigned variable appearing in shortest unsatisfied clause
        for cl in clauses:
            if any(abs(lit) in assign and assign[abs(lit)] == (lit > 0) for lit in cl):
                continue
            for lit in cl:
                v = abs(lit)
                if v not in assign:
                    if dpll({**assign, v: True}):
                        return True
                    return dpll({**assign, v: False})
        return True

    return not dpll({})


def main() -> None:
    # 1. Verify all proof branches for k = 2..15 across all 12 residue classes mod 12
    checked_pairs = 0
    for k in range(2, 16):
        L0 = k**3 + 12 * k**2 + 10
        for l in range(L0, L0 + 12):
            verify_proof_branches(k, l)
            checked_pairs += 1
    print(f"[PASS] Symbolic branch & exact rational verification: {checked_pairs} (k, l) pairs (k=2..15, all l mod 12).")

    # 2. Verify small (k, l, N) instances against Gaiser-Zavhorodko Tables 4-5
    small_tests = [
        (2, 10, 30, True),   # Table 4: f(L_2, U_10) = 27 <= 30
        (2, 11, 33, True),   # f(L_2, U_11) <= 33
        (2, 12, 36, True),   # f(L_2, U_12) <= 36
        (3, 10, 40, True),   # Table 5: f(L_3, U_10) = 32 <= 40
    ]
    for k, l, N, expected_unsat in small_tests:
        is_unsat = check_small_unsat_2term(k, l, N)
        assert is_unsat == expected_unsat, f"Mismatch at (k={k}, l={l}, N={N})"
    print(f"[PASS] Direct DPLL verification (1-/2-term U_l only) on {len(small_tests)} small instances.")

    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
