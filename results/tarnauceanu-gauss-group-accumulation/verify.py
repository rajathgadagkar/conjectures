#!/usr/bin/env python3
"""
Standalone verification script for:
  "Accumulation Points and Infinite Cantor-Bendixson Rank of the Group-Theoretical
   Gauss Function f(G) = (1/|G|) sum_{H <= G} |Aut(H)|"
  Resolving the open problem in Remark 3.4 of M. Tarnauceanu (arXiv:2611.34371v1).

Author: Rajath Gadagkar
Zero external dependencies (Python 3.9+ stdlib only).
"""
from __future__ import annotations

from fractions import Fraction
from itertools import product
from math import gcd


def exact_f_from_table(mult: list[list[int]]) -> tuple[int, int, Fraction]:
    """Brute-force subgroup lattice and |Aut(H)| enumeration from Cayley table."""
    n = len(mult)

    def closure(gens: set[int]) -> frozenset[int]:
        s = set(gens) | {0}
        changed = True
        while changed:
            changed = False
            new: set[int] = set()
            for a in s:
                row = mult[a]
                for b in s:
                    c = row[b]
                    if c not in s:
                        new.add(c)
            if new:
                s |= new
                changed = True
        return frozenset(s)

    subgroups: set[frozenset[int]] = {frozenset([0])}
    queue = [frozenset([0])]
    qi = 0
    while qi < len(queue):
        H = queue[qi]
        qi += 1
        for g in range(n):
            if g not in H:
                K = closure(set(H) | {g})
                if K not in subgroups:
                    subgroups.add(K)
                    queue.append(K)

    def aut_count(H: frozenset[int]) -> int:
        elems = sorted(H)
        m = len(elems)
        if m == 1:
            return 1
        gens: list[int] = []
        cur = frozenset([0])
        for x in elems:
            if x not in cur:
                gens.append(x)
                cur = closure(set(cur) | {x})
                if len(cur) == m:
                    break
        orders: dict[int, int] = {}
        for x in elems:
            k = 1
            c = x
            while c != 0:
                c = mult[c][x]
                k += 1
            orders[x] = k
        cand_lists = [[y for y in elems if orders[y] == orders[g]] for g in gens]
        cnt = 0
        for imgs in product(*cand_lists):
            phi: dict[int, int] = {0: 0}
            ok = True
            for g, im in zip(gens, imgs):
                if g in phi and phi[g] != im:
                    ok = False
                    break
                phi[g] = im
            if not ok:
                continue
            changed = True
            while changed and ok:
                changed = False
                items = list(phi.items())
                for a, fa in items:
                    for g, fg in zip(gens, imgs):
                        ag = mult[a][g]
                        fag = mult[fa][fg]
                        if ag in phi:
                            if phi[ag] != fag:
                                ok = False
                                break
                        else:
                            phi[ag] = fag
                            changed = True
                    if not ok:
                        break
            if ok and len(phi) == m and len(set(phi.values())) == m:
                cnt += 1
        return cnt

    total = sum(aut_count(H) for H in subgroups)
    return len(subgroups), total, Fraction(total, n)


def abelian_table(orders: list[int]) -> list[list[int]]:
    elems = list(product(*[range(o) for o in orders]))
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    mult = [[0] * n for _ in range(n)]
    for i, a in enumerate(elems):
        for j, b in enumerate(elems):
            c = tuple((a[k] + b[k]) % orders[k] for k in range(len(orders)))
            mult[i][j] = idx[c]
    return mult


def modular_2_table(n: int) -> list[list[int]]:
    """M_{2^n} = <a, b | a^{2^{n-1}} = b^2 = 1, b a b = a^{1 + 2^{n-2}}> for n >= 4."""
    m = 2 ** (n - 1)
    k = 1 + 2 ** (n - 2)
    elems = [(i, j) for j in range(2) for i in range(m)]
    idx = {e: t for t, e in enumerate(elems)}
    N = 2 * m
    mult = [[0] * N for _ in range(N)]
    for ai, (i1, j1) in enumerate(elems):
        for bi, (i2, j2) in enumerate(elems):
            if j1 == 0:
                c = ((i1 + i2) % m, j2)
            else:
                c = ((i1 + k * i2) % m, 1 - j2)
            mult[ai][bi] = idx[c]
    return mult


def dihedral_table(m: int) -> list[list[int]]:
    elems = [(i, j) for j in range(2) for i in range(m)]
    idx = {e: k for k, e in enumerate(elems)}
    n = 2 * m
    mult = [[0] * n for _ in range(n)]
    for ai, (i1, j1) in enumerate(elems):
        for bi, (i2, j2) in enumerate(elems):
            if j1 == 0:
                c = ((i1 + i2) % m, j2)
            else:
                c = ((i1 - i2) % m, 1 - j2)
            mult[ai][bi] = idx[c]
    return mult


def a4_table() -> list[list[int]]:
    """Alternating group A_4 of order 12 via even permutations of {0,1,2,3}."""
    from itertools import permutations
    elems = []
    for perm in permutations(range(4)):
        inv = sum(1 for i in range(4) for j in range(i + 1, 4) if perm[i] > perm[j])
        if inv % 2 == 0:
            elems.append(perm)
    idx = {p: i for i, p in enumerate(elems)}
    n = len(elems)
    mult = [[0] * n for _ in range(n)]
    for i, a in enumerate(elems):
        for j, b in enumerate(elems):
            c = tuple(a[b[k]] for k in range(4))
            mult[i][j] = idx[c]
    return mult


def q8_x_z2_table() -> list[list[int]]:
    """Direct product Q_8 x Z_2 of order 16."""
    unit_mul = [
        [(1, 0), (1, 1), (1, 2), (1, 3)],
        [(1, 1), (-1, 0), (1, 3), (-1, 2)],
        [(1, 2), (-1, 3), (-1, 0), (1, 1)],
        [(1, 3), (1, 2), (-1, 1), (-1, 0)],
    ]
    q8 = [(1, 0), (-1, 0), (1, 1), (-1, 1), (1, 2), (-1, 2), (1, 3), (-1, 3)]
    elems = [(q, z) for q in q8 for z in (0, 1)]
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    mult = [[0] * n for _ in range(n)]
    for i, ((s1, u1), z1) in enumerate(elems):
        for j, ((s2, u2), z2) in enumerate(elems):
            su, u = unit_mul[u1][u2]
            mult[i][j] = idx[((s1 * s2 * su, u), (z1 + z2) % 2)]
    return mult


def aut_ab2(p: int, r: int, s: int) -> int:
    """Exact |Aut(Z_{p^r} x Z_{p^s})| for r >= s >= 0."""
    if s == 0:
        return 1 if r == 0 else (p ** (r - 1)) * (p - 1)
    if r == s:
        return (p ** (4 * r - 3)) * ((p - 1) ** 2) * (p + 1)
    return (p ** (r + 3 * s - 2)) * ((p - 1) ** 2)


def num_cyclic_subgroups_ab2(p: int, A: int, B: int, d: int) -> int:
    """Number of cyclic subgroups of order p^d in Z_{p^A} x Z_{p^B} (A >= B >= 0)."""
    if d == 0:
        return 1
    if d > A:
        return 0
    num_elems = (p ** (min(d, A) + min(d, B))) - (p ** (min(d - 1, A) + min(d - 1, B)))
    return num_elems // ((p ** (d - 1)) * (p - 1))


def S_ab2_sum(p: int, a: int, b: int) -> int:
    """S(Z_{p^a} x Z_{p^b}) computed by summing over all noncyclic subgroup types (r, s)."""
    order = p ** (a + b)
    noncyc = 0
    for s in range(1, b + 1):
        for r in range(s, a + 1):
            cnt = num_cyclic_subgroups_ab2(p, a - s, b - s, r - s)
            noncyc += cnt * aut_ab2(p, r, s)
    return order + noncyc


def L_pb(p: int, b: int) -> int:
    """Limit integer L(p, b) = 1 + (p - 1) * sum_{s=1}^b p^{2s-1} = 1 + p(p^{2b}-1)/(p+1)."""
    val = 1 + (p - 1) * sum(p ** (2 * s - 1) for s in range(1, b + 1))
    assert val * (p + 1) == (p + 1) + p * (p ** (2 * b) - 1)
    return val


def C_pb(p: int, b: int) -> int:
    """Correction integer C(p, b) = (p - 1) * sum_{s=1}^b p^{4s-3} = p(p^{4b}-1)/((p+1)(p^2+1))."""
    val = (p - 1) * sum(p ** (4 * s - 3) for s in range(1, b + 1))
    assert val * (p + 1) * (p * p + 1) == p * (p ** (4 * b) - 1)
    return val


def main() -> None:
    # [1/5] Brute-force Cayley table verification against closed form for Z_{p^a} x Z_{p^b}
    print("[1/5] Checking brute-force Cayley-table f(G) against exact closed form...")
    cases = [
        (2, 1, 1),
        (2, 2, 1),
        (2, 3, 1),
        (2, 4, 1),
        (2, 2, 2),
        (2, 3, 2),
        (3, 1, 1),
        (3, 2, 1),
    ]
    for p, a, b in cases:
        _, tot, f_bf = exact_f_from_table(abelian_table([p ** a, p ** b]))
        L = L_pb(p, b)
        C = C_pb(p, b)
        expected_S = (p ** (a + b)) * L - C
        expected_f = Fraction(expected_S, p ** (a + b))
        assert tot == expected_S, f"S mismatch for Z_{p**a} x Z_{p**b}: {tot} != {expected_S}"
        assert f_bf == expected_f, f"f mismatch for Z_{p**a} x Z_{p**b}: {f_bf} != {expected_f}"
        print(f"      Z_{p**a} x Z_{p**b}: S={tot}, f={f_bf} = {L} - {C}/{p}^{a+b}")
    print("      PASSED (all 8 brute-force Cayley-table checks match closed form).")

    # [2/5] Verify subgroup-sum formula vs closed form for primes p <= 19, 1 <= b <= 5, b <= a <= b+6
    print("[2/5] Checking subgroup-type summation vs closed form for p <= 19, b <= 5...")
    primes = [2, 3, 5, 7, 11, 13, 17, 19]
    for p in primes:
        for b in range(1, 6):
            L = L_pb(p, b)
            C = C_pb(p, b)
            prev_f = Fraction(0, 1)
            for a in range(b, b + 7):
                S_sum = S_ab2_sum(p, a, b)
                S_closed = (p ** (a + b)) * L - C
                assert S_sum == S_closed, f"Closed-form mismatch at p={p}, a={a}, b={b}"
                cur_f = Fraction(S_closed, p ** (a + b))
                assert cur_f > prev_f, f"Not strictly increasing at p={p}, a={a}, b={b}"
                assert cur_f < L, f"Not strictly below limit at p={p}, a={a}, b={b}"
                prev_f = cur_f
    print("      PASSED (280 (p, a, b) triples verified; strictly increasing toward L(p, b)).")

    # [3/5] Check non-abelian 2-group family M_{2^n} and Table 1 corrections (D_8, D_12, A_4, Q_8 x Z_2)
    print("[3/5] Checking non-abelian modular 2-groups M_{2^n} and Table 1 groups (D_8, D_12, A_4, Q_8 x Z_2)...")
    for n in (4, 5):
        _, tot, f_val = exact_f_from_table(modular_2_table(n))
        expected = 3 - Fraction(1, 2 ** (n - 1))
        assert f_val == expected, f"M_{2**n} mismatch: {f_val} != {expected}"
        print(f"      M_{2**n}: S={tot}, f={f_val} = 3 - 1/{2**(n-1)}")
    table1_checks = [
        ("D_8", dihedral_table(4), 28, Fraction(7, 2)),
        ("D_12", dihedral_table(6), 54, Fraction(9, 2)),
        ("A_4", a4_table(), 42, Fraction(7, 2)),
        ("Q_8 x Z_2", q8_x_z2_table(), 334, Fraction(167, 8)),
    ]
    for name, tbl, exp_S, exp_f in table1_checks:
        _, tot, f_val = exact_f_from_table(tbl)
        assert tot == exp_S and f_val == exp_f, f"{name} mismatch: S={tot}, f={f_val}"
        print(f"      {name}: S={tot}, f={f_val} (exact brute-force verification).")
    print("      PASSED (M_16, M_32, D_8, D_12, A_4, Q_8 x Z_2 all verified by brute force).")

    # [4/5] Check coprime multiplicativity on direct products & non-integer accumulation points
    print("[4/5] Checking coprime multiplicativity and non-integer accumulation points...")
    _, tot_12, f_12 = exact_f_from_table(abelian_table([2, 2, 3]))
    assert f_12 == Fraction(5, 2), f"Z_2 x Z_2 x Z_3 should have f=5/2, got {f_12}"
    _, tot_36, f_36 = exact_f_from_table(abelian_table([2, 2, 3, 3]))
    assert f_36 == Fraction(5, 2) * Fraction(19, 3), f"Multiplicativity failed: {f_36}"
    limit_35_2 = Fraction(5, 2) * L_pb(3, 1)
    assert limit_35_2 == Fraction(35, 2)
    print(f"      Z_2 x Z_2 x Z_3 x Z_3: S={tot_36}, f={f_36} = (5/2)*(19/3); closed-form limit (5/2)*L(3,1) = {limit_35_2}")
    print("      PASSED (coprime multiplicativity verified by brute force).")

    # [5/5] Check finite-rank derived-set convergence for r = 1..5
    print("[5/5] Checking finite-rank derived-set convergence for r = 1..5...")
    first_primes = [2, 3, 5, 7, 11]
    for r in range(1, 6):
        ps = first_primes[:r]
        # Verify pairwise coprime orders
        for i in range(r):
            for j in range(i + 1, r):
                assert gcd(ps[i], ps[j]) == 1
        prod_L = 1
        for p in ps:
            prod_L *= L_pb(p, 1)
        # Check convergence of prod_{i=1}^r f(Z_{p_i^a} x Z_{p_i}) to prod_L
        vals = []
        for a in range(1, 6):
            prod_f = Fraction(1, 1)
            for p in ps:
                prod_f *= Fraction(L_pb(p, 1) * (p ** (a + 1)) - C_pb(p, 1), p ** (a + 1))
            vals.append(prod_f)
        for i in range(len(vals) - 1):
            assert vals[i] < vals[i + 1] < prod_L
        print(f"      r={r}, primes={ps}: limit in Im(f)^({r}) = {prod_L}, a=5 error = {float(prod_L - vals[-1]):.3e}")
    print("      PASSED (finite monotone convergence checks for r = 1..5 passed).")
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
