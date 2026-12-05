#!/usr/bin/env python3
"""
Independent verifier for the proof of Esther Notik's Conjecture (arXiv:2611.22656v1,
Section 7, Nov 17, 2026) on chamber uniqueness of Singer Golomb rulers.

Checks (zero third-party dependencies, exact integer / Fraction arithmetic only):
  1. Constructs Singer (q, m+1, 1) perfect difference sets over GF(m^3) for all
     prime powers m <= 29 (16 prime powers, including non-prime fields 4, 8, 9,
     16, 25, 27) and verifies the perfect-difference-set property directly.
  2. For every prime power m <= 19 and EVERY coprime multiplier t (with gcd(t, q) = 1),
     plus canonical representatives for m in {23, 25, 27, 29}, cuts t*D at its largest
     cyclic gap G and verifies:
       - unique largest gap (g_int <= G - 1 and G not in Delta(a)),
       - complete prefix {1, 2, ..., G - 1} subset Delta(a),
       - exact closed-form positive integer dual certificate y_r = #{t : g_t^* >= r}:
           y_r >= 1 for all 1 <= r <= g_int,
           sum_r y_r * A_r = (1, 1, ..., 1),
           sum_r y_r = L = q - G,
           support rows {A_1, ..., A_{g_int}} span all n - 1 standard basis vectors.
  3. Verifies exact sharpness for non-largest-gap cuts: whenever a Singer difference
     set is cut at any gap g < G, the prefix {1, ..., g_int} is missing g, and exhibits
     an explicit n = 12 (m = 11, q = 133) non-largest-gap Singer cut whose chamber
     admits a strictly shorter half-integral real 1-separated ruler.
  4. Verifies the general Gap-Complete Uniqueness Theorem on non-Singer optimal
     Golomb rulers (n = 2..10, including n = 7, 8, 9 where n-1 is not a prime power
     or Singer is not globally optimal).
"""

from fractions import Fraction
from math import gcd
import sys


# ---------------------------------------------------------------------------
# Minimal exact finite field GF(p^e) arithmetic (stdlib only)
# ---------------------------------------------------------------------------

def poly_trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def poly_add_mod(a, b, p):
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(res)


def poly_mul_mod(a, b, mod_poly, p):
    deg = len(mod_poly) - 1
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    res[i + j] = (res[i + j] + x * y) % p
    for i in range(len(res) - 1, deg - 1, -1):
        c = res[i]
        if c:
            for j in range(deg + 1):
                res[i - deg + j] = (res[i - deg + j] - c * mod_poly[j]) % p
    return res[:deg]


def poly_pow_mod(base, exp, mod_poly, p):
    deg = len(mod_poly) - 1
    res = [1] + [0] * (deg - 1)
    b = base[:]
    while exp > 0:
        if exp & 1:
            res = poly_mul_mod(res, b, mod_poly, p)
        b = poly_mul_mod(b, b, mod_poly, p)
        exp >>= 1
    return res


def prime_factors(n):
    fs = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            fs.add(d)
            n //= d
        d += 1
    if n > 1:
        fs.add(n)
    return fs


def find_primitive_poly(p, deg):
    """Find a monic primitive polynomial of degree `deg` over F_p."""
    order = p ** deg - 1
    pfs = prime_factors(order)
    x = [0, 1] + [0] * (deg - 2) if deg >= 2 else [0]

    # Enumerate candidate monic polynomials of degree `deg`
    def gen_coeffs(idx, cur):
        if idx == deg:
            yield cur + [1]
            return
        start = 1 if idx == 0 else 0
        for c in range(start, p):
            yield from gen_coeffs(idx + 1, cur + [c])

    one = [1] + [0] * (deg - 1)
    for mod_poly in gen_coeffs(0, []):
        # Check x^order == 1 and x^(order // r) != 1 for all prime factors r of order
        if poly_pow_mod(x, order, mod_poly, p) != one:
            continue
        ok = True
        for r in pfs:
            if poly_pow_mod(x, order // r, mod_poly, p) == one:
                ok = False
                break
        if ok:
            return mod_poly
    raise RuntimeError(f"No primitive polynomial found for GF({p}^{deg})")


def construct_singer_difference_set(p, e):
    """
    Construct a Singer (q, m+1, 1) difference set for m = p^e, q = m^2 + m + 1.
    Uses a primitive polynomial of degree 3e over F_p and the F_m-hyperplane
    {alpha^j : Tr_{GF(m^3)/GF(m)}(alpha^j) = 0} (computed directly via the
    F_m-trace x + x^m + x^{m^2} = 0 in GF(p^{3e})).
    """
    m = p ** e
    q = m * m + m + 1
    deg = 3 * e
    mod_poly = find_primitive_poly(p, deg)
    x = [0, 1] + [0] * (deg - 2)
    zero = [0] * deg

    cur = [1] + [0] * (deg - 1)
    D = []
    for j in range(q):
        # Compute Tr_{GF(m^3)/GF(m)}(cur) = cur + cur^m + cur^{m^2}
        t1 = cur
        t2 = poly_pow_mod(cur, m, mod_poly, p)
        t3 = poly_pow_mod(t2, m, mod_poly, p)
        tr = [(t1[k] + t2[k] + t3[k]) % p for k in range(deg)]
        if tr == zero:
            D.append(j)
        cur = poly_mul_mod(cur, x, mod_poly, p)

    assert len(D) == m + 1, f"Expected {m+1} elements, got {len(D)}"
    # Direct verification of (q, m+1, 1) perfect difference set property
    diffs = set()
    for a in D:
        for b in D:
            if a != b:
                diffs.add((a - b) % q)
    assert len(diffs) == q - 1, f"Not a perfect difference set for m={m}"
    return q, sorted(D)


def cut_at_gap(q, D, gap_idx):
    """Cut cyclic set D mod q at the gap between D[gap_idx] and D[(gap_idx+1)%n]."""
    D = sorted(D)
    n = len(D)
    start = D[(gap_idx + 1) % n]
    ruler = sorted((x - start) % q for x in D)
    gap_len = (D[(gap_idx + 1) % n] - D[gap_idx]) % q
    return ruler, gap_len


def cut_at_largest_gap(q, D):
    D = sorted(D)
    n = len(D)
    gaps = [(D[(i + 1) % n] - D[i]) % q for i in range(n)]
    G = max(gaps)
    assert gaps.count(G) == 1, "Largest gap is not unique!"
    idx = gaps.index(G)
    return cut_at_gap(q, D, idx)


def verify_gap_complete_and_dual(ruler, expected_G=None):
    """
    Verify:
      - ruler is a valid integer Golomb ruler with 0 = a_0 < a_1 < ... < a_{n-1},
      - prefix {1, ..., g_int} subset Delta(a) (and {1, ..., G-1} if expected_G given),
      - explicit dual certificate y_r = #{t : g_t^* >= r} (1 <= r <= g_int) satisfies:
          y_r >= 1, sum_r y_r * A_r = (1, ..., 1), sum_r y_r = L,
          and {A_1, ..., A_{g_int}} has full rank n - 1 (spanning every e_t).
    """
    n = len(ruler)
    k = n - 1
    assert ruler[0] == 0
    for i in range(k):
        assert ruler[i] < ruler[i + 1]

    diff_to_pair = {}
    for i in range(n):
        for j in range(i + 1, n):
            d = ruler[j] - ruler[i]
            assert d not in diff_to_pair, f"Duplicate difference {d}"
            diff_to_pair[d] = (i, j)

    int_gaps = [ruler[i + 1] - ruler[i] for i in range(k)]
    g_int = max(int_gaps)

    if expected_G is not None:
        assert g_int <= expected_G - 1, f"g_int={g_int} >= G={expected_G}"
        assert expected_G not in diff_to_pair, f"G={expected_G} unexpectedly in Delta(a)"
        for d in range(1, expected_G):
            assert d in diff_to_pair, f"Missing prefix difference {d} < G={expected_G}"

    for d in range(1, g_int + 1):
        assert d in diff_to_pair, f"Missing prefix difference {d} <= g_int={g_int}"

    # Construct explicit positive integer dual certificate y_r = #{t : g_t^* >= r}
    y = [sum(1 for g in int_gaps if g >= r) for r in range(1, g_int + 1)]
    assert all(yr >= 1 for yr in y)

    # Check dual feasibility: sum_{r=1}^{g_int} y_r * A_r = (1, 1, ..., 1)
    lhs = [0] * k
    for r in range(1, g_int + 1):
        i, j = diff_to_pair[r]
        for t in range(i, j):
            lhs[t] += y[r - 1]
        if r >= 2:
            i0, j0 = diff_to_pair[r - 1]
            for t in range(i0, j0):
                lhs[t] -= y[r - 1]
    assert lhs == [1] * k, f"Dual feasibility failed: {lhs}"

    # Check dual objective equals primal length
    assert sum(y) == ruler[-1], f"Dual objective {sum(y)} != length {ruler[-1]}"

    # Check full rank n - 1: for each gap t, sum_{r=1}^{g_t^*} A_r = e_t
    for t in range(k):
        gt = int_gaps[t]
        vec = [0] * k
        for r in range(1, gt + 1):
            i, j = diff_to_pair[r]
            for u in range(i, j):
                vec[u] += 1
            if r >= 2:
                i0, j0 = diff_to_pair[r - 1]
                for u in range(i0, j0):
                    vec[u] -= 1
        expected = [1 if u == t else 0 for u in range(k)]
        assert vec == expected, f"Span check failed for e_{t}: {vec}"

    return g_int, sum(y)


def verify_real_ruler_in_chamber(int_ruler, real_ruler):
    """Verify with exact Fraction arithmetic that real_ruler is in the chamber of int_ruler."""
    n = len(int_ruler)
    assert len(real_ruler) == n and real_ruler[0] == 0
    # Order pairs by int_ruler differences
    pairs = sorted(
        [(i, j) for i in range(n) for j in range(i + 1, n)],
        key=lambda ij: int_ruler[ij[1]] - int_ruler[ij[0]],
    )
    prev = Fraction(0)
    for idx, (i, j) in enumerate(pairs):
        cur = real_ruler[j] - real_ruler[i]
        if idx == 0:
            assert cur >= 1, f"Smallest diff {cur} < 1"
        else:
            assert cur - prev >= 1, f"Chamber gap {cur - prev} < 1 at index {idx}"
        prev = cur
    return real_ruler[-1]


def main():
    # ------------------------------------------------------------------
    # [1/4] Construct Singer difference sets for all prime powers m <= 29
    # ------------------------------------------------------------------
    prime_powers = [
        (2, 1), (3, 1), (2, 2), (5, 1), (7, 1), (2, 3), (3, 2),
        (11, 1), (13, 1), (2, 4), (17, 1), (19, 1), (23, 1),
        (5, 2), (3, 3), (29, 1),
    ]
    print(f"[1/4] Constructing Singer (q, m+1, 1) difference sets for all {len(prime_powers)} prime powers m <= 29...")
    singer_sets = {}
    for p, e in prime_powers:
        m = p ** e
        q, D = construct_singer_difference_set(p, e)
        singer_sets[m] = (q, D)
    print(f"      PASSED (all {len(prime_powers)} prime powers m = 2..29, up to n = 30 marks, q = 871).")

    # ------------------------------------------------------------------
    # [2/4] Verify prefix completeness & explicit dual certificate across
    #       ALL coprime multipliers t for m <= 19 and canonical t for m <= 29
    # ------------------------------------------------------------------
    print("[2/4] Checking prefix completeness & closed-form integer dual certificate on Singer rulers...")
    total_rulers_checked = 0
    for m, (q, D) in singer_sets.items():
        if m <= 19:
            multipliers = [t for t in range(1, q) if gcd(t, q) == 1]
        else:
            multipliers = [1, 2, 3, 5, 7]
            multipliers = [t for t in multipliers if gcd(t, q) == 1]

        seen = set()
        for t in multipliers:
            tD = sorted((t * x) % q for x in D)
            ruler, G = cut_at_largest_gap(q, tD)
            key = tuple(ruler)
            if key in seen:
                continue
            seen.add(key)
            verify_gap_complete_and_dual(ruler, expected_G=G)
            total_rulers_checked += 1
    print(f"      PASSED ({total_rulers_checked} distinct Singer rulers across m <= 29 certified with exact dual y_r).")

    # ------------------------------------------------------------------
    # [3/4] Sharpness: every non-largest-gap cut violates prefix completeness,
    #       and explicit n = 12 non-largest-gap Singer cut has shorter real ruler
    # ------------------------------------------------------------------
    print("[3/4] Checking sharpness on non-largest-gap cuts and n = 12 non-integral chamber optimum...")
    non_largest_checked = 0
    for m in [2, 3, 4, 5, 7, 8, 9, 11]:
        q, D = singer_sets[m]
        n = len(D)
        gaps = [(D[(i + 1) % n] - D[i]) % q for i in range(n)]
        G = max(gaps)
        for idx, g in enumerate(gaps):
            if g < G:
                ruler, _ = cut_at_gap(q, D, idx)
                diffs = {ruler[j] - ruler[i] for i in range(n) for j in range(i + 1, n)}
                int_gaps = [ruler[i + 1] - ruler[i] for i in range(n - 1)]
                assert max(int_gaps) == G
                assert g not in diffs, f"Expected cut gap g={g} missing from Delta(a)"
                assert g < max(int_gaps)
                non_largest_checked += 1

    # Find an explicit n = 12 (m = 11, q = 133) non-largest-gap Singer cut where
    # a strictly shorter half-integral real ruler exists in its chamber.
    # Specifically, if gap t has length g_t^* > g_cut, try shifting x_i by -1/2 for i > t
    # or check a known simple perturbation across multipliers of m = 11.
    q11, D11 = singer_sets[11]
    found_shorter = None
    for t in range(1, q11):
        if gcd(t, q11) != 1 or found_shorter is not None:
            continue
        tD = sorted((t * x) % q11 for x in D11)
        gaps = [(tD[(i + 1) % 12] - tD[i]) % q11 for i in range(12)]
        G = max(gaps)
        for idx, g in enumerate(gaps):
            if g == G:
                continue
            ruler, _ = cut_at_gap(q11, tD, idx)
            # Test simple single-gap shrinkage: shrink the unique gap of length G by 1/2
            int_gaps = [ruler[i + 1] - ruler[i] for i in range(11)]
            pos_G = int_gaps.index(G)
            cand = [Fraction(ruler[i]) - (Fraction(1, 2) if i > pos_G else Fraction(0)) for i in range(12)]
            try:
                L_real = verify_real_ruler_in_chamber(ruler, cand)
                if L_real < ruler[-1]:
                    found_shorter = (t, g, G, ruler, cand, L_real)
                    break
            except AssertionError:
                pass

    assert found_shorter is not None, "Expected a shorter real ruler in a non-largest-gap m=11 Singer cut"
    t_ex, g_ex, G_ex, r_ex, c_ex, L_real = found_shorter
    print(f"      PASSED ({non_largest_checked} non-largest cuts all miss g < G; explicit m=11 cut at g={g_ex} < G={G_ex} shrinks length {r_ex[-1]} -> {L_real}).")

    # ------------------------------------------------------------------
    # [4/4] General Gap-Complete Theorem on non-Singer optimal Golomb rulers
    # ------------------------------------------------------------------
    print("[4/4] Checking Gap-Complete Uniqueness Theorem on non-Singer optimal Golomb rulers...")
    optimal_rulers = {
        3: [0, 1, 3],
        4: [0, 1, 4, 6],
        5: [0, 1, 4, 9, 11],
        6: [0, 1, 4, 10, 12, 17],
        7: [0, 1, 4, 10, 18, 23, 25],
        8: [0, 1, 4, 9, 15, 22, 32, 34],
        9: [0, 1, 5, 12, 25, 27, 35, 41, 44],
        10: [0, 1, 6, 10, 23, 26, 34, 41, 53, 55],
    }
    gap_complete_opt = []
    for n_m, r in optimal_rulers.items():
        diffs = {r[j] - r[i] for i in range(n_m) for j in range(i + 1, n_m)}
        g_int = max(r[i + 1] - r[i] for i in range(n_m - 1))
        if all(d in diffs for d in range(1, g_int + 1)):
            verify_gap_complete_and_dual(r)
            gap_complete_opt.append(n_m)
    print(f"      PASSED (optimal rulers for n in {gap_complete_opt} are gap-complete and certified by exact dual y_r).")
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
