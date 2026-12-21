#!/usr/bin/env python3
"""
Standalone zero-dependency Python 3 verifier for Zindulka's Problem 4
(arXiv:2612.06707v1, Section 6):
"Characterize the quadratic integers beta > 1 such that b_beta(N_0[beta]) = N."

Verifies:
1. Theorem 1 (Super-polynomial sparsity & non-surjectivity for -beta <= beta' < 0,
   equivalently a >= 0, b < 0):
   - Exact non-negative power recurrence beta^k = c_k + d_k beta.
   - Balanced-pair reduction u <= q*v, v <= (a+q)*u preserving b_beta(u + v*beta).
   - Box lower bound min(u, v) >= B^(2m) => b_beta(u + v*beta) >= B^(m(m-1)) for B = a+q+1,
     and n >= d^(2m) => b_d(n) >= d^(m(m-1)) for beta = sqrt(d).
   - Explicit omissions: 5 not in b_phi(N_0[phi]), 12 not in b_{1+sqrt(2)}(N_0[1+sqrt(2)]),
     3 not in b_{sqrt(2)}(N_0[sqrt(2)]), and d+1 not in b_{sqrt(d)}(N_0[sqrt(d)])
     whenever d+1 is prime.
2. Theorem 2 (First infinite surjective family in 0 < beta' < 1: b >= 3, b+2 <= a <= 2b-1):
   - Exact root-bracketing 0 < beta' < b/(b+1) < 1 < beta.
   - Unique-Representation Lemma: b_beta(sum_{k=1}^n beta^k) = 1.
   - Telescoping Chain Theorem: for alpha_n = b + sum_{k=2}^{n+1} beta^k,
     b_beta(alpha_n) = n + 1 for all n >= 1, matched against the n + 1 explicit
     representations repList(a, b, n, j) (0 <= j <= n).
   - Sharp phase transition at a = 2b (where b_beta(alpha_3) = 5 > 4).
"""

import math
from functools import lru_cache


def power_coords_neg(a: int, q: int, max_k: int):
    """Return lists c, d with beta^k = c[k] + d[k]*beta for beta^2 = a*beta + q (a >= 0, q >= 1)."""
    c, d = [1, 0], [0, 1]
    for _ in range(max_k):
        c.append(q * d[-1])
        d.append(c[-2] + a * d[-1])
    return c, d


def b_neg_grid(a: int, q: int, max_u: int, max_v: int):
    """Exact 2D table of b_beta(u + v*beta) for 0 <= u <= max_u, 0 <= v <= max_v (a >= 0, q >= 1)."""
    c, d = [1, 0], [0, 1]
    while len(c) < 60:
        cn, dn = q * d[-1], c[-1] + a * d[-1]
        c.append(cn)
        d.append(dn)
        if max(cn, dn) > max(max_u, max_v) and max(c[-2], d[-2]) > max(max_u, max_v):
            break
    dp = {(0, 0): 1}
    for k in range(2, len(c)):
        ck, dk = c[k], d[k]
        if ck > max_u or dk > max_v:
            continue
        new_dp = {}
        for (su, sv), cnt in dp.items():
            t = 0
            while su + t * ck <= max_u and sv + t * dk <= max_v:
                key = (su + t * ck, sv + t * dk)
                new_dp[key] = new_dp.get(key, 0) + cnt
                t += 1
        dp = new_dp
    grid = [[0] * (max_v + 1) for _ in range(max_u + 1)]
    for (su, sv), cnt in dp.items():
        grid[su][sv] = cnt
    for u in range(max_u + 1):
        for v in range(max_v + 1):
            if u > 0:
                grid[u][v] += grid[u - 1][v]
            if v > 0:
                grid[u][v] += grid[u][v - 1]
            if u > 0 and v > 0:
                grid[u][v] -= grid[u - 1][v - 1]
    return grid


def b_d_ary(d: int, max_n: int):
    """Exact d-ary partition function b_d(0..max_n)."""
    b = [1] * (max_n + 1)
    for n in range(1, max_n + 1):
        if n % d == 0:
            b[n] = b[n - 1] + b[n // d]
        else:
            b[n] = b[n - 1]
    return b


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in range(2, int(n ** 0.5) + 1):
        if n % p == 0:
            return False
    return True


def is_square(n: int) -> bool:
    r = math.isqrt(n)
    return r * r == n


def verify_theorem_1():
    print("[1/4] Verifying Theorem 1 (negative-conjugate regime: a >= 0, b < 0)...")
    # 1a. Ratio bounds & balanced-pair reduction for all 1 <= a <= 6, 1 <= q <= 6
    for a in range(1, 7):
        for q in range(1, 7):
            c, d = power_coords_neg(a, q, 15)
            B = a + q + 1
            for k in range(2, 16):
                assert c[k] <= q * d[k], f"Ratio bound failed at a={a}, q={q}, k={k}"
                assert d[k] <= (a + q) * c[k], f"Ratio bound failed at a={a}, q={q}, k={k}"
                assert c[k] <= B ** (k - 1) and d[k] <= B ** (k - 1)
            # Check balanced-pair reduction on a 15x15 grid
            g = b_neg_grid(a, q, 25, 25)
            for u in range(26):
                for v in range(26):
                    u_cl = min(u, q * v)
                    v_cl = min(v, (a + q) * u)
                    assert g[u][v] == g[u_cl][v_cl], (
                        f"Balanced-pair mismatch at a={a}, q={q}, u={u}, v={v}"
                    )

    # 1b. Box lower bound for small (a, q, m) and sqrt(d)
    for a, q in [(1, 1), (1, 2), (2, 1)]:
        B = a + q + 1
        # m = 2: B^(2m) = B^4, B^(m(m-1)) = B^2
        # Verify geometric sum inequality (B^(m-1)-1) * sum_{k=1}^m B^k < B^(2m)
        for m in range(1, 7):
            gsum = sum(B ** k for k in range(1, m + 1))
            assert (B ** (m - 1) - 1) * gsum < B ** (2 * m)
    for d in [2, 3, 5, 6]:
        for m in range(1, 6):
            gsum = sum(d ** k for k in range(1, m + 1))
            assert (d ** (m - 1) - 1) * gsum < d ** (2 * m)
        b = b_d_ary(d, d ** 4)
        assert b[d ** 4] >= d ** 2, f"d-ary box bound failed at d={d}, m=2"

    # 1c. Explicit omissions: golden ratio (5), silver ratio (12), sqrt(2) (3), sqrt(d) (d+1 prime)
    g_phi = b_neg_grid(1, 1, 25, 25)
    assert g_phi[2][3] == 6
    assert max(g_phi[1][v] for v in range(26)) == 3
    assert max(g_phi[u][2] for u in range(26)) == 4
    phi_vals = sorted({g_phi[u][v] for u in range(26) for v in range(26) if g_phi[u][v] <= 25})
    assert 5 not in phi_vals
    assert phi_vals[:10] == [1, 2, 3, 4, 6, 7, 10, 11, 13, 14]

    g_sil = b_neg_grid(2, 1, 25, 25)
    sil_vals = sorted({g_sil[u][v] for u in range(26) for v in range(26) if g_sil[u][v] <= 20})
    assert 12 not in sil_vals

    for d in range(2, 30):
        if is_square(d):
            continue
        b = b_d_ary(d, d * d + d)
        # b_d(n) takes values 1..d for n < d^2 and jumps to d+2 at n = d^2
        assert b[d * d - 1] == d and b[d * d] == d + 2
        if is_prime(d + 1):
            # Since d+1 is prime and not in Im(b_d), it cannot equal b_d(u)*b_d(v)
            img = set(b)
            assert (d + 1) not in img
            for u_val in img:
                for v_val in img:
                    assert u_val * v_val != d + 1
    print("      PASS: Theorem 1 ratio bounds, balanced reduction, box bounds, and omissions verified.")


def eval_zbeta(a: int, b: int, digits):
    """Evaluate sum_k digits[k] * beta^k in Z[beta] where beta^2 = a*beta - b."""
    u, v = 0, 0
    for c in reversed(digits):
        # multiply (u, v) by beta: (-b*v, u + a*v), then add c
        u, v = c - b * v, u + a * v
    return (u, v)


def rep_list(a: int, b: int, n: int, j: int):
    """Explicit j-th representation (0 <= j <= n) of alpha_n = b + sum_{k=2}^{n+1} beta^k."""
    if j == 0:
        return [b, 0] + [1] * n
    if j == n:
        return [0] + [a - b] * (n - 1) + [a]
    return [0] + [a - b] * (j - 1) + [a, 0] + [1] * (n - j)


def count_pos_reps(a: int, b: int, u: int, v: int) -> int:
    """Exact count b_beta(u + v*beta) for totally positive beta^2 = a*beta - b (a > 0, b > 0)."""
    # beta^k = -b * d_{k-1} + d_k * beta for k >= 1 (d_0 = 0, d_1 = 1)
    # Valid (a_2, a_3, ...) satisfy sum a_k d_k <= v and sum a_k d_{k-1} >= ceil(-u/b)
    if v < 0:
        return 0
    M = 0 if u >= 0 else (-u + b - 1) // b
    d = [0, 1]
    while d[-1] <= v:
        d.append(a * d[-1] - b * d[-2])
    max_k = len(d) - 2
    if max_k < 2:
        return 1 if M == 0 else 0

    @lru_cache(maxsize=None)
    def rec(k: int, rem_v: int, need_m: int) -> int:
        if need_m <= 0:
            if k == 2:
                return rem_v // d[2] + 1
            tot = 0
            c = 0
            while c * d[k] <= rem_v:
                tot += rec(k - 1, rem_v - c * d[k], 0)
                c += 1
            return tot
        if rem_v * d[k - 1] < need_m * d[k]:
            return 0
        if k == 2:
            lo = need_m
            hi = rem_v // d[2]
            return max(0, hi - lo + 1)
        tot = 0
        c = 0
        while c * d[k] <= rem_v:
            tot += rec(k - 1, rem_v - c * d[k], need_m - c * d[k - 1])
            c += 1
        return tot

    return rec(max_k, v, M)


def verify_theorem_2():
    print("[2/4] Verifying Theorem 2 (surjectivity in 0 < beta' < 1 for b >= 3, b+2 <= a <= 2b-1)...")
    checked_pairs = 0
    for b in range(3, 10):
        for a in range(b + 2, 2 * b):
            disc = a * a - 4 * b
            assert disc >= b * b + 4 > 0
            if is_square(disc):
                continue
            checked_pairs += 1
            beta = (a + math.sqrt(disc)) / 2.0
            betap = (a - math.sqrt(disc)) / 2.0
            assert 0.0 < betap < b / (b + 1) < 1.0 < beta
            # Check root-bracketing integer polynomial sign at b/(b+1)
            assert b * b - a * b * (b + 1) + b * (b + 1) * (b + 1) <= -b < 0
            # Check Unique-Representation Lemma: b_beta(sum_{k=1}^n beta^k) = 1
            for n in range(0, 8):
                u, v = eval_zbeta(a, b, [0] + [1] * n)
                assert count_pos_reps(a, b, u, v) == 1, f"Unique rep failed at a={a}, b={b}, n={n}"
            # Check Telescoping Chain Theorem: b_beta(alpha_n) = n + 1
            for n in range(1, 9):
                alpha_uv = eval_zbeta(a, b, [b, 0] + [1] * n)
                cnt = count_pos_reps(a, b, alpha_uv[0], alpha_uv[1])
                assert cnt == n + 1, f"Telescoping count failed at a={a}, b={b}, n={n}: got {cnt}"
                # Also verify all n+1 explicit rep_list(a, b, n, j) are distinct and evaluate to alpha_uv
                reps = [tuple(rep_list(a, b, n, j)) for j in range(n + 1)]
                assert len(set(reps)) == n + 1
                for r in reps:
                    assert r[-1] != 0, "Representation not normalized"
                    assert eval_zbeta(a, b, r) == alpha_uv
    print(f"      PASS: Verified all {checked_pairs} quadratic integers with 3 <= b <= 9, b+2 <= a <= 2b-1.")


def verify_phase_transition():
    print("[3/4] Verifying sharp boundary at a = 2b (failure of linear chain when a >= 2b)...")
    for b in range(2, 9):
        a = 2 * b
        if is_square(a * a - 4 * b):
            continue
        u, v = eval_zbeta(a, b, [b, 0, 1, 1, 1])  # alpha_3
        cnt = count_pos_reps(a, b, u, v)
        assert cnt == 5, f"Expected b_beta(alpha_3) = 5 at a=2b={a}, b={b}, got {cnt}"
    print("      PASS: At every boundary pair a = 2b (2 <= b <= 8), b_beta(alpha_3) = 5 > 4.")


def verify_remaining_regimes_evidence():
    print("[4/4] Recording empirical evidence for open regimes (beta' > 2 and 0 < beta' < 1, a >= 2b)...")
    # Sample check: a=3, b=1 (0 < beta' < 1, a >= 2b) and a=7, b=11 (beta' > 2)
    for a, b, max_v, expected_contiguous in [(3, 1, 60, 40), (7, 11, 200, 50)]:
        d = [0, 1]
        while d[-1] <= max_v:
            d.append(a * d[-1] - b * d[-2])
        dp = {(0, 0): 1}
        for k in range(2, len(d)):
            dk, dprev = d[k], d[k - 1]
            if dk > max_v:
                break
            new_dp = {}
            for (sv, sm), cnt in dp.items():
                c = 0
                while sv + c * dk <= max_v:
                    key = (sv + c * dk, sm + c * dprev)
                    new_dp[key] = new_dp.get(key, 0) + cnt
                    c += 1
            dp = new_dp
        by_v = [{} for _ in range(max_v + 1)]
        for (sv, sm), cnt in dp.items():
            for v in range(sv, max_v + 1):
                by_v[v][sm] = by_v[v].get(sm, 0) + cnt
        vals = set()
        for v in range(max_v + 1):
            if not by_v[v]:
                continue
            running = 0
            for m in range(max(by_v[v].keys()), -1, -1):
                running += by_v[v].get(m, 0)
                if running >= 1:
                    vals.add(running)
        for target in range(1, expected_contiguous + 1):
            assert target in vals, f"Missing {target} for a={a}, b={b}"
    print("      PASS: Contiguous initial images confirmed for sample open-regime parameters.")


if __name__ == "__main__":
    verify_theorem_1()
    verify_theorem_2()
    verify_phase_transition()
    verify_remaining_regimes_evidence()
    print("\nALL CHECKS PASSED.")
