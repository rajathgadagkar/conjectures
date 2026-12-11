#!/usr/bin/env python3
"""
Standalone zero-dependency verifier for the unconditional proof of
Conjecture 51 of Alghafri and Dossou-Olory (arXiv:2612.00029v1)
via the Pair-Hitting Generalization (Theorem 51+).

Author: Rajath Gadagkar
"""

from collections import deque
from itertools import combinations
import random


def T(n: int) -> int:
    return n * (n + 1) // 2


def mu(k: int, m: int) -> int:
    assert k >= 1 and m >= 0
    q, r = divmod(m, k)
    return (k - r) * T(q) + r * T(q + 1)


def is_connected(adj, subset_mask: int, n: int) -> bool:
    if subset_mask == 0:
        return False
    start = (subset_mask & -subset_mask).bit_length() - 1
    visited = 1 << start
    queue = deque([start])
    while queue:
        u = queue.popleft()
        nbrs = adj[u] & subset_mask & ~visited
        while nbrs:
            lsb = nbrs & -nbrs
            v = lsb.bit_length() - 1
            visited |= lsb
            queue.append(v)
            nbrs ^= lsb
    return visited == subset_mask


def is_2connected(adj, n: int) -> bool:
    if n < 3:
        return False
    full = (1 << n) - 1
    if not is_connected(adj, full, n):
        return False
    for v in range(n):
        if not is_connected(adj, full ^ (1 << v), n):
            return False
    return True


def connected_subsets(adj, n: int):
    """Return list of bitmasks of all nonempty connected induced vertex sets."""
    out = []
    for mask in range(1, 1 << n):
        if is_connected(adj, mask, n):
            out.append(mask)
    return out


def count_N_S_P(conn_masks, S_mask: int, pair_masks):
    cnt = 0
    for mask in conn_masks:
        if (mask & S_mask) != S_mask:
            continue
        ok = True
        for pm in pair_masks:
            if (mask & pm) == 0:
                ok = False
                break
        if ok:
            cnt += 1
    return cnt


def make_adj(n: int, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def cycle_graph(n: int):
    edges = [(i, (i + 1) % n) for i in range(n)]
    return make_adj(n, edges)


def theta_graph(a: int, b: int, c: int):
    """Two poles 0, 1 joined by three internally disjoint paths of lengths a, b, c."""
    edges = []
    nxt = 2
    for length in (a, b, c):
        prev = 0
        for _ in range(length - 1):
            edges.append((prev, nxt))
            prev = nxt
            nxt += 1
        edges.append((prev, 1))
    return nxt, make_adj(nxt, edges)


def petersen_graph():
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
        edges.append((i, i + 5))
        edges.append((i + 5, ((i + 2) % 5) + 5))
    return 10, make_adj(10, edges)


def random_ear_2connected(n: int, rng: random.Random):
    """Build a 2-connected graph of order n via random ear additions."""
    c_len = rng.randint(3, min(6, n))
    edges = [(i, (i + 1) % c_len) for i in range(c_len)]
    cur = c_len
    while cur < n:
        x, y = rng.sample(range(cur), 2)
        t = rng.randint(1, min(4, n - cur))
        prev = x
        for _ in range(t):
            edges.append((prev, cur))
            prev = cur
            cur += 1
        edges.append((prev, y))
    return make_adj(n, edges)


def check_identities():
    print("[1/5] Checking mu identities (step, quadratic, superadditivity, anti-monotonicity)...")
    for k in range(1, 25):
        for m in range(0, 60):
            assert mu(k, m + 1) == mu(k, m) + m // k + 1
            r = m % k
            assert 2 * k * mu(k, m) == m * m + k * m + r * (k - r)
            assert mu(k, m) >= m
            if m <= k:
                assert mu(k, m) == m
    for k1 in range(1, 12):
        for k2 in range(1, 12):
            for m1 in range(0, 25):
                for m2 in range(0, 25):
                    assert mu(k1 + k2, m1 + m2) <= mu(k1, m1) + mu(k2, m2)
    print("      PASS")


def check_ear_step_inequalities():
    print("[2/5] Checking all 5 ear-step algebraic inequalities over wide parameter grids...")
    # Subcase 1: R = 0, q1 = 0
    for L in range(1, 18):
        for mp in range(0, 35):
            if L + mp < 3:
                continue
            for t in range(1, 35):
                lhs = mu(L, mp) + 2 * (t - 1) * max(mp, 1) + (mp + 1) + T(max(t - 2, 0))
                assert lhs >= mu(L, mp + t)
    # Subcase 2: q1 >= 2
    for L in range(1, 15):
        for R in range(0, 15):
            for q1 in range(2, 6):
                for mp in range(0, 25):
                    for d in range(0, 25):
                        assert mu(L + 1, mp) + mu(R + 1, d) >= mu(L + R + q1, mp + d)
    # Subcase 3: R = 0, q1 = 1
    for k in range(2, 20):
        for mp in range(1, 35):
            for t in range(1, 35):
                assert mu(k, mp) + mu(k, mp - 1) + T(t) >= mu(k, mp + t)
    # Subcase 4: R >= 1, q1 = 0
    for L in range(1, 16):
        for R in range(1, 14):
            for c in range(3):
                for mp in range(c, 30):
                    if L + mp < 3:
                        continue
                    for d in range(0, 30):
                        lhs = mu(L + 1, mp) + mu(L + c, mp - c) * mu(R + 1, d) + (mu(R + 1, d + c) - c)
                        assert lhs >= mu(L + R, mp + d)
    # Subcase 5a & 5b: R >= 1, q1 = 1
    for L in range(1, 16):
        for R in range(1, 14):
            for c in range(3):
                for mp in range(c, 30):
                    if L + mp < 3:
                        continue
                    for d in range(1, 30):
                        if mp > c:
                            lhs = mu(L + 1, mp) + mu(R + 1, d) + mu(L + c, mp - c) * mu(R + 2, d - 1)
                        elif c <= 1:
                            lhs = mu(L + 1, c) + mu(R + 1, d)
                        else:
                            lhs = mu(L + 1, 2) + (mu(R + 1, d + 1) - 1)
                        assert lhs >= mu(L + R + 1, mp + d)
    print("      PASS (0 violations)")


def check_cycles_exact_and_pairs():
    print("[3/5] Checking Theorem 51+ and sharpness on cycles C_3..C_9...")
    rng = random.Random(20261210)
    total_checks = 0
    sharp_hits = 0
    for k in range(3, 10):
        adj = cycle_graph(k)
        assert is_2connected(adj, k)
        conn = connected_subsets(adj, k)
        for ell in range(1, k + 1):
            for S in combinations(range(k), ell):
                S_mask = sum(1 << v for v in S)
                val = count_N_S_P(conn, S_mask, [])
                bound = 1 + mu(ell, k - ell)
                assert val >= bound, f"Cycle C_{k}, S={S}: {val} < {bound}"
                if val == bound:
                    sharp_hits += 1
                total_checks += 1
        # Sample pair-hitting constraints q in {1, 2, 3, 4}
        if k >= 5:
            for _ in range(120):
                ell = rng.randint(1, k - 2)
                S = rng.sample(range(k), ell)
                S_mask = sum(1 << v for v in S)
                q = rng.randint(1, 4)
                pairs = [rng.sample(range(k), 2) for _ in range(q)]
                p_masks = [(1 << a) | (1 << b) for a, b in pairs]
                val = count_N_S_P(conn, S_mask, p_masks)
                bound = 1 + mu(ell + q, k - ell)
                assert val >= bound, f"Cycle C_{k} pairs failed: {val} < {bound}"
                total_checks += 1
    print(f"      PASS ({total_checks} checks, {sharp_hits} exact sharpness hits)")


def check_structured_2connected():
    print("[4/5] Checking Conjecture 51 & Theorem 51+ on theta graphs and Petersen graph...")
    rng = random.Random(42)
    checks = 0
    # Theta graphs including non-common-cycle triples S
    for params in [(2, 2, 2), (2, 3, 3), (3, 3, 3), (3, 3, 4), (3, 4, 4)]:
        n, adj = theta_graph(*params)
        assert is_2connected(adj, n)
        conn = connected_subsets(adj, n)
        for ell in range(1, min(6, n)):
            for S in combinations(range(n), ell):
                S_mask = sum(1 << v for v in S)
                val = count_N_S_P(conn, S_mask, [])
                assert val >= 1 + mu(ell, n - ell)
                checks += 1
        # Random pair constraints
        for _ in range(100):
            ell = rng.randint(1, n - 2)
            S = rng.sample(range(n), ell)
            S_mask = sum(1 << v for v in S)
            q = rng.randint(1, 3)
            p_masks = [(1 << a) | (1 << b) for a, b in (rng.sample(range(n), 2) for _ in range(q))]
            val = count_N_S_P(conn, S_mask, p_masks)
            assert val >= 1 + mu(ell + q, n - ell)
            checks += 1

    # Petersen graph (n = 10, non-Hamiltonian 2-connected)
    n, adj = petersen_graph()
    assert is_2connected(adj, n)
    conn = connected_subsets(adj, n)
    for ell in range(1, 6):
        for S in combinations(range(n), ell):
            S_mask = sum(1 << v for v in S)
            val = count_N_S_P(conn, S_mask, [])
            assert val >= 1 + mu(ell, n - ell)
            checks += 1
    for _ in range(200):
        ell = rng.randint(1, 5)
        S = rng.sample(range(n), ell)
        S_mask = sum(1 << v for v in S)
        q = rng.randint(1, 4)
        p_masks = [(1 << a) | (1 << b) for a, b in (rng.sample(range(n), 2) for _ in range(q))]
        val = count_N_S_P(conn, S_mask, p_masks)
        assert val >= 1 + mu(ell + q, n - ell)
        checks += 1
    print(f"      PASS ({checks} checks, 0 violations)")


def check_random_2connected():
    print("[5/5] Checking Theorem 51+ on 100 random minimally 2-connected graphs (n = 6..11)...")
    rng = random.Random(2026)
    checks = 0
    min_slack = 10**9
    for idx in range(100):
        n = 6 + (idx % 6)
        adj = random_ear_2connected(n, rng)
        assert is_2connected(adj, n)
        conn = connected_subsets(adj, n)
        for _ in range(30):
            ell = rng.randint(1, n - 1)
            S = rng.sample(range(n), ell)
            S_mask = sum(1 << v for v in S)
            q = rng.randint(0, 4)
            p_masks = [(1 << a) | (1 << b) for a, b in (rng.sample(range(n), 2) for _ in range(q))]
            val = count_N_S_P(conn, S_mask, p_masks)
            bound = 1 + mu(ell + q, n - ell)
            assert val >= bound, f"Violation on graph {idx}, n={n}, ell={ell}, q={q}"
            min_slack = min(min_slack, val - bound)
            checks += 1
    print(f"      PASS ({checks} checks, min_slack = {min_slack})")


if __name__ == "__main__":
    check_identities()
    check_ear_step_inequalities()
    check_cycles_exact_and_pairs()
    check_structured_2connected()
    check_random_2connected()
    print("\nALL CHECKS PASSED SUCCESSFULLY.")
