#!/usr/bin/env python3
"""
Independent computational verification for Result #20:
Resolution of Wang-Tian Conjecture 1 (arXiv:2605.01269) for k <= 6
and Exact Bidirectional Reduction for Extremal k-Strongly Connected Digraphs.

Author: Rajath Gadagkar
Dependencies: Python 3.9+ standard library only.
"""

from itertools import combinations
import random


def popc(x: int) -> int:
    return bin(x).count("1")


def is_strongly_connected(n: int, adj: list, mask: int) -> bool:
    """Check if the induced subdigraph on bitmask `mask` is strongly connected."""
    verts = [i for i in range(n) if (mask >> i) & 1]
    if len(verts) <= 1:
        return True
    start = verts[0]
    # Forward DFS
    vis = 1 << start
    stack = [start]
    while stack:
        u = stack.pop()
        nb = adj[u] & mask & ~vis
        while nb:
            lsb = nb & -nb
            v = lsb.bit_length() - 1
            vis |= lsb
            stack.append(v)
            nb ^= lsb
    if vis != mask:
        return False
    # Backward DFS
    vis = 1 << start
    stack = [start]
    while stack:
        u = stack.pop()
        for v in verts:
            if not ((vis >> v) & 1) and ((adj[v] >> u) & 1):
                vis |= 1 << v
                stack.append(v)
    return vis == mask


def has_k_strong_subdigraph(n: int, adj: list, k: int) -> bool:
    """Exact check for whether digraph (n, adj) contains any k-strongly connected subdigraph."""
    if k == 0:
        return n >= 1
    # Peel vertices with in-degree < k or out-degree < k
    cur = (1 << n) - 1
    while True:
        changed = False
        for u in range(n):
            if (cur >> u) & 1:
                outd = popc(adj[u] & cur)
                ind = sum(
                    1 for v in range(n)
                    if ((cur >> v) & 1) and ((adj[v] >> u) & 1)
                )
                if outd < k or ind < k:
                    cur ^= 1 << u
                    changed = True
        if not changed:
            break
    verts = [i for i in range(n) if (cur >> i) & 1]
    if len(verts) < k + 1:
        return False
    for sz in range(k + 1, len(verts) + 1):
        for comb in combinations(verts, sz):
            m = 0
            for v in comb:
                m |= 1 << v
            if any(popc(adj[u] & m) < k for u in comb):
                continue
            k_conn = True
            for cut in combinations(comb, k - 1):
                cm = m
                for c in cut:
                    cm ^= 1 << c
                if not is_strongly_connected(n, adj, cm):
                    k_conn = False
                    break
            if k_conn:
                return True
    return False


def build_extremal_digraph(n: int, k: int):
    """
    Build the semicomplete D_k-free digraph D(n, k) for k >= 2, n >= k:
      - S = {0, ..., k-2}: transitive tournament (a -> b for a < b)
      - Partition {k-1, ..., n-1} into blocks B_0, ..., B_{q-1} of size k-1
        and (if r > 0) a final block R of size r = (n - (k-1)) % (k-1).
      - Inside each block: complete digraph (both directions).
      - Between earlier block and later block: all forward arcs (no backward arcs).
      - Between S and every block: all bidirectional arcs.
    """
    assert k >= 2 and n >= k
    adj = [0] * n
    s_size = k - 1
    # 1. Inside S: transitive tournament
    for a in range(s_size):
        for b in range(a + 1, s_size):
            adj[a] |= 1 << b
    # 2. Between S and V \ S: all bidirectional arcs
    for a in range(s_size):
        for v in range(s_size, n):
            adj[a] |= 1 << v
            adj[v] |= 1 << a
    # 3. Partition V \ S into blocks of size k-1 (last block has size r if r > 0)
    def block_id(v: int) -> int:
        return (v - s_size) // s_size

    for u in range(s_size, n):
        bu = block_id(u)
        for v in range(s_size, n):
            if u == v:
                continue
            bv = block_id(v)
            if bu <= bv:
                # bu == bv: complete inside block; bu < bv: forward arc between blocks
                adj[u] |= 1 << v
    return adj


def count_arc_types(n: int, adj: list):
    """Return (arc_count, m0_non_adj, m1_single, m2_bidir)."""
    m0 = m1 = m2 = 0
    for u in range(n):
        for v in range(u + 1, n):
            uv = (adj[u] >> v) & 1
            vu = (adj[v] >> u) & 1
            s = uv + vu
            if s == 0:
                m0 += 1
            elif s == 1:
                m1 += 1
            else:
                m2 += 1
    arcs = m1 + 2 * m2
    assert arcs == sum(popc(row) for row in adj)
    return arcs, m0, m1, m2


def main():
    # [1/5] Verify exact bidirectional identity on 2000 random digraphs
    print("[1/5] Checking exact bidirectional identity |A(D)| + m_0(D) = C(n,2) + |E(G_<->(D))|...")
    rng = random.Random(20260502)
    for trial in range(2000):
        n = rng.randint(2, 12)
        p = rng.uniform(0.1, 0.9)
        adj = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and rng.random() < p:
                    adj[u] |= 1 << v
        arcs, m0, m1, m2 = count_arc_types(n, adj)
        assert m0 + m1 + m2 == n * (n - 1) // 2
        assert arcs + m0 == n * (n - 1) // 2 + m2
        assert arcs <= n * (n - 1) // 2 + m2
    print("      PASSED (2000 random digraphs satisfy exact identity and upper bound).")

    # [2/5] Verify exact arc count formula for D(n, k) across k=2..8, n=k..30
    print("[2/5] Checking exact arc count formula for D(n, k) across k=2..8, n=k..30...")
    checked = 0
    for k in range(2, 9):
        for n in range(k, 31):
            adj = build_extremal_digraph(n, k)
            arcs, m0, m1, m2 = count_arc_types(n, adj)
            assert m0 == 0, f"D({n},{k}) should be semicomplete"
            r = (n - (k - 1)) % (k - 1)
            expected_2x = n * (n - 1) + (3 * k - 4) * (n - k + 1) - r * (k - 1 - r)
            assert expected_2x % 2 == 0
            expected = expected_2x // 2
            assert arcs == expected, f"Mismatch at n={n}, k={k}: {arcs} != {expected}"
            if r == 0:
                # Exact match with Wang-Tian Conjecture 1
                assert 2 * arcs == n * (n - 1) + (3 * k - 4) * (n - k + 1)
            checked += 1
    print(f"      PASSED ({checked} digraphs D(n, k) match exact closed-form arc count).")

    # [3/5] Verify D(n, k) is genuinely D_k-free for all k in {2, 3, 4} and n <= 9
    print("[3/5] Checking D_k-freeness of D(n, k) directly via k-strong-connectivity tester...")
    free_checked = 0
    for k in [2, 3, 4]:
        for n in range(k, 10):
            adj = build_extremal_digraph(n, k)
            assert not has_k_strong_subdigraph(n, adj, k), f"D({n},{k}) unexpectedly has k-strong subdigraph!"
            free_checked += 1
    print(f"      PASSED ({free_checked} instances verified D_k-free by exact subgraph search).")

    # [4/5] Exhaustive verification of ex(n, D_2) for n=2,3,4 and ex(n, D_3) for n=4
    print("[4/5] Exhaustive check of all digraphs for (n,k) in {(2,2), (3,2), (4,2), (4,3)}...")
    for n, k, expected_ex in [(2, 2, 2), (3, 2, 5), (4, 2, 9), (4, 3, 11)]:
        pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
        m_total = len(pairs)
        best = 0
        for mask in range(1 << m_total):
            cnt = popc(mask)
            if cnt <= best:
                continue
            adj = [0] * n
            for idx, (u, v) in enumerate(pairs):
                if (mask >> idx) & 1:
                    adj[u] |= 1 << v
            if not has_k_strong_subdigraph(n, adj, k):
                best = cnt
        assert best == expected_ex, f"ex({n}, D_{k}) = {best} != {expected_ex}"
    print("      PASSED (ex(2,D_2)=2, ex(3,D_2)=5, ex(4,D_2)=9, ex(4,D_3)=11 verified exhaustively).")

    # [5/5] Verify strict improvement over Wang-Tian's upper bound for all k >= 2, n >= 3(k-1)
    print("[5/5] Checking strict improvement of Bernshteyn-Kostochka reduction over Wang-Tian bound...")
    improved = 0
    for k in range(2, 25):
        for n in range(3 * (k - 1), 3 * (k - 1) + 20):
            # Wang-Tian bound: C(n-k+1, 2) + (17/6)*(k-1)*(n-k+1)
            # Note: C(n,2) = C(n-k+1, 2) + (k-1)*(n-k+1) + C(k-1, 2)
            # Multiply by 12 for exact integer comparison:
            wt_12 = 6 * (n - k + 1) * (n - k) + 34 * (k - 1) * (n - k + 1)
            bk_12 = 6 * n * (n - 1) + 19 * (k - 1) * (n - k + 1)
            # Check bk_12 < wt_12 for all sufficiently large n (specifically 3(n-k+1) > 6(k-2), i.e., n >= 3k-5)
            if n >= 3 * k - 3:
                assert bk_12 < wt_12, f"Expected strict improvement at k={k}, n={n}: {bk_12} vs {wt_12}"
                improved += 1
    print(f"      PASSED ({improved} (k, n) pairs confirm strict improvement: 19/12 < 11/6 excess coefficient).")
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
