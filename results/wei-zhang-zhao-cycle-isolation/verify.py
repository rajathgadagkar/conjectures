#!/usr/bin/env python3
"""
Standalone verification script for Result #15:
Refutation of Conjecture 1.5 of Wei, Zhang, and Zhao (arXiv:2310.17337v1;
Discrete Mathematics, Algorithms and Applications, 2026) on C_k-isolation.

Conjecture 1.5 asserts that for every connected graph G not isomorphic to C_k
with m edges, iota(G, C_k) <= (m + 1) / (k + 2).

We verify:
  1. Subdivided K_4 family G(a, b, c) with a, b, c >= 3, a + b + c = k >= 9:
     connected, not isomorphic to C_k, m = 2k edges, iota(G, C_k) = 2 > (2k+1)/(k+2).
  2. Chained copies G_q(a, b, c) for q >= 1:
     m_q = (2k+3)q - 3, iota(G_q, C_k) = 2q, additive excess = (q+2)/(k+2) -> +inf.
  3. Comb Cycle Lemma on torus T_r = C_r box C_r (r = 4t) and 3-subdivision H_t:
     m_t = 96 t^2, k_t = 24 t^2 + 6 t, (m_t + 1)/(k_t + 2) < 4, yet
     iota(H_t, C_{k_t}) >= t + 1, so the multiplicative ratio exceeds (t + 1) / 4 -> +inf.
  4. Small explicit cubic counterexample GP(8, 2) at k = 11 (n = 16, m = 24, iota >= 2 > 25/13).
"""
from __future__ import annotations

import random
from typing import Dict, List, Set, Tuple


# ---------------------------------------------------------------------------
# Graph helpers
# ---------------------------------------------------------------------------

def is_connected(adj: Dict[int, Set[int]]) -> bool:
    if not adj:
        return True
    start = next(iter(adj))
    seen = {start}
    stack = [start]
    while stack:
        u = stack.pop()
        for w in adj[u]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == len(adj)


def verify_cycle(adj: Dict[int, Set[int]], cyc: List[int], k: int, forbidden: Set[int]) -> None:
    assert len(cyc) == k, f"Expected length {k}, got {len(cyc)}"
    assert len(set(cyc)) == k, "Cycle vertices not distinct"
    for i in range(k):
        u = cyc[i]
        v = cyc[(i + 1) % k]
        assert u not in forbidden, f"Vertex {u} is in forbidden closed neighborhood"
        assert v in adj[u], f"Missing edge ({u}, {v}) in cycle"


def is_acyclic(adj: Dict[int, Set[int]], excluded: Set[int]) -> bool:
    """Return True iff the subgraph induced on V \\ excluded is a forest."""
    nodes = [u for u in adj if u not in excluded]
    seen: Set[int] = set()
    for s in nodes:
        if s in seen:
            continue
        stack = [(s, -1)]
        seen.add(s)
        while stack:
            u, parent = stack.pop()
            for w in adj[u]:
                if w in excluded:
                    continue
                if w not in seen:
                    seen.add(w)
                    stack.append((w, u))
                elif w != parent:
                    return False
    return True


# ---------------------------------------------------------------------------
# Construction 1: Subdivided K_4 graph G(a, b, c)
# ---------------------------------------------------------------------------

# The 6 edges of K_4 with opposite pairs having lengths (a, b, c):
# e0=(0,1): a, e1=(2,3): a, e2=(0,2): b, e3=(1,3): b, e4=(0,3): c, e5=(1,2): c.
K4_EDGES = [(0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2)]


def build_subdiv_k4(a: int, b: int, c: int) -> Tuple[Dict[int, Set[int]], Dict[Tuple[int, int], List[int]]]:
    assert a >= 3 and b >= 3 and c >= 3
    lengths = [a, a, b, b, c, c]
    adj: Dict[int, Set[int]] = {i: set() for i in range(4)}
    paths: Dict[Tuple[int, int], List[int]] = {}
    nxt = 4
    for (u, v), L in zip(K4_EDGES, lengths):
        pts = [u]
        for _ in range(L - 1):
            adj[nxt] = set()
            pts.append(nxt)
            nxt += 1
        pts.append(v)
        for i in range(L):
            x, y = pts[i], pts[i + 1]
            adj[x].add(y)
            adj[y].add(x)
        paths[(u, v)] = pts
        paths[(v, u)] = list(reversed(pts))
    return adj, paths


def k4_triangle_cycle(paths: Dict[Tuple[int, int], List[int]], missing_branch: int) -> List[int]:
    verts = [i for i in range(4) if i != missing_branch]
    p, q, r = verts[0], verts[1], verts[2]
    cyc = paths[(p, q)][:-1] + paths[(q, r)][:-1] + paths[(r, p)][:-1]
    return cyc


def test_subdiv_k4() -> None:
    print("[1/5] Checking subdivided K_4 family G(a, b, c) for all k = 9..40...")
    for k in range(9, 41):
        a, b, c = 3, 3, k - 6
        adj, paths = build_subdiv_k4(a, b, c)
        n = len(adj)
        m = sum(len(nb) for nb in adj.values()) // 2
        assert n == 2 * k - 2
        assert m == 2 * k
        assert is_connected(adj)
        # Not isomorphic to C_k (has 4 vertices of degree 3)
        assert sum(1 for v in adj if len(adj[v]) == 3) == 4

        # For EVERY vertex x, G - N[x] contains one of the 4 K_4-triangles of length k
        for x in adj:
            forb = {x} | adj[x]
            found = False
            for u in range(4):
                cyc = k4_triangle_cycle(paths, u)
                if not any(w in forb for w in cyc):
                    verify_cycle(adj, cyc, k, forb)
                    found = True
                    break
            assert found, f"No surviving C_{k} after deleting N[{x}] in G({a},{b},{c})"

        # Exact upper bound: {0, 1} leaves a forest (hence is C_k-isolating)
        forb_01 = {0, 1} | adj[0] | adj[1]
        assert is_acyclic(adj, forb_01), f"G({a},{b},{c}) - N[{{0,1}}] is not acyclic!"
        # Violation of Conjecture 1.5: 2 > (2k + 1) / (k + 2)
        assert 2 * (k + 2) > m + 1
    print("      PASSED (all 32 cycle lengths k = 9..40 verified: iota = 2 > (2k+1)/(k+2)).")


# ---------------------------------------------------------------------------
# Construction 2: Chained copies G_q(a, b, c) with unbounded additive excess
# ---------------------------------------------------------------------------

def build_chained_k4(a: int, b: int, c: int, q: int) -> Tuple[Dict[int, Set[int]], List[Dict[Tuple[int, int], List[int]]], List[Set[int]]]:
    adj: Dict[int, Set[int]] = {}
    all_paths: List[Dict[Tuple[int, int], List[int]]] = []
    copy_verts: List[Set[int]] = []
    offset = 0
    for _ in range(q):
        sub_adj, sub_paths = build_subdiv_k4(a, b, c)
        sz = len(sub_adj)
        for u, nbs in sub_adj.items():
            adj[u + offset] = {w + offset for w in nbs}
        shifted_paths = {(u, v): [w + offset for w in pts] for (u, v), pts in sub_paths.items()}
        all_paths.append(shifted_paths)
        copy_verts.append(set(range(offset, offset + sz)))
        offset += sz
    # Connect branch 0 of copy i to branch 0 of copy i+1 via a path of length 3
    for i in range(q - 1):
        u0 = min(copy_verts[i])       # branch 0 of copy i
        v0 = min(copy_verts[i + 1])   # branch 0 of copy i+1
        w1, w2 = offset, offset + 1
        offset += 2
        adj[w1] = {u0, w2}
        adj[w2] = {w1, v0}
        adj[u0].add(w1)
        adj[v0].add(w2)
    return adj, all_paths, copy_verts


def test_chained_k4() -> None:
    print("[2/5] Checking chained copies G_q(a, b, c) for unbounded additive gap...")
    for k in [9, 10, 15, 25]:
        a, b, c = 3, 3, k - 6
        for q in [1, 2, 5, 10]:
            adj, all_paths, copy_verts = build_chained_k4(a, b, c, q)
            m = sum(len(nb) for nb in adj.values()) // 2
            assert m == (2 * k + 3) * q - 3
            assert is_connected(adj)
            # Every vertex x has N[x] intersecting at most one copy
            for x in adj:
                forb = {x} | adj[x]
                hit_copies = [i for i, cv in enumerate(copy_verts) if forb & cv]
                assert len(hit_copies) <= 1, f"Vertex {x} hits multiple copies: {hit_copies}"
                if hit_copies:
                    idx = hit_copies[0]
                    # Copy idx still has a surviving C_k!
                    found = False
                    for u in range(4):
                        cyc = k4_triangle_cycle(all_paths[idx], u)
                        if not any(w in forb for w in cyc):
                            verify_cycle(adj, cyc, k, forb)
                            found = True
                            break
                    assert found
            # Upper bound: {branch 0, branch 1} from every copy leaves a forest
            D = set()
            for cv in copy_verts:
                b0 = min(cv)
                D.add(b0)
                D.add(b0 + 1)
            forb_D = set(D)
            for d in D:
                forb_D |= adj[d]
            assert len(D) == 2 * q
            assert is_acyclic(adj, forb_D)
            # Exact additive excess = (q + 2) / (k + 2)
            assert 2 * q * (k + 2) - (m + 1) == q + 2
    print("      PASSED (all tested (k, q) verified: iota = 2q, excess = (q+2)/(k+2) -> +inf).")


# ---------------------------------------------------------------------------
# Construction 3: Comb Cycle Lemma on torus T_r = C_r box C_r & 3-subdivision H_t
# ---------------------------------------------------------------------------

def torus_comb_cycle(r: int, t: int, S: Set[Tuple[int, int]]) -> List[Tuple[int, int]]:
    """Construct an explicit simple cycle of exact length r^2 - 2*t*r + 2*t in T_r - S."""
    assert r % 2 == 0 and r >= 2 * t + 2 and len(S) <= t
    # Find an untouched column j_star
    bad_cols = {j for (_, j) in S}
    j_star = next(j for j in range(r) if j not in bad_cols)
    # Find exactly p = r//2 - t untouched double-rows {2q, 2q+1}
    bad_blocks = {i // 2 for (i, _) in S}
    good_blocks = [q for q in range(r // 2) if q not in bad_blocks]
    p = r // 2 - t
    assert len(good_blocks) >= p
    chosen = set(good_blocks[:p])

    cyc: List[Tuple[int, int]] = []
    for q in range(r // 2):
        r0, r1 = 2 * q, 2 * q + 1
        if q in chosen:
            # Detour right along row r0, step down at col (j_star - 1) % r, return left along row r1
            for step in range(r):
                cyc.append((r0, (j_star + step) % r))
            for step in range(r - 1, -1, -1):
                cyc.append((r1, (j_star + step) % r))
        else:
            cyc.append((r0, j_star))
            cyc.append((r1, j_star))
    return cyc


def verify_torus_cycle(r: int, cyc: List[Tuple[int, int]], expected_len: int, S: Set[Tuple[int, int]]) -> None:
    assert len(cyc) == expected_len, f"Expected {expected_len}, got {len(cyc)}"
    assert len(set(cyc)) == expected_len, "Torus cycle vertices not distinct"
    for idx in range(expected_len):
        (i1, j1) = cyc[idx]
        (i2, j2) = cyc[(idx + 1) % expected_len]
        assert (i1, j1) not in S, f"Cycle hits deleted vertex {(i1, j1)}"
        di = (i1 - i2) % r
        dj = (j1 - j2) % r
        adj_row = (di in (1, r - 1)) and (dj == 0)
        adj_col = (di == 0) and (dj in (1, r - 1))
        assert adj_row or adj_col, f"Non-adjacent torus vertices {(i1, j1)} and {(i2, j2)}"


def test_torus_comb_cycle() -> None:
    print("[3/5] Checking Comb Cycle Lemma on torus T_{4t} for t = 1..6 (random + adversarial S)...")
    rng = random.Random(20261130)
    for t in range(1, 7):
        r = 4 * t
        expected_len = r * r - 2 * t * r + 2 * t
        assert expected_len == 8 * t * t + 2 * t
        # Adversarial deletion sets: diagonal, all in one row, all in one col, alternating blocks
        adversarial = [
            {(i, i) for i in range(t)},
            {(0, j) for j in range(t)},
            {(i, 0) for i in range(t)},
            {(2 * i, i) for i in range(t)},
        ]
        for S in adversarial:
            cyc = torus_comb_cycle(r, t, S)
            verify_torus_cycle(r, cyc, expected_len, S)
        # Random deletion sets
        all_verts = [(i, j) for i in range(r) for j in range(r)]
        for _ in range(50):
            S = set(rng.sample(all_verts, t))
            cyc = torus_comb_cycle(r, t, S)
            verify_torus_cycle(r, cyc, expected_len, S)
    print("      PASSED (exact comb cycles verified across all adversarial and 300 random deletion sets).")


def build_subdiv_torus_3(r: int) -> Tuple[Dict[int, Set[int]], Dict[Tuple[int, int], int], Dict[Tuple[Tuple[int, int], Tuple[int, int]], List[int]]]:
    """Build 3-subdivision of T_r = C_r box C_r (every edge replaced by a path of length 3)."""
    adj: Dict[int, Set[int]] = {}
    branch_id: Dict[Tuple[int, int], int] = {}
    nxt = 0
    for i in range(r):
        for j in range(r):
            branch_id[(i, j)] = nxt
            adj[nxt] = set()
            nxt += 1
    edge_paths: Dict[Tuple[Tuple[int, int], Tuple[int, int]], List[int]] = {}
    for i in range(r):
        for j in range(r):
            u = (i, j)
            for v in [((i + 1) % r, j), (i, (j + 1) % r)]:
                bu, bv = branch_id[u], branch_id[v]
                w1, w2 = nxt, nxt + 1
                nxt += 2
                adj[w1] = {bu, w2}
                adj[w2] = {w1, bv}
                adj[bu].add(w1)
                adj[bv].add(w2)
                edge_paths[(u, v)] = [bu, w1, w2, bv]
                edge_paths[(v, u)] = [bv, w2, w1, bu]
    return adj, branch_id, edge_paths


def test_subdiv_torus_unbounded() -> None:
    print("[4/5] Checking 3-subdivided torus H_t = (T_{4t})_3 for unbounded multiplicative violation...")
    rng = random.Random(20261201)
    for t in [1, 2, 3, 4]:
        r = 4 * t
        adj, branch_id, edge_paths = build_subdiv_torus_3(r)
        id_to_branch = {bid: coord for coord, bid in branch_id.items()}
        m = sum(len(nb) for nb in adj.values()) // 2
        k = 3 * (8 * t * t + 2 * t)
        assert m == 96 * t * t
        assert k == 24 * t * t + 6 * t
        assert is_connected(adj)
        # Verify every vertex x of H_t has N[x] touching at most one branch vertex
        branch_set = set(branch_id.values())
        touched_branch: Dict[int, Set[int]] = {}
        for x in adj:
            tb = ({x} | adj[x]) & branch_set
            assert len(tb) <= 1, f"Vertex {x} touches >1 branch vertices: {tb}"
            touched_branch[x] = tb

        # Test 25 random sets D of size t in H_t: lift comb cycle to H_t - N[D]
        all_nodes = list(adj.keys())
        for _ in range(25):
            D = rng.sample(all_nodes, t)
            forb: Set[int] = set()
            S: Set[Tuple[int, int]] = set()
            for x in D:
                forb.add(x)
                forb |= adj[x]
                for b in touched_branch[x]:
                    S.add(id_to_branch[b])
            base_cyc = torus_comb_cycle(r, t, S)
            lifted: List[int] = []
            for idx in range(len(base_cyc)):
                u = base_cyc[idx]
                v = base_cyc[(idx + 1) % len(base_cyc)]
                lifted.extend(edge_paths[(u, v)][:-1])
            verify_cycle(adj, lifted, k, forb)

        # Check arithmetic bounds
        assert m + 1 < 4 * (k + 2), "Bound (m+1)/(k+2) should be < 4"
        assert 4 * (t + 1) * (k + 2) > (t + 1) * (m + 1), "Ratio should exceed (t+1)/4"
        ratio = (t + 1) * (k + 2) / (m + 1)
        print(f"      t={t}: r={r:2d}, m={m:4d}, k={k:3d}, iota>={t+1}, (m+1)/(k+2)={(m+1)/(k+2):.4f}, ratio>={ratio:.4f}")
    print("      PASSED (unbounded multiplicative violation ratio > (t+1)/4 verified).")


# ---------------------------------------------------------------------------
# Construction 4: Small cubic counterexample GP(8, 2) at k = 11
# ---------------------------------------------------------------------------

def test_small_cubic_gp82() -> None:
    print("[5/5] Checking small 3-regular counterexample GP(8, 2) at k = 11...")
    nn, step = 8, 2
    n = 2 * nn
    adj: Dict[int, Set[int]] = {i: set() for i in range(n)}
    for i in range(nn):
        for u, v in [(i, (i + 1) % nn), (i, nn + i), (nn + i, nn + (i + step) % nn)]:
            adj[u].add(v)
            adj[v].add(u)
    m = sum(len(nb) for nb in adj.values()) // 2
    assert n == 16 and m == 24 and is_connected(adj)

    def find_cycle_11(rem: Set[int]) -> List[int]:
        for start in sorted(rem):
            stack = [(start, [start], {start})]
            while stack:
                u, path, vis = stack.pop()
                if len(path) == 11:
                    if start in adj[u]:
                        return path
                    continue
                for w in adj[u]:
                    if w in rem and w > start and w not in vis:
                        stack.append((w, path + [w], vis | {w}))
        raise AssertionError("No C_11 found")

    for v in range(n):
        forb = {v} | adj[v]
        rem = set(range(n)) - forb
        cyc = find_cycle_11(rem)
        verify_cycle(adj, cyc, 11, forb)
    assert 2 * (11 + 2) > m + 1
    print("      PASSED (GP(8, 2): n=16, m=24, k=11, iota >= 2 > 25/13 = 1.9231).")


if __name__ == "__main__":
    test_subdiv_k4()
    test_chained_k4()
    test_torus_comb_cycle()
    test_subdiv_torus_unbounded()
    test_small_cubic_gp82()
    print("\nALL CHECKS PASSED.")
