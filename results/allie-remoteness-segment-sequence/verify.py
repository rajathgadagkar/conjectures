#!/usr/bin/env python3
"""
Standalone verifier for the counterexample to Conjecture 4.4 of
Allie, Du Preez, Hefty, and Mafunda (arXiv:2611.27685v1, Nov 2026),
"Proximity and Remoteness in Trees with given Segment Sequence".

Conjecture 4.4 claims that for every segment sequence D, a D-tree with
minimum remoteness is either starlike (1 branch vertex) or a (Delta, 2)-D-tree
(2 branch vertices).

We exhibit the segment sequence:
    D = (500, 100, 10, 10, 10, 10, 10, 1, 1, 1, 1, 1, 1, 1)
of 14 segments (order n = 658) and an explicit (8, 3)-D-tree T* with
3 branch vertices whose maximum transmission is 201,252 (remoteness 201252/657),
strictly smaller than:
  - the unique starlike D-tree (max transmission 209,082), and
  - every (Delta, 2)-D-tree (minimum possible max transmission 201,282).

All tree checks and distances for T* and the best starlike / (Delta, 2) trees
are independently verified from scratch via raw BFS on explicit vertex-edge graphs.
"""

from collections import deque
from fractions import Fraction

D_SEQ = [500, 100, 10, 10, 10, 10, 10, 1, 1, 1, 1, 1, 1, 1]
M = sum(D_SEQ)  # 657
N = M + 1       # 658
C_D = sum(l * (l + 1) // 2 for l in D_SEQ)  # 130582


def build_raw_tree(n_branch, internal_edges, leaf_lists):
    """Build an explicit undirected graph (n_vertices, edge_list)."""
    edges = []
    nxt = n_branch
    for u, v, length in internal_edges:
        assert length >= 1
        prev = u
        for _ in range(length - 1):
            edges.append((prev, nxt))
            prev = nxt
            nxt += 1
        edges.append((prev, v))
    for b in range(n_branch):
        for length in leaf_lists[b]:
            assert length >= 1
            prev = b
            for _ in range(length):
                edges.append((prev, nxt))
                prev = nxt
                nxt += 1
    return nxt, edges


def analyze_graph_bfs(n, edges):
    """
    Independently verify that (n, edges) is a tree, extract its exact segment
    sequence and branch-vertex degrees, and compute sigma(v) for ALL n vertices
    via raw BFS.
    """
    assert len(edges) == n - 1, f"Expected {n-1} edges, got {len(edges)}"
    adj = [[] for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u].append(v)
        adj[v].append(u)

    # Compute exact transmission sigma(v) for every vertex via BFS
    transmissions = []
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    q.append(v)
        assert all(d >= 0 for d in dist), "Graph is not connected!"
        transmissions.append(sum(dist))

    # Extract segment sequence directly from vertex degrees
    degs = [len(adj[u]) for u in range(n)]
    branch_vertices = [u for u in range(n) if degs[u] >= 3]
    leaves = [u for u in range(n) if degs[u] == 1]
    terminals = set(branch_vertices) | set(leaves)

    seen_edges = set()
    segments = []
    for u in terminals:
        for v in adj[u]:
            e = (min(u, v), max(u, v))
            if e in seen_edges:
                continue
            seen_edges.add(e)
            length = 1
            prev, curr = u, v
            while curr not in terminals:
                assert degs[curr] == 2
                nxts = [w for w in adj[curr] if w != prev]
                assert len(nxts) == 1
                nxt = nxts[0]
                e2 = (min(curr, nxt), max(curr, nxt))
                assert e2 not in seen_edges
                seen_edges.add(e2)
                prev, curr = curr, nxt
                length += 1
            segments.append(length)
    assert len(seen_edges) == n - 1, "Not all edges covered by segments!"
    segments.sort(reverse=True)

    return {
        "n": n,
        "max_transmission": max(transmissions),
        "remoteness": Fraction(max(transmissions), n - 1),
        "branch_degrees": sorted((degs[u] for u in branch_vertices), reverse=True),
        "num_branch_vertices": len(branch_vertices),
        "segment_sequence": segments,
        "transmissions": transmissions,
    }


def main():
    print(f"Segment sequence D = {D_SEQ}")
    print(f"k = {len(D_SEQ)}, M = sum(D) = {M}, n = {N}, C(D) = {C_D}\n")

    # 1. Construct and BFS-verify the (8, 3)-D-tree counterexample T*
    # Branch vertices: 0 --100-- 1 --500-- 2
    # Leaves: 7x(1) at 0, 2x(10) at 1, 3x(10) at 2
    n_star, edges_star = build_raw_tree(
        3,
        [(0, 1, 100), (1, 2, 500)],
        [[1] * 7, [10] * 2, [10] * 3],
    )
    res_star = analyze_graph_bfs(n_star, edges_star)
    assert res_star["n"] == N
    assert res_star["segment_sequence"] == D_SEQ
    assert res_star["num_branch_vertices"] == 3
    assert res_star["branch_degrees"] == [8, 4, 4]
    assert res_star["max_transmission"] == 201252
    print(f"[PASS] Counterexample T* (raw BFS over all {N} vertices):")
    print(f"       branch vertices = {res_star['num_branch_vertices']} (degrees {res_star['branch_degrees']})")
    print(f"       max transmission = {res_star['max_transmission']} (excess = {res_star['max_transmission'] - C_D})")
    print(f"       remoteness = {res_star['remoteness']} = {float(res_star['remoteness']):.6f}\n")

    # 2. Construct and BFS-verify the unique starlike D-tree T_1
    n_s1, edges_s1 = build_raw_tree(1, [], [D_SEQ])
    res_s1 = analyze_graph_bfs(n_s1, edges_s1)
    assert res_s1["segment_sequence"] == D_SEQ
    assert res_s1["num_branch_vertices"] == 1
    assert res_s1["max_transmission"] == 209082
    assert res_star["max_transmission"] < res_s1["max_transmission"]
    print(f"[PASS] Unique starlike D-tree T_1 (raw BFS):")
    print(f"       max transmission = {res_s1['max_transmission']} (excess = {res_s1['max_transmission'] - C_D})")
    print(f"       margin over T*: +{res_s1['max_transmission'] - res_star['max_transmission']}\n")

    # 3. Exhaustively check ALL (Delta, 2)-D-trees!
    # Every (Delta, 2)-D-tree is uniquely determined (up to swapping the two
    # branch vertices) by choosing one segment L in D as the internal segment
    # and partitioning the remaining 13 segments into multisets A, B with
    # |A| >= 2 and |B| >= 2.
    types = [(500, 1), (100, 1), (10, 5), (1, 7)]
    vals = [v for v, _ in types]
    best_d2 = None
    total_d2_isomorphism_classes = 0

    for ti, (L, cnt) in enumerate(types):
        rem = [c - (1 if i == ti else 0) for i, (_, c) in enumerate(types)]
        seen_unordered = set()
        for a0 in range(rem[0] + 1):
            for a1 in range(rem[1] + 1):
                for a2 in range(rem[2] + 1):
                    for a3 in range(rem[3] + 1):
                        a_tup = (a0, a1, a2, a3)
                        b_tup = tuple(rem[i] - a_tup[i] for i in range(4))
                        cntA = sum(a_tup)
                        cntB = sum(b_tup)
                        if cntA < 2 or cntB < 2:
                            continue
                        key = (min(a_tup, b_tup), max(a_tup, b_tup))
                        if key in seen_unordered:
                            continue
                        seen_unordered.add(key)
                        total_d2_isomorphism_classes += 1

                        sumA = sum(a_tup[i] * vals[i] for i in range(4))
                        sumB = sum(b_tup[i] * vals[i] for i in range(4))
                        assert sumA + sumB + L == M
                        maxA = max(vals[i] for i in range(4) if a_tup[i] > 0)
                        maxB = max(vals[i] for i in range(4) if b_tup[i] > 0)

                        sigA = C_D + L * sumB + maxA * (M - maxA)
                        sigB = C_D + L * sumA + maxB * (M - maxB)
                        max_sig = max(sigA, sigB)
                        assert max_sig >= 201282, f"Unexpectedly small (Delta, 2) tree: {L}, {a_tup}, {b_tup} -> {max_sig}"
                        if best_d2 is None or max_sig < best_d2[0]:
                            best_d2 = (max_sig, L, a_tup, b_tup)

    # Independently BFS-verify the optimal (Delta, 2)-D-tree!
    best_sig, best_L, best_a, best_b = best_d2
    listA = [vals[i] for i in range(4) for _ in range(best_a[i])]
    listB = [vals[i] for i in range(4) for _ in range(best_b[i])]
    n_d2, edges_d2 = build_raw_tree(2, [(0, 1, best_L)], [listA, listB])
    res_d2 = analyze_graph_bfs(n_d2, edges_d2)
    assert res_d2["segment_sequence"] == D_SEQ
    assert res_d2["num_branch_vertices"] == 2
    assert res_d2["max_transmission"] == best_sig == 201282
    assert res_star["max_transmission"] < res_d2["max_transmission"]

    print(f"[PASS] Exhaustive check of all {total_d2_isomorphism_classes} non-isomorphic (Delta, 2)-D-trees:")
    print(f"       minimum max transmission = {best_sig} (excess = {best_sig - C_D})")
    print(f"       attained by internal L={best_L}, A={listA}, B={listB}")
    print(f"       independently confirmed by raw BFS: {res_d2['max_transmission']}")
    print(f"       margin over T*: +{best_sig - res_star['max_transmission']}\n")
    print("CONCLUSION: Conjecture 4.4 of arXiv:2611.27685v1 is FALSE.")


if __name__ == "__main__":
    main()
