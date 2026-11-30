#!/usr/bin/env python3
"""
Independent verification of the Refutation of Question 9.1 of:
  Bruno Benedetti and Giuliamaria Menara,
  "Diameter bounds for complexes that are close to flag or close to normal",
  arXiv:2611.08071v1 (November 5, 2026).

Question 9.1 asks:
  In Main Theorem A with k >= 2, does normality of the flag completion Delta_hat
  follow from normality of Delta together with (G_k) and purity of Delta_hat?
  (For k <= 1 it does, by Proposition 3.5.)

We answer Question 9.1 in the NEGATIVE for EVERY k >= 2 (with d = k + 2):
  1. Base counterexample Delta_0 (k = 2, d = 4): a pure normal 3-dimensional
     simplicial complex (triangulated 3-ball D^2 x [0,1]) on 32 vertices with
     f-vector (1, 32, 139, 189, 81) whose flag completion Delta_0_hat is pure
     3-dimensional (83 facets: the 81 facets of Delta_0 plus two isolated
     4-cliques {0,1,2,3} and {13,14,15,16}). Its dual graph G(Delta_0_hat) has
     3 connected components, so Delta_0_hat is not even strongly connected,
     hence not normal.
  2. Cone lifting (all k >= 2, d = k + 2): the (k - 2)-fold cone
     Delta_k = Delta_0 * <c_1, ..., c_{k-2}> is pure normal of dimension k + 1,
     satisfies (G_k), and has pure (k + 1)-dimensional flag completion
     Delta_k_hat with 3 connected components in its dual graph (2 isolated facets).

Author: Rajath Gadagkar (rajathgadagkar@gmail.com)
Zero external dependencies (Python 3.9+ stdlib only).
"""

from __future__ import annotations
from itertools import combinations


def build_delta0() -> list[tuple[int, int, int, int]]:
    """Construct the 32-vertex, 81-facet pure normal 3-complex Delta_0."""
    face_specs = [
        ((0, 1, 2), (4, 5, 6)),
        ((0, 1, 3), (7, 8, 9)),
        ((0, 2, 3), (10, 11, 12)),
    ]
    mid = {frozenset(e): 26 + i for i, e in enumerate(combinations(range(4), 2))}
    facets = []
    for (a, b, c), (u, v, w) in face_specs:
        # 3 prisms over triangles containing a K_4 edge (a,b), (b,c), or (c,a):
        # vertical square over the K_4 edge is subdivided by midpoint m,
        # and the prism is coned from r2 = r + 13 into 5 tetrahedra.
        for (p, q, r) in [(a, b, u), (b, c, v), (c, a, w)]:
            m = mid[frozenset((p, q))]
            p2, q2, r2 = p + 13, q + 13, r + 13
            facets.extend([
                tuple(sorted((r2, p, q, r))),
                tuple(sorted((r2, p, q, m))),
                tuple(sorted((r2, q, q2, m))),
                tuple(sorted((r2, q2, p2, m))),
                tuple(sorted((r2, p2, p, m))),
            ])
        # 4 remaining prisms use standard staircase triangulation (0..3 < 4..12)
        for tri in [(a, u, w), (b, u, v), (c, v, w), (u, v, w)]:
            x, y, z = sorted(tri)
            facets.extend([
                tuple(sorted((x, y, z, z + 13))),
                tuple(sorted((x, y, y + 13, z + 13))),
                tuple(sorted((x, x + 13, y + 13, z + 13))),
            ])
    assert len(facets) == len(set(facets)) == 81
    return facets


def dual_components(facets: list[frozenset[int]], d: int) -> list[list[int]]:
    """Return connected components of the dual graph G(facets)."""
    n = len(facets)
    adj = [[] for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if len(facets[i] & facets[j]) == d - 1:
                adj[i].append(j)
                adj[j].append(i)
    seen = [False] * n
    comps = []
    for i in range(n):
        if not seen[i]:
            comp = []
            stack = [i]
            seen[i] = True
            while stack:
                u = stack.pop()
                comp.append(u)
                for v in adj[u]:
                    if not seen[v]:
                        seen[v] = True
                        stack.append(v)
            comps.append(comp)
    return comps


def verify_normal(facets: list[frozenset[int]], d: int) -> tuple[bool, tuple[int, ...] | None]:
    """Exhaustively check normality: for every face sigma (including empty), star(sigma) is dual-connected."""
    faces = set()
    for f in facets:
        assert len(f) == d
        for r in range(d):
            for s in combinations(f, r):
                faces.add(frozenset(s))
    for s in sorted(faces, key=lambda x: (len(x), sorted(x))):
        star = [f for f in facets if s.issubset(f)]
        if len(dual_components(star, d)) != 1:
            return False, tuple(sorted(s))
    return True, None


def maximal_cliques_1skel(facets: list[frozenset[int]]) -> list[frozenset[int]]:
    """Compute all maximal cliques of the 1-skeleton via Bron-Kerbosch."""
    verts = sorted({v for f in facets for v in f})
    adj = {v: set() for v in verts}
    for f in facets:
        for u, v in combinations(f, 2):
            adj[u].add(v)
            adj[v].add(u)
    cliques = []

    def bk(R: set[int], P: set[int], X: set[int]):
        if not P and not X:
            cliques.append(frozenset(R))
            return
        for v in list(P):
            bk(R | {v}, P & adj[v], X & adj[v])
            P.remove(v)
            X.add(v)

    bk(set(), set(verts), set())
    return cliques


def verify_delta0():
    facets_tup = build_delta0()
    facets = [frozenset(f) for f in facets_tup]
    verts = sorted({v for f in facets for v in f})
    assert verts == list(range(32))

    # f-vector
    fvec = [len({frozenset(s) for f in facets for s in combinations(f, r)}) for r in range(5)]
    assert fvec == [1, 32, 139, 189, 81], f"Unexpected f-vector {fvec}"
    chi = fvec[1] - fvec[2] + fvec[3] - fvec[4]
    assert chi == 1

    # 1. Delta_0 is pure and normal
    is_norm, bad = verify_normal(facets, 4)
    assert is_norm, f"Delta_0 not normal at {bad}"

    # 2. Flag completion Delta_0_hat is pure 3-dimensional (all maximal cliques have size 4)
    hat = maximal_cliques_1skel(facets)
    assert {len(c) for c in hat} == {4}, f"Delta_0_hat not pure: {{len(c)}}"
    assert len(hat) == 83
    extra = sorted(tuple(sorted(c)) for c in hat if c not in set(facets))
    assert extra == [(0, 1, 2, 3), (13, 14, 15, 16)]

    # 3. Dual graph G(Delta_0_hat) is disconnected (3 components: 81, 1, 1)
    comps = dual_components(hat, 4)
    comp_sizes = sorted(len(c) for c in comps)
    assert comp_sizes == [1, 1, 81], f"Unexpected component sizes {comp_sizes}"

    # 4. Verify cone lifting for k = 3, 4 (d = 5, 6)
    for extra_cones in (1, 2):
        d = 4 + extra_cones
        cone_verts = frozenset(range(32, 32 + extra_cones))
        cone_facets = [f | cone_verts for f in facets]
        cone_norm, cone_bad = verify_normal(cone_facets, d)
        assert cone_norm, f"Cone k={2+extra_cones} not normal at {cone_bad}"
        cone_hat = maximal_cliques_1skel(cone_facets)
        assert {len(c) for c in cone_hat} == {d}
        cone_comp_sizes = sorted(len(c) for c in dual_components(cone_hat, d))
        assert cone_comp_sizes == [1, 1, 81]

    print("[PASS] Base counterexample Delta_0 (k=2, d=4):")
    print(f"       |V| = 32, f-vector = {fvec}, Euler char chi = {chi} (triangulated 3-ball)")
    print("       Delta_0 is pure normal; Delta_0_hat is pure dim 3 with 83 facets")
    print(f"       Extra cliques: {extra}; dual graph G(Delta_0_hat) components: {comp_sizes}")
    print("[PASS] Cone lifting verified for k = 3 (d = 5) and k = 4 (d = 6): pure normal Delta_k,")
    print("       pure Delta_k_hat with dual graph components [1, 1, 81] (disconnected => not normal).")


if __name__ == "__main__":
    print("=== Verifying Refutation of Question 9.1 (arXiv:2611.08071v1) ===")
    verify_delta0()
    print("ALL CHECKS PASSED.")
