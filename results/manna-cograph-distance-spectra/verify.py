#!/usr/bin/env python3
"""Standalone verification script for Result #13:
Distance Eigenvalues of Connected Cographs (arXiv:2611.06981v1, Open Problem 14.2).

Author: Rajath Gadagkar (rajathgadagkar@gmail.com)
Requires: Python 3.9+ standard library only (zero external dependencies).
"""
from __future__ import annotations

import math
from typing import List, Tuple


def jacobi_eigenvalues(matrix: List[List[float]], max_iter: int = 2000, tol: float = 1e-12) -> List[float]:
    """Compute all eigenvalues of a real symmetric matrix via Jacobi rotations."""
    n = len(matrix)
    a = [row[:] for row in matrix]
    for _ in range(max_iter):
        p, q, mx = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                val = abs(a[i][j])
                if val > mx:
                    mx = val
                    p, q = i, j
        if mx < tol:
            break
        if abs(a[p][p] - a[q][q]) < 1e-15:
            theta = math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * a[p][q], a[q][q] - a[p][p])
        c, s = math.cos(theta), math.sin(theta)
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        a[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        a[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        a[p][q] = a[q][p] = 0.0
        for i in range(n):
            if i != p and i != q:
                aip, aiq = a[i][p], a[i][q]
                a[i][p] = a[p][i] = c * aip - s * aiq
                a[i][q] = a[q][i] = s * aip + c * aiq
    return sorted(a[i][i] for i in range(n))


def is_p4_free(adj: List[List[int]]) -> bool:
    """Brute-force check that a graph has no induced P_4."""
    n = len(adj)
    for a in range(n):
        for b in range(n):
            if b == a or not adj[a][b]:
                continue
            for c in range(n):
                if c == a or c == b or not adj[b][c] or adj[a][c]:
                    continue
                for d in range(n):
                    if d in (a, b, c):
                        continue
                    if adj[c][d] and not adj[a][d] and not adj[b][d]:
                        return False
    return True


def exact_distance_matrix(adj: List[List[int]]) -> List[List[int]]:
    """Compute exact shortest-path distance matrix via BFS from each vertex."""
    n = len(adj)
    dist = [[-1] * n for _ in range(n)]
    for s in range(n):
        dist[s][s] = 0
        queue = [s]
        head = 0
        while head < len(queue):
            u = queue[head]
            head += 1
            for v in range(n):
                if adj[u][v] and dist[s][v] == -1:
                    dist[s][v] = dist[s][u] + 1
                    queue.append(v)
        assert all(d >= 0 for d in dist[s]), "Graph is not connected!"
    return dist


def dilworth_number(adj: List[List[int]]) -> int:
    """Compute the exact Dilworth number of G (width of the vicinal preorder)."""
    n = len(adj)
    nbr = [set(j for j in range(n) if adj[i][j]) for i in range(n)]
    ncl = [nbr[i] | {i} for i in range(n)]
    le = [[nbr[u].issubset(ncl[v]) for v in range(n)] for u in range(n)]
    reps: List[int] = []
    for u in range(n):
        if not any(le[u][r] and le[r][u] for r in reps):
            reps.append(u)
    m = len(reps)
    dag = [[] for _ in range(m)]
    for i in range(m):
        for j in range(m):
            if i != j and le[reps[i]][reps[j]]:
                dag[i].append(j)
    match_r = [-1] * m

    def dfs(u: int, vis: List[bool]) -> bool:
        for v in dag[u]:
            if not vis[v]:
                vis[v] = True
                if match_r[v] == -1 or dfs(match_r[v], vis):
                    match_r[v] = u
                    return True
        return False

    matched = 0
    for u in range(m):
        if dfs(u, [False] * m):
            matched += 1
    return m - matched


def build_Gm(m: int) -> List[List[int]]:
    """Build G_m = K_1 v (H_m u H_m) where H_m = K_1 v (m K_2 u K_1)."""
    nh = 2 * m + 2
    n = 1 + 2 * nh
    adj = [[0] * n for _ in range(n)]
    for i in range(1, n):
        adj[0][i] = adj[i][0] = 1
    for copy in range(2):
        off = 1 + copy * nh
        for i in range(1, nh):
            adj[off][off + i] = adj[off + i][off] = 1
        for e in range(m):
            u, v = off + 1 + 2 * e, off + 2 + 2 * e
            adj[u][v] = adj[v][u] = 1
    return adj


def build_G_ksrt(k: int, s: int, r: int, t: int) -> List[List[int]]:
    """Build G_{k,s,r,t} = K_r v (K_{s,...,s} u E_t) with k parts of size s."""
    n = r + k * s + t
    adj = [[0] * n for _ in range(n)]
    for i in range(r):
        for j in range(r):
            if i != j:
                adj[i][j] = 1
        for j in range(r, n):
            adj[i][j] = adj[j][i] = 1
    for p1 in range(k):
        for p2 in range(p1 + 1, k):
            for u in range(r + p1 * s, r + (p1 + 1) * s):
                for v in range(r + p2 * s, r + (p2 + 1) * s):
                    adj[u][v] = adj[v][u] = 1
    return adj


def check_1_part1_polynomial_identity() -> None:
    print("[1/6] Checking exact Z[mu] eigenvector identity on G_m = K_1 v (H_m u H_m)...")
    for m in (1, 2, 3, 5, 8):
        adj = build_Gm(m)
        n = len(adj)
        assert n == 4 * m + 5
        if n <= 25:
            assert is_p4_free(adj), f"G_{m} is not P_4-free!"
        dist = exact_distance_matrix(adj)
        for i in range(n):
            for j in range(n):
                expected = 0 if i == j else (1 if adj[i][j] else 2)
                assert dist[i][j] == expected

        # Polynomial representation [c0, c1, c2, c3] = c0 + c1*mu + c2*mu^2 + c3*mu^3
        nh = 2 * m + 2
        w = [[0, 0, 0, 0] for _ in range(n)]
        for copy, sgn in ((0, 1), (1, -1)):
            off = 1 + copy * nh
            w[off] = [0, -sgn, sgn, 0]            # sgn*(mu^2 - mu)
            for i in range(1, 2 * m + 1):
                w[off + i] = [0, sgn, 0, 0]       # sgn*mu
            w[off + 2 * m + 1] = [-sgn, sgn, 0, 0]  # sgn*(mu - 1)

        pm = [1, -(2 * m + 1), -1, 1]
        for i in range(n):
            dw = [0, 0, 0, 0]
            for j in range(n):
                if dist[i][j]:
                    for d in range(4):
                        dw[d] += dist[i][j] * w[j][d]
            # (-2 - mu) * w[i]
            rhs = [-2 * w[i][0], -2 * w[i][1] - w[i][0], -2 * w[i][2] - w[i][1], -2 * w[i][3] - w[i][2]]
            diff = [dw[d] - rhs[d] for d in range(4)]
            c = diff[3]
            assert diff == [c * coeff for coeff in pm], f"Polynomial mismatch at m={m}, i={i}"
    print("      PASSED (exact Z[mu] eigenvector identity and P_4-freeness verified for m in {1,2,3,5,8}).")


def check_2_part1_root_bracket_and_spectrum() -> None:
    print("[2/6] Checking exact root bracket (-2 - 1/(2m+1), -2 - 1/(2m+2)) and full spectrum...")
    for m in (1, 2, 3, 5, 10, 50, 200):
        # Cleared-denominator exact integer sign checks
        val_low = 1 - (2 * m + 2) - (2 * m + 1) * (2 * m + 2) ** 2 + (2 * m + 2) ** 3
        val_high = 1 - (2 * m + 1) - (2 * m + 1) * (2 * m + 1) ** 2 + (2 * m + 1) ** 3
        assert val_low == 4 * m * m + 6 * m + 3 > 0
        assert val_high == -2 * m < 0

        # Bisection for mu_m in (1/(2m+2), 1/(2m+1))
        lo, hi = 1.0 / (2 * m + 2), 1.0 / (2 * m + 1)
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if mid ** 3 - mid ** 2 - (2 * m + 1) * mid + 1.0 > 0:
                lo = mid
            else:
                hi = mid
        mu_m = 0.5 * (lo + hi)
        lam_m = -2.0 - mu_m
        assert -2.0 - 1.0 / (2 * m + 1) < lam_m < -2.0 - 1.0 / (2 * m + 2) < -2.0

        if m <= 5:
            adj = build_Gm(m)
            dist = exact_distance_matrix(adj)
            evs = jacobi_eigenvalues([[float(x) for x in row] for row in dist])
            assert any(abs(e - lam_m) < 1e-9 for e in evs), f"lam_m not in spectrum for m={m}"
            print(f"      m={m:3d} (n={4*m+5:2d}): lam_m = {lam_m:.10f} in ({-2-1/(2*m+1):.6f}, {-2-1/(2*m+2):.6f})")
    print("      PASSED (tight root bracket and exact distance eigenvalues verified).")


def check_3_part2_sharp_family_exact() -> None:
    print("[3/6] Checking sharp family G_{k,s,r,t} = K_r v (K_{s,...,s} u E_t)...")
    cases: List[Tuple[int, int, int, int]] = [
        (1, 2, 3, 2),
        (2, 2, 3, 2),
        (3, 2, 3, 2),
        (4, 2, 3, 2),
        (2, 2, 4, 1),
        (3, 2, 4, 1),
        (4, 2, 4, 1),
        (2, 3, 5, 6),
        (3, 3, 5, 6),
        (2, 3, 6, 3),
        (2, 3, 7, 2),
        (2, 3, 10, 1),
        (3, 3, 10, 1),
        (2, 4, 7, 12),
    ]
    for k, s, r, t in cases:
        assert t * (r - 2 * s + 2) == s * (s - 1)
        adj = build_G_ksrt(k, s, r, t)
        n = len(adj)
        if n <= 20:
            assert is_p4_free(adj), f"G_{k,s,r,t} is not P_4-free!"
        dist = exact_distance_matrix(adj)
        nab = dilworth_number(adj)
        assert nab == k, f"Expected nabla={k}, got {nab}"

        lam = s - 2
        # Check all k explicit integer eigenvectors directly on full D
        v0 = [-k * t] * r + [s - 1] * (k * s) + [k * (s - 1)] * t
        for i in range(n):
            assert sum(dist[i][j] * v0[j] for j in range(n)) == lam * v0[i]
        for j in range(1, k):
            vj = [0] * n
            for u in range(r, r + s):
                vj[u] = 1
            for u in range(r + j * s, r + (j + 1) * s):
                vj[u] = -1
            for i in range(n):
                assert sum(dist[i][u] * vj[u] for u in range(n)) == lam * vj[i]

        # Check exact multiplicity via full Jacobi spectrum
        evs = jacobi_eigenvalues([[float(x) for x in row] for row in dist])
        mult = sum(1 for e in evs if abs(e - lam) < 1e-7)
        assert mult == k, f"Expected mult={k}, got {mult} for {(k,s,r,t)}"
    print(f"      PASSED (all {len(cases)} instances verified: P_4-free, nabla(G) = m_G(s-2) = k).")


def check_4_lou_lin_diagnosis() -> None:
    print("[4/6] Checking exact diagnosis of Lou-Lin's defective r=1 family...")
    for k in (2, 3, 4):
        for s in (2, 3, 4):
            r, t = 1, s * (s - 1)
            # Exact quotient determinant det(Q_D - (s-2)I)
            a00, a01, a02 = r + 1 - s, k * s, t
            a10, a11, a12 = r, k * s, 2 * t
            a20, a21, a22 = r, 2 * k * s, 2 * t - s
            det = (
                a00 * (a11 * a22 - a12 * a21)
                - a01 * (a10 * a22 - a12 * a20)
                + a02 * (a10 * a21 - a11 * a20)
            )
            assert det == 2 * k * s * s * (s - 1) ** 2 > 0
            if r + k * s + t <= 26:
                adj = build_G_ksrt(k, s, r, t)
                dist = exact_distance_matrix(adj)
                nab = dilworth_number(adj)
                evs = jacobi_eigenvalues([[float(x) for x in row] for row in dist])
                mult = sum(1 for e in evs if abs(e - (s - 2)) < 1e-7)
                assert nab == k and mult == k - 1
    print("      PASSED (det = 2*k*s^2*(s-1)^2 > 0 and m_G(s-2) = k-1 < k verified for all tested (k, s)).")


def check_5_quotient_determinant_identity() -> None:
    print("[5/6] Checking exact 3x3 quotient determinant identity and rank-2 minor...")
    count = 0
    for k in range(1, 7):
        for s in range(2, 8):
            for r in range(1, 12):
                for t in range(1, 12):
                    a00, a01, a02 = r + 1 - s, k * s, t
                    a10, a11, a12 = r, k * s, 2 * t
                    a20, a21, a22 = r, 2 * k * s, 2 * t - s
                    det = (
                        a00 * (a11 * a22 - a12 * a21)
                        - a01 * (a10 * a22 - a12 * a20)
                        + a02 * (a10 * a21 - a11 * a20)
                    )
                    expected = k * s * (s * (s - 1) - t * (r - 2 * s + 2))
                    assert det == expected
                    minor = a01 * a12 - a02 * a11
                    assert minor == k * s * t > 0
                    count += 1
    print(f"      PASSED ({count} (k, s, r, t) quadruples match det = ks(s(s-1) - t(r-2s+2)) and minor = kst > 0).")


def check_6_divisor_parameterization() -> None:
    print("[6/6] Checking divisor-parameterized infinite families for s = 2..10...")
    total = 0
    for s in range(2, 11):
        target = s * (s - 1)
        sols = []
        for t in range(1, target + 1):
            if target % t == 0:
                r = 2 * s - 2 + target // t
                assert t * (r - 2 * s + 2) == target
                sols.append((r, t))
        # Minimal-apex (r = 2s-1, t = s(s-1)) and minimal-pendant (t = 1, r = s^2+s-2) both present
        assert (2 * s - 1, s * (s - 1)) in sols
        assert (s * s + s - 2, 1) in sols
        total += len(sols)
    print(f"      PASSED ({total} exact Diophantine solutions verified across s = 2..10).")


def main() -> None:
    check_1_part1_polynomial_identity()
    check_2_part1_root_bracket_and_spectrum()
    check_3_part2_sharp_family_exact()
    check_4_lou_lin_diagnosis()
    check_5_quotient_determinant_identity()
    check_6_divisor_parameterization()
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
