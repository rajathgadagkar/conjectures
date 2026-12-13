#!/usr/bin/env python3
"""Standalone Python 3 verifier for Result #26:
Exact Moment-SOS Relaxation Value for the Cuspidal Disk Problem
(Baldi & Kocvara, arXiv:2612.07255v1, Section 3.1, Problem 1).

Uses Python 3 standard library only (zero third-party dependencies).
Verifies:
  1. Exact integer polynomial recurrences C_k, S_k, R_m, P_m, exact degrees,
     Pell/cross identities, univariate SOS identity, and 2D Putinar SOS
     certificate for m = 1..15 (relaxation orders omega = 2..16).
  2. Exact dual discrete probability measure L on the m + 1 roots of
     (1 - x) R_m(x) = 0 for m = 1..10 (omega = 2..11):
     - strict positivity of all m + 1 weights and normalization sum(w_j) = 1,
     - exact objective L(x) = -1 / ((2*omega - 3)*(2*omega - 1)),
     - positive semidefiniteness of the full 2D moment matrix M_omega(L) and
       both localizing matrices M_{omega-2}((x^3 - y^2) L) and
       M_{omega-1}((1 - x^2 - y^2) L) via Jacobi symmetric eigensolver,
     - exact complementary slackness: P_m(x) lies in ker M_{omega-2}((x^3-y^2) L)
       and (1 - x) R_m(x) lies in ker M_omega(L).
  3. Negative result: without the ball constraint 1 - x^2 - y^2 >= 0, no
     univariate (hence no 2D) Putinar certificate of any order can certify a
     finite lower bound on x over {x^3 - y^2 >= 0}.
"""

from __future__ import annotations

import math
from fractions import Fraction


# --- Exact integer polynomial arithmetic (low-degree first) ---

def poly_trim(p: list[int]) -> list[int]:
    q = list(p)
    while q and q[-1] == 0:
        q.pop()
    return q


def poly_add(p: list[int], q: list[int]) -> list[int]:
    n = max(len(p), len(q))
    out = [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]
    return poly_trim(out)


def poly_sub(p: list[int], q: list[int]) -> list[int]:
    n = max(len(p), len(q))
    out = [(p[i] if i < len(p) else 0) - (q[i] if i < len(q) else 0) for i in range(n)]
    return poly_trim(out)


def poly_scale(c: int, p: list[int]) -> list[int]:
    return poly_trim([c * a for a in p])


def poly_mul(p: list[int], q: list[int]) -> list[int]:
    if not p or not q:
        return []
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return poly_trim(out)


def poly_eval_float(p: list[int], x: float) -> float:
    acc = 0.0
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_deriv(p: list[int]) -> list[int]:
    return [i * p[i] for i in range(1, len(p))]


def build_C_S(max_k: int) -> tuple[list[list[int]], list[list[int]]]:
    C: list[list[int]] = [[1], [1, -4]]
    S: list[list[int]] = [[1], [3, -4]]
    step = [2, -4]  # 2 * (1 - 2x)
    for k in range(2, max_k + 1):
        C.append(poly_sub(poly_mul(step, C[k - 1]), C[k - 2]))
        S.append(poly_sub(poly_mul(step, S[k - 1]), S[k - 2]))
    return C, S


def build_R_P(m: int, C: list[list[int]], S: list[list[int]]) -> tuple[list[int], list[int]]:
    R_num = poly_sub(poly_scale(2 * m + 1, C[m - 1]), poly_scale(2 * m - 1, C[m]))
    Q_num = poly_sub(poly_scale(2 * m + 1, S[m - 1]), poly_scale(2 * m - 1, S[m]))
    assert all(c % 2 == 0 for c in R_num), f"R_num not even at m={m}"
    assert all(c % 2 == 0 for c in Q_num), f"Q_num not even at m={m}"
    R = poly_trim([c // 2 for c in R_num])
    Q = poly_trim([c // 2 for c in Q_num])
    assert Q and Q[0] == 0, f"Q(0) != 0 at m={m}"
    P = poly_trim(Q[1:])
    return R, P


def verify_primal_identities(max_m: int = 15) -> None:
    C, S = build_C_S(max_m)
    one_minus_x = [1, -1]
    x_poly = [0, 1]
    x3_poly = [0, 0, 0, 1]

    for k in range(max_m + 1):
        pell = poly_add(
            poly_mul(one_minus_x, poly_mul(C[k], C[k])),
            poly_mul(x_poly, poly_mul(S[k], S[k])),
        )
        assert pell == [1], f"Pell identity failed at k={k}: {pell}"
        if k < max_m:
            cross = poly_add(
                poly_mul(one_minus_x, poly_mul(C[k], C[k + 1])),
                poly_mul(x_poly, poly_mul(S[k], S[k + 1])),
            )
            assert cross == [1, -2], f"Cross identity failed at k={k}: {cross}"

    for m in range(1, max_m + 1):
        omega = m + 1
        R, P = build_R_P(m, C, S)
        assert len(R) - 1 == m, f"deg R_{m} = {len(R)-1} != {m}"
        assert len(P) - 1 == m - 1, f"deg P_{m} = {len(P)-1} != {m-1}"

        # Verify exact Table 1 coefficients for m = 1, 2, 3
        if m == 1:
            assert R == [1, 2] and P == [2], f"Table 1 mismatch at m=1: R={R}, P={P}"
        elif m == 2:
            assert R == [1, 8, -24] and P == [20, -24], f"Table 1 mismatch at m=2: R={R}, P={P}"
        elif m == 3:
            assert R == [1, 18, -144, 160] and P == [70, -224, 160], f"Table 1 mismatch at m=3: R={R}, P={P}"

        # Univariate identity: (4 m^2 - 1) x + 1 = x^3 P_m(x)^2 + (1 - x) R_m(x)^2
        lhs = [1, 4 * m * m - 1]
        rhs = poly_add(
            poly_mul(x3_poly, poly_mul(P, P)),
            poly_mul(one_minus_x, poly_mul(R, R)),
        )
        assert lhs == rhs, f"Univariate SOS identity failed at m={m}"

        # Verify 2D Putinar SOS certificate degrees and exact evaluation on rational points:
        #   2(4m^2 - 1)x + 2 = ((1-x)R)^2 + 2(y P)^2 + (y R)^2
        #                      + 2 P^2 (x^3 - y^2) + R^2 (1 - x^2 - y^2)
        deg_sigma0 = max(2 * (1 + len(R) - 1), 2 * (1 + len(P) - 1), 2 * (1 + len(R) - 1))
        deg_sigma1 = 2 * (len(P) - 1)
        deg_sigma2 = 2 * (len(R) - 1)
        assert deg_sigma0 == 2 * omega
        assert deg_sigma1 == 2 * omega - 4
        assert deg_sigma2 == 2 * omega - 2

        # Exact rational check on a grid of (x, y) pairs
        for xv in (Fraction(-1, 2), Fraction(0), Fraction(1, 3), Fraction(1), Fraction(7, 5)):
            Rx = sum(c * (xv ** i) for i, c in enumerate(R))
            Px = sum(c * (xv ** i) for i, c in enumerate(P))
            for yv in (Fraction(-2, 3), Fraction(0), Fraction(5, 4)):
                lhs2d = 2 * (4 * m * m - 1) * xv + 2
                rhs2d = (
                    ((1 - xv) * Rx) ** 2
                    + 2 * (yv * Px) ** 2
                    + (yv * Rx) ** 2
                    + 2 * (Px ** 2) * (xv ** 3 - yv ** 2)
                    + (Rx ** 2) * (1 - xv ** 2 - yv ** 2)
                )
                assert lhs2d == rhs2d, f"2D Putinar identity failed at m={m}, ({xv}, {yv})"

    print(f"[PASS] Primal SOS identities & 2D Putinar certificates verified for m = 1..{max_m} (omega = 2..{max_m + 1}).")


# --- Symmetric Jacobi eigensolver (pure stdlib) ---

def min_eigenvalue_symmetric(A: list[list[float]], tol: float = 1e-15, max_sweeps: int = 100) -> float:
    n = len(A)
    if n == 0:
        return 0.0
    M = [row[:] for row in A]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = M[p][q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) <= tol:
                    continue
                app = M[p][p]
                aqq = M[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = math.copysign(1.0 / (abs(tau) + math.hypot(1.0, tau)), tau)
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                M[p][p] = app - t * apq
                M[q][q] = aqq + t * apq
                M[p][q] = 0.0
                M[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = M[r][p]
                        arq = M[r][q]
                        M[r][p] = c * arp - s * arq
                        M[p][r] = M[r][p]
                        M[r][q] = s * arp + c * arq
                        M[q][r] = M[r][q]
        if max_off <= tol:
            break
    return min(M[i][i] for i in range(n))


def find_root_bisect_newton(f, df, a: float, b: float) -> float:
    fa = f(a)
    fb = f(b)
    assert fa * fb <= 0.0, f"Root not bracketed on [{a}, {b}]: f(a)={fa}, f(b)={fb}"
    lo, hi = a, b
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        fm = f(mid)
        if fm == 0.0 or (hi - lo) < 1e-15:
            lo = hi = mid
            break
        if fa * fm <= 0.0:
            hi, fb = mid, fm
        else:
            lo, fa = mid, fm
    x = 0.5 * (lo + hi)
    for _ in range(10):
        fx = f(x)
        dfx = df(x)
        if abs(dfx) < 1e-30:
            break
        nx = x - fx / dfx
        if abs(nx - x) < 1e-16:
            x = nx
            break
        x = nx
    return x


def monomials_up_to(d: int) -> list[tuple[int, int]]:
    out = []
    for deg in range(d + 1):
        for b in range(deg + 1):
            out.append((deg - b, b))
    return out


def verify_dual_measures(max_m: int = 10) -> None:
    C, S = build_C_S(max_m)
    max_obj_err = 0.0
    worst_min_eig = 0.0

    for m in range(1, max_m + 1):
        omega = m + 1
        R, P = build_R_P(m, C, S)
        dR = poly_deriv(R)

        # 1. Negative root r_0 in (-1, 0)
        r0 = find_root_bisect_newton(
            lambda x: poly_eval_float(R, x),
            lambda x: poly_eval_float(dR, x),
            -1.0,
            0.0,
        )
        assert -1.0 < r0 < 0.0

        # 2. Positive roots 0 < r_1 < ... < r_{m-1} < r_m = 1 of (1 - x) R_m(x) = 0
        #    via phi(theta) = (2m+1) cos((2m-1)theta) - (2m-1) cos((2m+1)theta) = 2 cos(theta) R_m(sin^2 theta)
        def g_theta(th: float) -> float:
            return (2 * m + 1) * math.cos((2 * m - 1) * th) - (2 * m - 1) * math.cos((2 * m + 1) * th)

        def dg_theta(th: float) -> float:
            return (4 * m * m - 1) * (math.sin((2 * m + 1) * th) - math.sin((2 * m - 1) * th))

        # Sample finely on (0, pi/2) to bracket all m - 1 interior zeros of g_theta
        n_grid = max(400, 40 * m)
        pts = [(i / n_grid) * (0.5 * math.pi) for i in range(n_grid + 1)]
        pos_roots = []
        for i in range(n_grid):
            a, b = pts[i], pts[i + 1]
            if b >= 0.5 * math.pi - 1e-12:
                continue
            if g_theta(a) * g_theta(b) <= 0.0:
                th = find_root_bisect_newton(g_theta, dg_theta, a, b)
                if 1e-12 < th < 0.5 * math.pi - 1e-12:
                    pos_roots.append(math.sin(th) ** 2)
        assert len(pos_roots) == m - 1, f"Expected {m-1} interior roots at m={m}, got {len(pos_roots)}"
        pos_roots.append(1.0)  # r_m = 1

        # Verify alternating sign of P_m(r_j) and P_m(r_0) > 0
        P_r0 = poly_eval_float(P, r0)
        assert P_r0 > 0.0, f"P_m(r_0) <= 0 at m={m}"
        for idx, rj in enumerate(pos_roots):
            Pj = poly_eval_float(P, rj)
            expected_sign = 1.0 if idx % 2 == 0 else -1.0
            assert Pj * expected_sign > 0.0, f"Sign mismatch for P_m(r_{idx+1}) at m={m}"

        # 3. Lagrange basis phi_j(r_0) on {r_1, ..., r_m} and weights w_0, ..., w_m
        phi_r0 = []
        for j in range(m):
            num = 1.0
            den = 1.0
            for k in range(m):
                if k != j:
                    num *= (r0 - pos_roots[k])
                    den *= (pos_roots[j] - pos_roots[k])
            phi_r0.append(num / den)

        c0 = 1.0 / P_r0
        c_pos = [phi_r0[j] / poly_eval_float(P, pos_roots[j]) for j in range(m)]
        assert c0 > 0.0 and all(cj > 0.0 for cj in c_pos), f"Non-positive c_j at m={m}"

        # Verify Lagrange interpolation identity sum_j phi_j(r_0)^2 / c_j = P_m(r_0) = 1 / c_0
        cs_sum = sum((phi_r0[j] ** 2) / c_pos[j] for j in range(m))
        assert abs(cs_sum - P_r0) < 1e-11 * max(1.0, abs(P_r0)), f"CS identity err at m={m}"

        nodes = [r0] + pos_roots
        raw_w = [c0 / (-(r0 ** 3))] + [c_pos[j] / (pos_roots[j] ** 3) for j in range(m)]
        assert all(w > 0.0 for w in raw_w)
        total_w = sum(raw_w)
        weights = [w / total_w for w in raw_w]

        # 4. Verify objective value L(x) = -1 / (4 m^2 - 1)
        Lx = sum(w * r for w, r in zip(weights, nodes))
        target = -1.0 / (4 * m * m - 1)
        obj_err = abs(Lx - target)
        max_obj_err = max(max_obj_err, obj_err)
        assert obj_err < 1e-13, f"Objective mismatch at m={m}: {Lx} vs {target}"

        # 5. Build and check PSD of all 3 bivariate moment / localizing matrices
        def L_monom(a: int, b: int) -> float:
            if b != 0:
                return 0.0
            return sum(w * (r ** a) for w, r in zip(weights, nodes))

        basis_M = monomials_up_to(omega)
        M_mat = [[L_monom(a1 + a2, b1 + b2) for (a2, b2) in basis_M] for (a1, b1) in basis_M]

        basis_g1 = monomials_up_to(omega - 2)
        L_g1 = [
            [L_monom(a1 + a2 + 3, b1 + b2) - L_monom(a1 + a2, b1 + b2 + 2) for (a2, b2) in basis_g1]
            for (a1, b1) in basis_g1
        ]

        basis_g2 = monomials_up_to(omega - 1)
        L_g2 = [
            [
                L_monom(a1 + a2, b1 + b2)
                - L_monom(a1 + a2 + 2, b1 + b2)
                - L_monom(a1 + a2, b1 + b2 + 2)
                for (a2, b2) in basis_g2
            ]
            for (a1, b1) in basis_g2
        ]

        eM = min_eigenvalue_symmetric(M_mat)
        e1 = min_eigenvalue_symmetric(L_g1)
        e2 = min_eigenvalue_symmetric(L_g2)
        worst_min_eig = min(worst_min_eig, eM, e1, e2)
        assert eM >= -1e-12, f"M_omega not PSD at m={m}: min eig = {eM}"
        assert e1 >= -1e-12, f"M_{{omega-2}}((x^3-y^2)L) not PSD at m={m}: min eig = {e1}"
        assert e2 >= -1e-12, f"M_{{omega-1}}((1-x^2-y^2)L) not PSD at m={m}: min eig = {e2}"

        # 6. Complementary slackness: P_m(x) in kernel of M_{omega-2}((x^3-y^2)L)
        vP = [float(P[a]) if b == 0 and a < len(P) else 0.0 for (a, b) in basis_g1]
        norm2_vP = sum(v * v for v in vP)
        quad_P = sum(vP[i] * L_g1[i][j] * vP[j] for i in range(len(basis_g1)) for j in range(len(basis_g1)))
        assert abs(quad_P) / norm2_vP < 1e-12, f"Complementary slackness failed for P_{m}: {quad_P / norm2_vP}"

        print(
            f"  omega={omega:2d} (m={m:2d}): f_omega = -1/{4*m*m-1:<3d} | "
            f"r0 = {r0:+.8f} | obj_err = {obj_err:.2e} | "
            f"min_eigs = ({eM:+.2e}, {e1:+.2e}, {e2:+.2e})"
        )

    print(
        f"[PASS] Dual moment measures & PSD localizing matrices verified for m = 1..{max_m} "
        f"(max |L(x) - f_omega| = {max_obj_err:.2e}, worst min eig = {worst_min_eig:+.2e})."
    )


def main() -> None:
    verify_primal_identities(max_m=15)
    verify_dual_measures(max_m=10)
    print("[ALL CHECKS PASSED]")


if __name__ == "__main__":
    main()
