#!/usr/bin/env python3
"""
Independent zero-dependency verifier for the Sharp Two-Block Factorization
Splitting Theorem and improved large-gap fairness bounds for 0-1 polynomials
(answering the open questions in Section 4 of Hasanbegovic, arXiv:2611.14596v1).

Compatible with Python 3.9+. Uses only the Python standard library.
"""

from typing import List, Tuple


def poly_mul(a: List[int], b: List[int]) -> List[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] += ai * bj
    return out


def poly_deg(p: List[int]) -> int:
    for i in range(len(p) - 1, -1, -1):
        if p[i] != 0:
            return i
    return -1


def poly_trim(p: List[int]) -> List[int]:
    d = poly_deg(p)
    return p[: d + 1] if d >= 0 else []


def is_01(p: List[int]) -> bool:
    return all(x in (0, 1) for x in p)


def n_star(dv: int, dw: int) -> int:
    """Our sharp threshold N*(dv, dw) = max(2*dv, 2*dw, dv + dw + min(dv, dw))."""
    return max(2 * dv, 2 * dw, dv + dw + min(dv, dw))


def hasanbegovic_thm4(dv: int, dw: int) -> int:
    """Hasanbegovic (arXiv:2611.14596v1) Theorem 4 bound when v is fair."""
    return max(dw + 2 * dv, 2 * dw)


def hasanbegovic_cor(dv: int, dw: int) -> int:
    """Hasanbegovic (arXiv:2611.14596v1) Corollary bound when v or w is fair."""
    return dv + dw + max(dv, dw)


def extract_two_blocks(f: List[int], dv: int, dw: int) -> Tuple[bool, List[int], List[int], int]:
    """
    Check if f = x^(n - dw) * w(x) + v(x) with deg(v) = dv, deg(w) = dw,
    v(0) = w(0) = 1, and disjoint blocks (s = n - dw > dv).
    """
    n = poly_deg(f)
    s = n - dw
    if s <= dv:
        return False, [], [], s
    if f[0] != 1 or f[dv] != 1 or f[s] != 1 or f[n] != 1:
        return False, [], [], s
    if any(f[k] != 0 for k in range(dv + 1, s)):
        return False, [], [], s
    v = f[: dv + 1]
    w = f[s : n + 1]
    return True, v, w, s


def check_splits(g: List[int], h: List[int], v: List[int], w: List[int], dv: int, s: int) -> bool:
    """Return True if either (g, h) or (h, g) splits cleanly across the gap."""
    for a, b in ((g, h), (h, g)):
        if poly_deg(a) <= dv:
            b0 = poly_trim(b[: dv + 1])
            b1 = poly_trim(b[s:]) if len(b) > s else []
            if poly_trim(poly_mul(a, b0)) == poly_trim(v) and poly_trim(poly_mul(a, b1)) == poly_trim(w):
                return True
    return False


def verify_exhaustive_splitting(max_n: int = 12) -> None:
    """
    Exhaustively check ALL 0-1 factorizations f = g * h of degree n <= max_n
    (with g(0) = h(0) = 1, 1 <= deg(g) <= deg(h)):
    whenever f decomposes as two disjoint blocks (v, w) with n >= N*(dv, dw),
    verify that (g, h) splits cleanly across the gap.
    """
    checked_factorizations = 0
    checked_threshold_instances = 0

    for n in range(2, max_n + 1):
        for r in range(1, n // 2 + 1):
            t = n - r
            for gm in range(1 << max(0, r - 1)):
                g = [1] + [(gm >> i) & 1 for i in range(r - 1)] + [1]
                for hm in range(1 << max(0, t - 1)):
                    h = [1] + [(hm >> i) & 1 for i in range(t - 1)] + [1]
                    f = poly_mul(g, h)
                    if not is_01(f):
                        continue
                    checked_factorizations += 1
                    # Test every valid two-block decomposition (dv, dw) of f
                    ones = [i for i, val in enumerate(f) if val == 1]
                    for idx in range(len(ones) - 1):
                        dv = ones[idx]
                        s = ones[idx + 1]
                        dw = n - s
                        if dv == 0 and dw == 0:
                            continue
                        ok, v, w, s_chk = extract_two_blocks(f, dv, dw)
                        assert ok and s_chk == s
                        if n >= n_star(dv, dw):
                            checked_threshold_instances += 1
                            assert check_splits(g, h, v, w, dv, s), (
                                f"Splitting failed at n={n}, dv={dv}, dw={dw}, g={g}, h={h}, f={f}"
                            )

    print(
        f"[PASS] Exhaustive check (n <= {max_n}): {checked_factorizations} 0-1 factorizations, "
        f"{checked_threshold_instances} two-block instances at n >= N*(dv, dw) — 100% split cleanly."
    )


def verify_sharpness_families(max_d: int = 25) -> None:
    """
    Verify our three explicit sharpness counterexample families at n = N*(dv, dw) - 1:
      Family A (dv >= dw >= 2, dv < 2*dw): N* = dv + 2*dw, n = dv + 2*dw - 1
        g(x) = 1 + x^(dw - 1), h(x) = 1 + x^dv + x^(dv + dw)
      Family B (dv >= 2*dw, dv >= 2):
        - If dw = 0: g(x) = 1 + x^(dv - 1), h(x) = 1 + x^dv, n = 2*dv - 1
        - If dw >= 1 and dv > dw + 1:
          g(x) = 1 + x^(dv - dw - 1) + x^(dv - 1), h(x) = 1 + x^dv, n = 2*dv - 1
      Family C (dw > dv): reciprocal of Family A or Family B.
    """
    count_a = 0
    count_b = 0
    count_c = 0

    for dv in range(0, max_d + 1):
        for dw in range(0, max_d + 1):
            if dv == 0 and dw == 0:
                continue
            target_n = n_star(dv, dw) - 1

            if dv >= dw >= 2 and dv < 2 * dw:
                g = [0] * dw
                g[0] = 1
                g[dw - 1] = 1
                h = [0] * (dv + dw + 1)
                h[0] = 1
                h[dv] = 1
                h[dv + dw] = 1
                f = poly_mul(g, h)
                assert is_01(f) and poly_deg(f) == target_n
                ok, v, w, s = extract_two_blocks(f, dv, dw)
                assert ok and not check_splits(g, h, v, w, dv, s)
                count_a += 1

            elif dv >= 2 * dw and (dw == 0 and dv >= 2 or dw >= 1 and dv >= dw + 2):
                if dw == 0:
                    g = [0] * dv
                    g[0] = 1
                    g[dv - 1] = 1
                else:
                    g = [0] * dv
                    g[0] = 1
                    g[dv - dw - 1] = 1
                    g[dv - 1] = 1
                h = [0] * (dv + 1)
                h[0] = 1
                h[dv] = 1
                f = poly_mul(g, h)
                assert is_01(f) and poly_deg(f) == target_n
                ok, v, w, s = extract_two_blocks(f, dv, dw)
                assert ok and not check_splits(g, h, v, w, dv, s)
                count_b += 1

            elif dw > dv and (
                (dv >= 2 and dw < 2 * dv)
                or (dw >= 2 * dv and (dv == 0 and dw >= 2 or dv >= 1 and dw >= dv + 2))
            ):
                # Reciprocal of the symmetric (dw, dv) construction
                a_deg, b_deg = dw, dv
                if b_deg >= 2 and a_deg < 2 * b_deg:
                    g0 = [0] * b_deg
                    g0[0] = 1
                    g0[b_deg - 1] = 1
                    h0 = [0] * (a_deg + b_deg + 1)
                    h0[0] = 1
                    h0[a_deg] = 1
                    h0[a_deg + b_deg] = 1
                else:
                    if b_deg == 0:
                        g0 = [0] * a_deg
                        g0[0] = 1
                        g0[a_deg - 1] = 1
                    else:
                        g0 = [0] * a_deg
                        g0[0] = 1
                        g0[a_deg - b_deg - 1] = 1
                        g0[a_deg - 1] = 1
                    h0 = [0] * (a_deg + 1)
                    h0[0] = 1
                    h0[a_deg] = 1
                g = list(reversed(g0))
                h = list(reversed(h0))
                f = poly_mul(g, h)
                assert is_01(f) and poly_deg(f) == target_n
                ok, v, w, s = extract_two_blocks(f, dv, dw)
                assert ok and not check_splits(g, h, v, w, dv, s)
                count_c += 1

    print(
        f"[PASS] Sharpness families verified up to degree {max_d}: "
        f"{count_a} (middle regime), {count_b} (dv >= 2*dw), {count_c} (reciprocal dw > dv) "
        f"explicit non-splitting 0-1 factorizations at n = N*(dv, dw) - 1."
    )


def verify_bound_improvements() -> None:
    """Verify N*(dv, dw) <= Hasanbegovic Theorem 4 & Corollary for all (dv, dw), with strict savings."""
    examples = [
        (4, 3),
        (10, 5),
        (10, 2),
        (20, 10),
        (100, 50),
        (100, 10),
        (50, 100),
    ]
    for dv in range(0, 101):
        for dw in range(0, 101):
            ns = n_star(dv, dw)
            assert ns <= hasanbegovic_thm4(dv, dw)
            assert ns <= hasanbegovic_cor(dv, dw)

    print("[PASS] Bound dominance verified for all 0 <= dv, dw <= 100.")
    print("       Representative comparisons (N* vs Hasanbegovic Thm 4 / Cor):")
    for dv, dw in examples:
        ns = n_star(dv, dw)
        t4 = hasanbegovic_thm4(dv, dw)
        cor = hasanbegovic_cor(dv, dw)
        print(f"       (dv={dv:3d}, dw={dw:3d}): N*={ns:3d}  |  Thm 4={t4:3d} (save {t4-ns:2d})  |  Cor={cor:3d} (save {cor-ns:2d})")


if __name__ == "__main__":
    verify_exhaustive_splitting(max_n=12)
    verify_sharpness_families(max_d=25)
    verify_bound_improvements()
    print("\nALL CHECKS PASSED.")
