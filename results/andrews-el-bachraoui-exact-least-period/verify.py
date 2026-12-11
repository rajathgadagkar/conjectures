#!/usr/bin/env python3
"""
Zero-dependency Python 3 verification suite for Result #25:
Exact Least Period of the Two-Color Partition Function G_k(q)
(Resolution of Remark 1 of Andrews and El Bachraoui, arXiv:2612.08279v1).
"""

import math
from fractions import Fraction


def active_odd_orders(k: int) -> list[int]:
    """Odd d >= 3 such that floor((2k - 3) / d) is odd."""
    return [d for d in range(3, 2 * k - 2, 2) if ((2 * k - 3) // d) % 2 == 1]


def least_period_S(k: int) -> int:
    """Exact least period M_k of S_k(x) = T_k(sqrt(x))."""
    m = 1
    for d in active_odd_orders(k):
        m = math.lcm(m, d)
    return m


def least_period_G(k: int) -> int:
    """Exact least period P_min(G_k) = 2 * M_k of G_k(q) = q T_k(q)."""
    return 2 * least_period_S(k)


def andrews_bound_G(k: int) -> int:
    """Andrews-El Bachraoui Theorem 2 period 2 * N_k = 2 * lcm(1, 3, ..., 2k-3)."""
    n_k = 1
    for d in range(3, 2 * k - 2, 2):
        n_k = math.lcm(n_k, d)
    return 2 * n_k


def compute_c_series(k_max: int, length: int) -> dict[int, list[int]]:
    """Compute exact integer coefficients c(k, n) = [x^n] S_k(x) for 2 <= k <= k_max."""
    series: dict[int, list[int]] = {2: [1] * length}
    for k in range(2, k_max):
        prev = series[k]
        nxt = [0] * length
        for n in range(length):
            val = prev[n]
            if n >= k - 1:
                val -= prev[n - (k - 1)]
            if n == k - 1:
                val += 1
            if n >= 2 * k - 1:
                val += nxt[n - (2 * k - 1)]
            nxt[n] = val
        series[k + 1] = nxt
    return series


def maximal_proper_divisors(n: int) -> list[int]:
    """Return all n // p for prime divisors p of n."""
    res = []
    temp = n
    p = 2
    while p * p <= temp:
        if temp % p == 0:
            res.append(n // p)
            while temp % p == 0:
                temp //= p
        p += 1
    if temp > 1:
        res.append(n // temp)
    return res


def suite_1_exact_least_period() -> None:
    """Verify exact least period of G_k(q) directly on power series for k = 2..9."""
    # Max M_k for k <= 9 is M_8 = 9009, so length = 20000 covers > 2 full periods.
    length = 20000
    series = compute_c_series(9, length)
    expected_P = {
        2: 2,
        3: 6,
        4: 30,
        5: 70,
        6: 630,
        7: 1386,
        8: 18018,
        9: 12870,
    }
    for k in range(2, 10):
        c = series[k]
        m_k = least_period_S(k)
        p_k = 2 * m_k
        assert p_k == expected_P[k], f"Unexpected P_min at k={k}: {p_k}"
        assert c[0] == 1, f"c({k}, 0) != 1"
        # Verify M_k is a period of c(k, .)
        for n in range(length - m_k):
            assert c[n + m_k] == c[n], f"Periodicity failed at k={k}, n={n}"
        # Verify no maximal proper divisor of M_k is a period of c(k, .)
        for d in maximal_proper_divisors(m_k):
            differs = any(c[n + d] != c[n] for n in range(min(length - d, m_k)))
            assert differs, f"Proper divisor {d} was unexpectedly a period at k={k}"
        # Verify G(k, n) = [n odd] * c(k, n//2) has exact least period 2 * M_k
        # (odd periods fail at n = 1 since G(k, 1) = 1 != 0 = G(k, 1 + odd))
        assert c[0] != 0
    print("[PASS] Suite 1: Exact least period verified directly on power series for k = 2..9")


def suite_2_q_chu_vandermonde() -> None:
    """Verify the finite q-Chu-Vandermonde identity and its m-th specialization over Q."""
    for q in [Fraction(2, 3), Fraction(-3, 5), Fraction(5, 7)]:
        for b in [Fraction(3, 4), Fraction(-2, 7), Fraction(11, 5)]:
            for m in range(0, 8):
                total = Fraction(0)
                num_a = Fraction(1)
                num_b = Fraction(1)
                den = Fraction(1)
                q_pow = Fraction(1)
                for j in range(m + 1):
                    total += (num_a * num_b / den) * q_pow
                    if j < m:
                        num_a *= (1 - q ** (-m + j))
                        num_b *= (1 - b * (q ** j))
                        den *= (1 - q ** (j + 1))
                        q_pow *= q
                assert total == b ** m, f"q-Chu-Vandermonde failed for q={q}, b={b}, m={m}"
        # Specialized form: sum_{j=0}^m (q^(-2m); q^2)_j / (q; q)_j * q^j = (-1)^m * q^(-m^2)
        for m in range(0, 8):
            total = Fraction(0)
            num = Fraction(1)
            den = Fraction(1)
            q_pow = Fraction(1)
            for j in range(m + 1):
                total += (num / den) * q_pow
                if j < m:
                    num *= (1 - q ** (-2 * m + 2 * j))
                    den *= (1 - q ** (j + 1))
                    q_pow *= q
            expected = ((-1) ** m) * (q ** (-(m * m)))
            assert total == expected, f"Specialized identity failed for q={q}, m={m}"
    print("[PASS] Suite 2: Finite q-Chu-Vandermonde and specialization verified over Q (m = 0..7)")


# Minimal exact polynomial arithmetic over Q for cyclotomic verification
def poly_trim(p: list[Fraction]) -> list[Fraction]:
    while p and p[-1] == 0:
        p.pop()
    return p


def poly_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return poly_trim(res)


def poly_sub(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    return poly_add(a, [-c for c in b])


def poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    if not a or not b:
        return []
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            res[i + j] += ca * cb
    return poly_trim(res)


def poly_divmod(a: list[Fraction], b: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    a = list(a)
    poly_trim(a)
    b = list(b)
    poly_trim(b)
    assert b, "Division by zero polynomial"
    db = len(b) - 1
    lb = b[-1]
    q = [Fraction(0)] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b):
        coef = a[-1] / lb
        shift = len(a) - len(b)
        q[shift] = coef
        for i in range(len(b)):
            a[shift + i] -= coef * b[i]
        poly_trim(a)
    return poly_trim(q), a


def poly_egcd(a: list[Fraction], b: list[Fraction]):
    old_r, r = poly_trim(list(a)), poly_trim(list(b))
    old_s, s = [Fraction(1)], []
    old_t, t = [], [Fraction(1)]
    while r:
        q, rem = poly_divmod(old_r, r)
        old_r, r = r, rem
        old_s, s = s, poly_sub(old_s, poly_mul(q, s))
        old_t, t = t, poly_sub(old_t, poly_mul(q, t))
    if old_r:
        inv = Fraction(1) / old_r[-1]
        old_r = [c * inv for c in old_r]
        old_s = [c * inv for c in old_s]
        old_t = [c * inv for c in old_t]
    return old_r, old_s, old_t


def cyclotomic_poly(d: int, cache: dict[int, list[Fraction]]) -> list[Fraction]:
    if d in cache:
        return cache[d]
    # x^d - 1
    num = [Fraction(0)] * (d + 1)
    num[0] = Fraction(-1)
    num[d] = Fraction(1)
    for s in range(1, d):
        if d % s == 0:
            num, rem = poly_divmod(num, cyclotomic_poly(s, cache))
            assert not rem
    cache[d] = num
    return num


def mod_mul(a, b, mod):
    return poly_divmod(poly_mul(a, b), mod)[1]


def mod_inv(a, mod):
    g, s, _ = poly_egcd(a, mod)
    assert g == [Fraction(1)], "Element not invertible mod Phi_d"
    return poly_divmod(s, mod)[1]


def mod_zeta_pow(e: int, d: int, mod):
    e = e % d
    p = [Fraction(0)] * (e + 1)
    p[e] = Fraction(1)
    return poly_divmod(p, mod)[1]


def suite_3_exact_cyclotomic_residues() -> None:
    """Verify omega_1*omega_2 = 1, N_0(zeta) = omega_1*(-1)^m*zeta^(-m^2), and N_a = u_a*N_0 in Q[x]/(Phi_d)."""
    cache: dict[int, list[Fraction]] = {}
    one = [Fraction(1)]

    # Precompute u_a: u_0 = 1, u_{a+1} = 1 + ((a+1)/(2a+1)) * u_a
    u = [Fraction(1)]
    for a in range(5):
        u.append(Fraction(1) + Fraction(a + 1, 2 * a + 1) * u[-1])

    for d in range(3, 16, 2):
        m = (d - 1) // 2
        phi = cyclotomic_poly(d, cache)

        # Compute omega_1 = prod_{j=1..m} (1 - z^j) / prod_{r=1..m} (1 - z^(2r-1))
        num1 = one
        den1 = one
        for j in range(1, m + 1):
            num1 = mod_mul(num1, poly_sub(one, mod_zeta_pow(j, d, phi)), phi)
            den1 = mod_mul(den1, poly_sub(one, mod_zeta_pow(2 * j - 1, d, phi)), phi)
        w1 = mod_mul(num1, mod_inv(den1, phi), phi)

        # Compute omega_2 = prod_{r=m+2..d} (1 - z^(r-1)) / (1 - z^(2r-1))
        num2 = one
        den2 = one
        for r in range(m + 2, d + 1):
            num2 = mod_mul(num2, poly_sub(one, mod_zeta_pow(r - 1, d, phi)), phi)
            den2 = mod_mul(den2, poly_sub(one, mod_zeta_pow(2 * r - 1, d, phi)), phi)
        w2 = mod_mul(num2, mod_inv(den2, phi), phi)

        assert mod_mul(w1, w2, phi) == one, f"omega_1 * omega_2 != 1 for d={d}"

        # Exact expected N_0 = omega_1 * (-1)^m * zeta^(-m^2)
        sign = Fraction((-1) ** m)
        n0_expected = mod_mul(w1, [sign * c for c in mod_zeta_pow(-(m * m), d, phi)], phi)

        # Track exact Laurent evolution in Q[x]/(Phi_d) over 4 cycles
        # Start k=2: regular, s_2 = 1/(1 - z)
        is_pole = False
        val = mod_inv(poly_sub(one, mod_zeta_pow(1, d, phi)), phi)
        cycle = 0
        for k in range(2, 4 * d + 2):
            zm1 = mod_zeta_pow(k - 1, d, phi)
            a0 = poly_sub(one, zm1)
            b0 = poly_sub(one, mod_zeta_pow(2 * k - 1, d, phi))
            if not is_pole:
                rhs0 = poly_add(mod_mul(a0, val, phi), zm1)
                if not b0:
                    # Creation at k = cycle * d + m + 1
                    assert k == cycle * d + m + 1
                    n_expected = [u[cycle] * c for c in n0_expected]
                    assert rhs0 == n_expected, f"N_{cycle} mismatch at d={d}"
                    # r_{k+1} = rhs0 / (-(2k-1) * z^(-1))
                    b1 = [Fraction(-(2 * k - 1)) * c for c in mod_zeta_pow(-1, d, phi)]
                    val = mod_mul(rhs0, mod_inv(b1, phi), phi)
                    is_pole = True
                    cycle += 1
                else:
                    val = mod_mul(rhs0, mod_inv(b0, phi), phi)
            else:
                if not a0:
                    # Clearing at k = cycle * d + 1
                    assert k == cycle * d + 1
                    a1 = [Fraction(-(k - 1)) * c for c in mod_zeta_pow(-1, d, phi)]
                    rhs0 = poly_add(mod_mul(a1, val, phi), zm1)
                    val = mod_mul(rhs0, mod_inv(b0, phi), phi)
                    is_pole = False
                else:
                    val = mod_mul(val, mod_mul(a0, mod_inv(b0, phi), phi), phi)
        assert cycle == 4
    print("[PASS] Suite 3: Exact cyclotomic-ring identities (omega_1*omega_2 = 1, N_a = u_a*N_0) verified for odd d = 3..15")


def suite_4_pole_at_one_and_averages() -> None:
    """Verify rho_2 = 1, rho_{k+1} = ((k-1)*rho_k + 1)/(2k-1) equals the period average of c(k, n)."""
    series = compute_c_series(9, 20000)
    rho = Fraction(1)
    for k in range(2, 10):
        m_k = least_period_S(k)
        avg = Fraction(sum(series[k][:m_k]), m_k)
        assert avg == rho, f"Average mismatch at k={k}: {avg} != {rho}"
        rho = ((k - 1) * rho + 1) / (2 * k - 1)
    print("[PASS] Suite 4: Exact residue rho_k at x = 1 matches period average of c(k, n) for k = 2..9")


def suite_5_comparison_with_andrews_bound() -> None:
    """Verify P_min(G_k) | 2*N_k, equality iff k in {2, 3, 4, 6} (checked up to k = 500), and non-monotonicity."""
    eq_ks = []
    for k in range(2, 501):
        p_min = least_period_G(k)
        p_ab = andrews_bound_G(k)
        assert p_ab % p_min == 0, f"P_min does not divide 2*N_k at k={k}"
        if p_min == p_ab:
            eq_ks.append(k)
    assert eq_ks == [2, 3, 4, 6], f"Unexpected equality set: {eq_ks}"
    assert least_period_G(5) == 70 and andrews_bound_G(5) == 210
    assert least_period_G(9) == 12870 < 18018 == least_period_G(8)
    print("[PASS] Suite 5: P_min(G_k) | 2*N_k for k = 2..500; equality iff k in {2,3,4,6}; non-monotonicity P_min(G_9) < P_min(G_8)")


if __name__ == "__main__":
    suite_1_exact_least_period()
    suite_2_q_chu_vandermonde()
    suite_3_exact_cyclotomic_residues()
    suite_4_pole_at_one_and_averages()
    suite_5_comparison_with_andrews_bound()
    print("\nALL 5 VERIFICATION SUITES PASSED!")
