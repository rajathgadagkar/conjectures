#!/usr/bin/env python3
"""
Standalone zero-dependency verifier for:
  Calkin-Wilf Open Problem CW2 (Maximal Growth of l-ary Partition Functions)
  & Coons's Limit-Inferior Monotonicity Question (arXiv:2611.08109v1, Nov 2026)

Author: Rajath Gadagkar <rajathgadagkar@gmail.com>

Verifies:
  1. Exact recurrence b_{k,l}(n) matches brute-force partition enumeration on small inputs.
  2. Exact block-constancy of b_{l^2-2, l}(l*q + r) for 0 <= r <= l - 2 and exact 4x4 matrix law.
  3. Exact finite-interval maximum: max_{0 <= n < l^{m+1}} b_{l^2-2, l}(n) == A_l(m)
     attained at n_m = l * q_m for all tested bases l in {2,3,4,5,6} and intervals m.
  4. Rational exponential sublinearity bound:
       (l + 1)^m * A_l(m) <= 2 * (l^2 + l - 1)^m,  with l^2 + l - 1 < l*(l + 1),
     and exact characteristic root rho_l = ((l - 1) + sqrt(l^2 + 2l - 3)) / 2 < l.
  5. Linear growth threshold at k = l^2 - 1: b_{l^2-1, l}(n) == floor(n / l) + 1.
  6. Refutation of strict liminf monotonicity: b_{k, l}(l^m - 1) == 1 for all l - 1 <= k <= 2l - 2.
"""

from __future__ import annotations

import math


def b_table(k: int, l: int, n_max: int) -> list[int]:
    """Compute b_{k,l}(0..n_max) via the exact Mahler functional equation recurrence."""
    b = [0] * (n_max + 1)
    b[0] = 1
    for n in range(1, n_max + 1):
        lo = 0 if n <= k else (n - k + l - 1) // l
        hi = n // l
        b[n] = sum(b[lo : hi + 1])
    return b


def b_bruteforce(k: int, l: int, n_max: int) -> list[int]:
    """Compute b_{k,l}(0..n_max) directly by multiplying generating function factors."""
    coeffs = [0] * (n_max + 1)
    coeffs[0] = 1
    power = 1
    while power <= n_max:
        new_coeffs = [0] * (n_max + 1)
        for idx, val in enumerate(coeffs):
            if val == 0:
                continue
            for digit in range(k + 1):
                nxt = idx + digit * power
                if nxt > n_max:
                    break
                new_coeffs[nxt] += val
        coeffs = new_coeffs
        power *= l
    return coeffs


def A_sequence(l: int, m_max: int) -> list[int]:
    """A_l(0) = 1, A_l(1) = l, A_l(m+2) = (l - 1) * (A_l(m+1) + A_l(m))."""
    seq = [1]
    if m_max >= 1:
        seq.append(l)
    for _ in range(m_max - 1):
        seq.append((l - 1) * (seq[-1] + seq[-2]))
    return seq


def q_maximizers(l: int, m_max: int) -> list[int]:
    """Alternating-digit maximizer indices q_m in [0, l^m)."""
    qs = [0]
    if m_max >= 1:
        qs.append(l - 1)
    for m in range(1, m_max):
        digit = (l - 2) if (m % 2 == 1) else (l - 1)
        qs.append(l * qs[-1] + digit)
    return qs


def check_recurrence_vs_bruteforce() -> None:
    print("[1/6] Checking recurrence against direct generating-function expansion...")
    for l in (2, 3, 4):
        for k in (l - 1, l, 2 * l - 2, l * l - 2, l * l - 1):
            n_max = 80
            rec = b_table(k, l, n_max)
            bf = b_bruteforce(k, l, n_max)
            assert rec == bf, f"Mismatch for l={l}, k={k}"
    print("      PASSED (all tested pairs (k, l) match generating function expansion).")


def check_block_constancy_and_transitions() -> None:
    print("[2/6] Checking block-constancy and exact x(q), y(q) transition identities...")
    for l in range(2, 8):
        k = l * l - 2
        q_max = l * l + 2 * l
        b = b_table(k, l, l * (q_max + 2))
        x = lambda q: b[l * q]
        y = lambda q: b[l * q + (l - 1)]

        # Block constancy on {l*q, ..., l*q + l - 2}
        for q in range(q_max + 1):
            for r in range(l - 1):
                assert b[l * q + r] == x(q), f"Block constancy failed at l={l}, q={q}, r={r}"

        # Transition identities for q >= 1
        for q in range(1, l + 2):
            for r in range(l - 1):
                expected_x = (r + 1) * x(q) + (l - 2 - r) * x(q - 1) + y(q - 1)
                assert x(l * q + r) == expected_x
            assert x(l * q + (l - 1)) == (l - 1) * x(q) + y(q)

            for r in range(l - 2):
                expected_y = (r + 1) * x(q) + (l - 3 - r) * x(q - 1) + y(q - 1)
                assert y(l * q + r) == expected_y
            assert y(l * q + (l - 2)) == (l - 1) * x(q)
            assert y(l * q + (l - 1)) == (l - 2) * x(q) + y(q)
    print("      PASSED (l = 2..7 exact block-constancy & transition laws verified).")


def check_exact_finite_interval_maxima() -> None:
    print("[3/6] Checking exact finite-interval maxima max_{n < l^{m+1}} b_{l^2-2,l}(n) = A_l(m)...")
    test_cases = [(2, 11), (3, 7), (4, 5), (5, 4), (6, 3)]
    for l, m_max in test_cases:
        k = l * l - 2
        b = b_table(k, l, l ** (m_max + 1))
        A = A_sequence(l, m_max)
        qs = q_maximizers(l, m_max)
        for m in range(m_max + 1):
            interval_max = max(b[: l ** (m + 1)])
            n_m = l * qs[m]
            assert n_m < l ** (m + 1)
            assert interval_max == A[m], f"Max mismatch at l={l}, m={m}: {interval_max} != {A[m]}"
            assert b[n_m] == A[m], f"Attainment mismatch at l={l}, m={m}: {b[n_m]} != {A[m]}"
        rho = ((l - 1) + math.sqrt(l * l + 2 * l - 3)) / 2.0
        alpha = math.log(rho, l)
        print(
            f"      l={l}, k={k:2d}, m=0..{m_max:2d}: A_l={A[:6]}, "
            f"rho_l={rho:.6f} < {l}, log_l(rho_l)={alpha:.6f} < 1"
        )
    print("      PASSED (exact maxima and alternating-digit maximizers verified).")


def check_algebraic_sublinearity_bound() -> None:
    print("[4/6] Checking algebraic identity & rational exponential sublinearity bound...")
    for l in range(2, 51):
        # Exact identity: (l^2 + l - 1)^2 - (l - 1)*(l + 1)*(l^2 + 2l) == 1
        P = l * l + l - 1
        Q = l + 1
        assert P * P - (l - 1) * Q * (P + Q) == 1
        assert P < l * Q
        A = A_sequence(l, 25)
        for m, val in enumerate(A):
            assert (Q**m) * val <= 2 * (P**m)
    print("      PASSED (exact identity and rational bound verified for l = 2..50, m = 0..25).")


def check_linear_threshold() -> None:
    print("[5/6] Checking linear threshold b_{l^2-1, l}(n) = floor(n / l) + 1...")
    for l in range(2, 8):
        n_max = l**4 if l <= 4 else l**3
        b = b_table(l * l - 1, l, n_max)
        for n in range(n_max + 1):
            assert b[n] == n // l + 1
    print("      PASSED (exact linear formula verified for l = 2..7).")


def check_liminf_refutation() -> None:
    print("[6/6] Checking liminf=0 plateau b_{k, l}(l^m - 1) = 1 for l - 1 <= k <= 2l - 2...")
    for l in range(2, 8):
        m_max = 6 if l <= 3 else 4
        n_max = l**m_max
        for k in range(l - 1, 2 * l - 1):
            b = b_table(k, l, n_max)
            for m in range(m_max + 1):
                assert b[l**m - 1] == 1, f"Failed at l={l}, k={k}, m={m}"
        # Verify sharp transition at k = 2l - 1: b_{2l-1, l}(l^{m+1} - 1) = 2^m
        b_next = b_table(2 * l - 1, l, l**m_max)
        for m in range(m_max):
            assert b_next[l ** (m + 1) - 1] == 2**m
    print("      PASSED (liminf plateau [l-1, 2l-2] and sharp jump to log_l(2) at 2l-1 verified).")


def main() -> None:
    check_recurrence_vs_bruteforce()
    check_block_constancy_and_transitions()
    check_exact_finite_interval_maxima()
    check_algebraic_sublinearity_bound()
    check_linear_threshold()
    check_liminf_refutation()
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
