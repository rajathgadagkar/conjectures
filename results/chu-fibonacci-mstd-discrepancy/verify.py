#!/usr/bin/env python3
"""
Standalone zero-dependency verifier for the resolution of Questions 3.3 and 3.4
(asymptotic growth) of Hung Viet Chu, arXiv:2612.25432v1 [math.NT] (Dec 2026).

Checks:
  1. Lemma A: positive Fibonacci sum-summand multiplicity <= 3 (exhaustively up to f_30).
  2. Lemma B: symmetry-collision trade-off 6|B-B| + 7|U| + 6 <= 6*C(|A|+1, 2)
     on Chu's Example 2.1 and synthetic MSTD sets containing positive Fibonacci elements.
  3. Exact rational & high-precision separation of alpha_1 (root of alpha^2(13 - 7*alpha) = 3)
     and Chu's alpha_0 (root of alpha^2(2 - alpha) = 1/2), verifying 1 - alpha_1 > 1 - alpha_0.
  4. Hegarty's MSTD set H, base-29 tensor powers H^2 and H^2 + S_4 (exact sumset/diffset sizes),
     exact integer arithmetic for k = 18 (26^18 > 2 * 25^18), and the explicit linear lower
     and upper bound constants for M(r) = Theta(r).
"""

from collections import defaultdict
from decimal import Decimal, getcontext


def sumset(A):
    return {a + b for a in A for b in A}


def diffset(A):
    return {a - b for a in A for b in A}


def pfib_list(n):
    """First n positive Fibonacci numbers: f_1=1, f_2=2, f_3=3, f_4=5, ..."""
    res = [1, 2]
    while len(res) < n:
        res.append(res[-1] + res[-2])
    return res[:n]


def check_lemma_a():
    F = pfib_list(30)
    summands = defaultdict(set)
    for a in F:
        for b in F:
            summands[a + b].add(a)
    max_mult = max(len(v) for v in summands.values())
    assert max_mult == 3, f"Expected max summand multiplicity 3, got {max_mult}"
    triple_examples = sorted((s, sorted(v)) for s, v in summands.items() if len(v) == 3)
    assert triple_examples[:5] == [
        (4, [1, 2, 3]),
        (6, [1, 3, 5]),
        (10, [2, 5, 8]),
        (16, [3, 8, 13]),
        (26, [5, 13, 21]),
    ], f"Unexpected triple examples: {triple_examples[:5]}"
    print(f"[PASS] Lemma A: max positive Fibonacci sum-summand multiplicity over f_1..f_30 is {max_mult} (28 sums attain 3; first 5: {[s for s, _ in triple_examples[:5]]}).")


def check_lemma_b_on_set(B, W, label):
    B_set = set(B)
    W_set = set(W)
    assert B_set.isdisjoint(W_set), f"{label}: B and W must be disjoint"
    A = B_set | W_set
    S_A = sumset(A)
    D_A = diffset(A)
    assert len(S_A) > len(D_A), f"{label}: A is not MSTD (|A+A|={len(S_A)}, |A-A|={len(D_A)})"
    D_B = diffset(B_set)
    S_B = sumset(B_set)
    U = {w - b for w in W_set for b in B_set} - D_B
    U_sym = {d for d in U if -d in U}
    W_list = sorted(W_set)
    Q = [(W_list[i], W_list[j]) for i in range(len(W_list)) for j in range(i, len(W_list))
         if (W_list[i] + W_list[j]) in S_B]
    k = len(A)
    pairs_A = k * (k + 1) // 2
    assert len(U_sym) <= 6 * len(Q), f"{label}: |U_sym|={len(U_sym)} > 6|Q|={6*len(Q)}"
    assert len(S_A) + len(Q) <= pairs_A, f"{label}: |A+A|+|Q| > C(k+1,2)"
    assert len(D_B) + len(U) <= len(D_A), f"{label}: |B-B|+|U| > |A-A|"
    assert len(D_B) + 2 * len(U) <= len(D_A) + len(U_sym), f"{label}: |B-B|+2|U| > |A-A|+|U_sym|"
    lhs = 6 * len(D_B) + 7 * len(U) + 6
    rhs = 6 * pairs_A
    assert lhs <= rhs, f"{label}: 6|B-B|+7|U|+6={lhs} > 6*C(k+1,2)={rhs}"
    return len(S_A), len(D_A), len(D_B), len(U), len(U_sym), len(Q), lhs, rhs


def check_lemma_b():
    # Chu Example 2.1: A = {1, 3, 5, 8, 13, 4, 12, 15}
    B0 = [1, 3, 5, 8, 13]
    W0 = [4, 12, 15]
    stats = check_lemma_b_on_set(B0, W0, "Chu Example 2.1")
    assert stats == (26, 25, 17, 6, 4, 2, 150, 216), f"Unexpected stats for Example 2.1: {stats}"

    # Synthetic MSTD sets from shifted Hegarty H plus positive Fibonacci subsets
    H = [0, 2, 3, 4, 7, 11, 12, 14]
    F = set(pfib_list(25))
    checked = 1
    for shift in range(1, 20):
        A_cand = {x + shift for x in H}
        B_c = A_cand & F
        W_c = A_cand - F
        if B_c and W_c:
            check_lemma_b_on_set(B_c, W_c, f"H+{shift}")
            checked += 1
    # Also check H shifted negative + {1} (not MSTD for small H, so check H_2 shifted negative + {1,2})
    H2 = [x + 29 * y for x in H for y in H]
    T = max(H2) + 1
    W_neg = [x - T for x in H2]
    for m in (1, 2, 3):
        B_m = pfib_list(m)
        if len(sumset(set(W_neg) | set(B_m))) > len(diffset(set(W_neg) | set(B_m))):
            check_lemma_b_on_set(B_m, W_neg, f"H2_neg+F_{m}")
            checked += 1
    print(f"[PASS] Lemma B: 6|B-B| + 7|U| + 6 <= 6*C(|A|+1, 2) verified on Chu Example 2.1 (150 <= 216) and {checked} total MSTD instances.")


def solve_root(f, lo, hi, iters=120):
    for _ in range(iters):
        mid = (lo + hi) / 2
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def check_question_3_3_roots():
    # Exact integer polynomial separation (matches Lean root_separation_exact)
    assert 58 * 58 * (1300 - 7 * 58) == 3007416 > 3000000
    assert 59 * 59 * (200 - 59) == 490821 < 500000

    getcontext().prec = 50
    alpha0 = solve_root(lambda x: x * x * (Decimal(2) - x) - Decimal("0.5"), Decimal(0), Decimal(1))
    alpha1 = solve_root(lambda x: x * x * (Decimal(13) - Decimal(7) * x) - Decimal(3), Decimal(0), Decimal(1))
    beta0 = Decimal(1) - alpha0
    beta1 = Decimal(1) - alpha1
    gain = beta1 - beta0

    assert Decimal("0.596968283") < alpha0 < Decimal("0.596968284")
    assert Decimal("0.579074715") < alpha1 < Decimal("0.579074716")
    assert Decimal("0.403031716") < beta0 < Decimal("0.403031717")
    assert Decimal("0.420925284") < beta1 < Decimal("0.420925285")
    assert gain > Decimal("0.017893567")

    ratio0 = alpha0 / beta0
    ratio1 = alpha1 / beta1
    assert Decimal("1.48119430") < ratio0 < Decimal("1.48119431")
    assert Decimal("1.37571853") < ratio1 < Decimal("1.37571854")

    print(f"[PASS] Question 3.3 roots: alpha_1 = {alpha1:.10f} < 0.58 < 0.59 < {alpha0:.10f} = alpha_0;")
    print(f"       beta(F) >= 1 - alpha_1 = {beta1:.10f} > {beta0:.10f} = 1 - alpha_0 (gain +{gain:.10f});")
    print(f"       limsup M(r)/r <= alpha_1/(1 - alpha_1) = {ratio1:.10f} (improving {ratio0:.10f}).")


def check_question_3_4_construction():
    H = [0, 2, 3, 4, 7, 11, 12, 14]
    assert len(H) == 8 and len(sumset(H)) == 26 and len(diffset(H)) == 25

    # Direct verification of base-29 tensor H^2 and H^2 + M * S_4
    H2 = [x + 29 * y for x in H for y in H]
    assert len(set(H2)) == 64 == 8**2
    assert len(sumset(H2)) == 676 == 26**2
    assert len(diffset(H2)) == 625 == 25**2
    assert max(H2) == (29**2 - 1) // 2 == 420

    M2 = 29**2
    S4 = [3**i for i in range(4)]
    W = [x + M2 * y for x in H2 for y in S4]
    assert len(set(W)) == 4 * 64 == 256
    assert len(sumset(W)) == (4 * 5 // 2) * 26**2 == 6760
    assert len(diffset(W)) == (4**2 - 4 + 1) * 25**2 == 8125

    # Exact integer arithmetic for k = 18
    h0 = 8**18
    s0 = 26**18
    d0 = 25**18
    delta0 = s0 - 2 * d0
    assert h0 == 18014398509481984
    assert s0 == 29479510200013918864408576
    assert d0 == 14551915228366851806640625
    assert delta0 == 375679743280215251127326 > 0

    # Verify k = 17 is NOT enough (26^17 < 2 * 25^17), so k = 18 is minimal
    assert 26**17 < 2 * 25**17

    # Exact Lean margin certificate: (3362 + 164 * K) * h0^2 < K^2 * delta0 for K = 20 * 10^10
    K = 20 * 10**10
    lhs = (3362 + 164 * K) * h0 * h0
    rhs = K * K * delta0
    assert lhs < rhs, "Perturbation margin certificate failed"

    # Asymptotic linear lower-bound constant c_* = sqrt(1 + delta0/(2 h0^2)) - 1
    getcontext().prec = 50
    ratio = Decimal(delta0) / (Decimal(2) * Decimal(h0) * Decimal(h0))
    c_star = (Decimal(1) + ratio).sqrt() - Decimal(1)
    assert Decimal("2.894e-10") < c_star < Decimal("2.895e-10")

    # Verify |B - B| >= m^2 - 3m + 3 on positive Fibonacci sets and >= m^2 - 5m + 7 when 0 is included
    Fpos = pfib_list(15)
    for m in range(2, 16):
        assert len(diffset(Fpos[:m])) >= m * m - 3 * m + 3
    F0 = [0] + Fpos
    for m in range(2, 16):
        assert len(diffset(F0[:m])) >= m * m - 5 * m + 7

    print(f"[PASS] Question 3.4 construction: |H|=8, |H+H|=26, |H-H|=25; H^2+S_4 verified (256, 6760, 8125);")
    print(f"       k=18 minimal (26^18 - 2*25^18 = {delta0} > 0), Lean margin verified, c_* ~ {c_star:.6e}.")


if __name__ == "__main__":
    check_lemma_a()
    check_lemma_b()
    check_question_3_3_roots()
    check_question_3_4_construction()
    print("ALL CHECKS PASSED.")
