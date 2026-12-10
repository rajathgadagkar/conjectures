#!/usr/bin/env python3
"""
Independent zero-dependency verifier for the proof of Conjecture 10.3 (first part)
of Alanazi, Kalita, Mahanta, and Saikia (arXiv:2611.38934v1, Nov 2026):

    In Convention (A), q_{eu}^{od}(n) > 5 * q_{od}^{eu}(n) for all even n >= 2.

Author: Rajath Gadagkar

Verifies:
  1. Exact enumeration & DP cross-check of q_{eu}^{od,(A)}(n) and q_{od}^{eu,(A)}(n)
     against Table 1 of arXiv:2611.38934v1 (n = 1..8) and Remark 10.4
     (q_{eu}^{od,(A)}(2m) >= q_{od}^{eu,(A)}(2m) + p(m)) for 1 <= m <= 65.
  2. Exact bijection Q_{od}^{eu,(A)}(2m) <-> {(b, a)} for 1 <= m <= 16.
  3. Exhaustive check of injection Psi_1 : Q_{od}^{eu,(A)}(2m) -> P_2(m) and its
     explicit left-inverse Psi_1^{-1} for all 1 <= m <= 24 (0 collisions).
  4. Exhaustive check of the 3-copy injection
     Gamma : {0, 1, 2} x P_2(m) -> P(m - 1) (Copies 0, 1, and Copy 2 via Psi_2),
     its explicit left-inverse Gamma^{-1}, and the strictness witness
     (12, (m - 17, 2, 2)) not in im(Gamma) at m = 66 (all 259,368 partitions in P_2(66)).
  5. Exact DP verification of 4 * q_{od}^{eu,(A)}(2m) < p(m) and
     q_{eu}^{od,(A)}(2m) > 5 * q_{od}^{eu,(A)}(2m) for all 1 <= m <= 200.
"""

from __future__ import annotations


# ============================================================================
# 1. Exact DP and brute-force enumeration of parity-separated partitions
# ============================================================================

def compute_p(max_m: int) -> list[int]:
    """Unrestricted partition numbers p(0..max_m)."""
    p = [0] * (max_m + 1)
    p[0] = 1
    for part in range(1, max_m + 1):
        for s in range(part, max_m + 1):
            p[s] += p[s - part]
    return p


def compute_p2(max_m: int) -> list[int]:
    """Partitions into parts >= 2, p_2(0..max_m) = p(m) - p(m-1) for m >= 1."""
    p2 = [0] * (max_m + 1)
    p2[0] = 1
    for part in range(2, max_m + 1):
        for s in range(part, max_m + 1):
            p2[s] += p2[s - part]
    return p2


def compute_q_od_eu_A(max_n: int) -> list[int]:
    """
    q_{od}^{eu,(A)}(n): partitions of n into parts >= 2 where odd parts are
    distinct (>= 3), even parts are unrestricted and strictly larger than all
    odd parts, and there is at least one odd part (Convention (A)).
    """
    # dp_odd[max_odd][s] = number of partitions of s into distinct odd parts >= 3
    # with largest part == max_odd.
    dp_odd: dict[int, list[int]] = {}
    for odd in range(3, max_n + 1, 2):
        # Start a new partition with just (odd,)
        cur = [0] * (max_n + 1)
        cur[odd] = 1
        # Or add `odd` on top of any partition whose max odd < odd
        for prev_max, prev_arr in dp_odd.items():
            for s in range(prev_max, max_n - odd + 1):
                v = prev_arr[s]
                if v:
                    cur[s + odd] += v
        dp_odd[odd] = cur

    q = [0] * (max_n + 1)
    for max_odd, odd_arr in dp_odd.items():
        # Add unrestricted even parts > max_odd (i.e. >= max_odd + 1)
        arr = odd_arr[:]
        for even in range(max_odd + 1, max_n + 1, 2):
            for s in range(even, max_n + 1):
                arr[s] += arr[s - even]
        for s in range(max_n + 1):
            q[s] += arr[s]
    return q


def compute_q_eu_od_A(max_n: int) -> list[int]:
    """
    q_{eu}^{od,(A)}(n): partitions of n into parts >= 2 where even parts are
    unrestricted (>= 2), odd parts are distinct and strictly larger than all
    even parts, and pure-even partitions are included (Convention (A)).
    """
    # Pure-even partitions of n: p(n/2) for even n >= 2
    p = compute_p(max_n // 2)
    q = [0] * (max_n + 1)
    for m in range(1, max_n // 2 + 1):
        q[2 * m] += p[m]

    # Partitions with at least one odd part:
    # dp_odd_min[min_odd][s] = partitions of s into distinct odd parts >= 3
    # with smallest part == min_odd.
    dp_odd_min: dict[int, list[int]] = {}
    for odd in range(max_n if max_n % 2 == 1 else max_n - 1, 2, -2):
        cur = [0] * (max_n + 1)
        cur[odd] = 1
        for prev_min, prev_arr in dp_odd_min.items():
            for s in range(prev_min, max_n - odd + 1):
                v = prev_arr[s]
                if v:
                    cur[s + odd] += v
        dp_odd_min[odd] = cur

    for min_odd, odd_arr in dp_odd_min.items():
        # Add unrestricted even parts in {2, 4, ..., min_odd - 1}
        arr = odd_arr[:]
        for even in range(2, min_odd, 2):
            for s in range(even, max_n + 1):
                arr[s] += arr[s - even]
        for s in range(max_n + 1):
            q[s] += arr[s]
    return q


def gen_partitions(n: int, min_part: int = 1, max_part: int | None = None):
    """Yield partitions of n in non-increasing order."""
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    hi = min(n, max_part)
    for first in range(hi, min_part - 1, -1):
        for rest in gen_partitions(n - first, min_part, first):
            yield (first,) + rest


def gen_distinct_pos(n: int, max_part: int | None = None):
    """Yield strictly decreasing positive integer tuples summing to n."""
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    hi = min(n, max_part)
    for first in range(hi, 0, -1):
        for rest in gen_distinct_pos(n - first, first - 1):
            yield (first,) + rest


def gen_ba_pairs(m: int):
    """
    Yield all pairs (b, a) in bijection with Q_{od}^{eu,(A)}(2m):
      a = (a_1 > ... > a_{2r} >= 1), r >= 1
      b = (b_1 >= ... >= b_l > a_1), l >= 0
      sum(b) + sum(a) + r = m.
    """
    for r in range(1, m + 1):
        min_sum_a = r * (2 * r + 1)
        if min_sum_a + r > m:
            break
        for sum_a in range(min_sum_a, m - r + 1):
            sum_b = m - r - sum_a
            for a in gen_distinct_pos(sum_a):
                if len(a) != 2 * r:
                    continue
                if sum_b == 0:
                    yield ((), a)
                else:
                    for b in gen_partitions(sum_b, min_part=a[0] + 1):
                        yield (b, a)


# ============================================================================
# 2. Injection Psi_1 : Q_{od}^{eu,(A)}(2m) -> P_2(m) and left-inverse Psi_1^{-1}
# ============================================================================

def psi1(b: tuple[int, ...], a: tuple[int, ...]) -> tuple[int, ...]:
    """Injective map Psi_1 from (b, a) to P_2(m)."""
    two_r = len(a)
    assert two_r >= 2 and two_r % 2 == 0
    r = two_r // 2
    if r == 1:
        a1, a2 = a
        return b + (a1, a2 + 1)

    # r >= 2: d_i = a_i - (2r - i) >= 1, non-increasing
    d = [a[i] - (2 * r - 1 - i) for i in range(two_r)]
    s = sum(1 for x in d if x >= 2)

    if s == 0:
        return b + (2 * r,) * (r + 1)

    if r == 2 and s == 4:
        d1, d2, d3, d4 = d
        if d4 >= 3:
            return b + (d1, d2, d3, d4, 3, 3, 2)
        if d3 >= 3:
            return b + (d1 + 1, d2, d3, 3, 3, 3)
        if d2 >= 3:
            return b + (d1 + 1, d2 + 1, 4, 4, 2)
        if d1 >= 3:
            return b + (d1 + 2, 5, 5, 2)
        return b + (4, 4, 4, 4)

    # All other r >= 2, s >= 1:
    # (r = 2, s in {1,2,3}) or (r >= 3, 1 <= s <= 2r)
    m2 = r * r + r - s
    return b + tuple(d[i] + 1 for i in range(s)) + (2,) * m2


def psi1_inv(lam: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Explicit left-inverse Psi_1^{-1} on im(Psi_1) subset P_2(m)."""
    m2 = lam.count(2)
    if m2 >= 3:
        # Unique r >= 2 with m2 in [r^2 - r, r^2 + r - 1] (or [3, 5] for r = 2)
        r = 2
        while not (r * r - r <= m2 <= r * r + r - 1):
            r += 1
        s = r * r + r - m2
        body = lam[:-m2]
        b = body[:-s]
        d_top = [x - 1 for x in body[-s:]]
        d = d_top + [1] * (2 * r - s)
        a = tuple(d[i] + (2 * r - 1 - i) for i in range(2 * r))
        return (b, a)

    if m2 == 2:
        # Only r = 1 with (a1, a2) = (2, 1)
        return (lam[:-2], (2, 1))

    if m2 == 1:
        # Check r = 2, s = 4 subcases ending in (3,3,2), (4,4,2), (5,5,2)
        # Note: for r = 1 with m2 = 1 (i.e. a2 = 1, a1 >= 3), the last three parts
        # satisfy lam[-3] > lam[-2] (since min(b) >= a1 + 1 > a1), whereas all
        # three r=2, s=4 subcases have lam[-3] == lam[-2].
        if len(lam) >= 3 and lam[-3] == lam[-2]:
            tail_val = lam[-2]
            if tail_val == 3:
                d = lam[-7:-3]
                b = lam[:-7]
            elif tail_val == 4:
                d = (lam[-5] - 1, lam[-4] - 1, 2, 2)
                b = lam[:-5]
            elif tail_val == 5:
                d = (lam[-4] - 2, 2, 2, 2)
                b = lam[:-4]
            else:
                raise ValueError(f"Unexpected tail_val={tail_val} in {lam}")
            a = tuple(d[i] + (3 - i) for i in range(4))
            return (b, a)
        else:
            # r = 1, a2 = 1, a1 >= 3
            return (lam[:-2], (lam[-2], 1))

    # m2 == 0:
    # Distinguish r = 1 (a2 >= 2: last two parts have lam[-2] >= lam[-1] and if
    # len >= 3 then lam[-3] > lam[-2], so multiplicity of last part is at most 2)
    # from r >= 2, s = 0 (multiplicity of last part is r + 1 >= 3) and
    # r = 2, s = 4 with d = (d1,d2,d3,2) (ends in 3,3,3) or d = (2,2,2,2) (ends in 4,4,4,4).
    last = lam[-1]
    cnt_last = 0
    for x in reversed(lam):
        if x == last:
            cnt_last += 1
        else:
            break

    if cnt_last <= 2:
        # r = 1, a2 >= 2
        return (lam[:-2], (lam[-2], lam[-1] - 1))

    if last == 3:
        # r = 2, s = 4, d4 = 2, d3 >= 3: b || (d1+1, d2, d3, 3, 3, 3)
        d = (lam[-6] - 1, lam[-5], lam[-4], 2)
        b = lam[:-6]
        a = tuple(d[i] + (3 - i) for i in range(4))
        return (b, a)

    if last == 4 and cnt_last == 4:
        # r = 2, s = 4, d = (2, 2, 2, 2): b || (4, 4, 4, 4)
        b = lam[:-4]
        a = (5, 4, 3, 2)
        return (b, a)

    # Otherwise r >= 2, s = 0: b || ((2r)^{r+1})
    assert last % 2 == 0
    r = last // 2
    assert cnt_last == r + 1
    b = lam[:-(r + 1)]
    a = tuple(2 * r - i for i in range(2 * r))
    return (b, a)


# ============================================================================
# 3. 3-Copy Injection Gamma : {0, 1, 2} x P_2(m) -> P(m - 1) for m >= 66
# ============================================================================

def encode_single(m: int, k: int, u: int) -> tuple[int, tuple[int, ...]]:
    p1 = m - 1 - k - (u + 3) - 8
    assert p1 >= u + 3 and p1 >= k + 2, f"encode_single failed: m={m}, k={k}, u={u}, p1={p1}"
    return (k, (p1, u + 3, 2, 2, 2, 2))


def encode_pair(m: int, k: int, u: int, v: int) -> tuple[int, tuple[int, ...]]:
    if u >= v:
        p1 = m - 1 - k - (u + 3) - (v + 3) - 4
        assert p1 >= u + 3 and p1 >= k + 2, f"encode_pair(>=) failed: m={m}, k={k}, u={u}, v={v}, p1={p1}"
        return (k, (p1, u + 3, v + 3, 2, 2))
    else:
        p1 = m - 1 - k - (u + 3) - (v + 3) - 6
        assert p1 >= v + 3 and p1 >= k + 2, f"encode_pair(<) failed: m={m}, k={k}, u={u}, v={v}, p1={p1}"
        return (k, (p1, v + 3, u + 3, 2, 2, 2))


def psi2(m: int, lam: tuple[int, ...]) -> tuple[int, tuple[int, ...]]:
    """
    Injective map Psi_2 : P_2(m) -> S(m) for all m >= 66,
    where S(m) = {(k, nu) : k >= 2, nu in P_2(m - 1 - k), nu[0] >= k + 2}.
    """
    t = lam.count(2)
    lp = lam[:-t] if t > 0 else lam  # parts >= 3
    L = len(lp)

    # Branch B1: t = 0, lam_1 > lam_l
    if t == 0:
        if lp[0] > lp[-1]:
            return (lp[-1] - 1, lp[:-1])
        # Family F1: uniform (a^c), a >= 3, c = L >= 1
        return encode_single(m, 7, L)

    # Branch B2: t = 2, lam_1 >= 4
    if t == 2:
        if L >= 1 and lp[0] >= 4:
            nu = tuple(sorted(lp[:-1] + (lp[-1] - 1, 2), reverse=True))
            return (2, nu)
        # Family F2: (3^a, 2^2), encoded at k = 7, u = 0
        return encode_single(m, 7, 0)

    # Branch B3: t >= 3, lam_1 >= 5
    if t >= 3:
        if L >= 1 and lp[0] >= 5:
            return (3, lam[:-2])
        # Family F3: (4^a, 3^b, 2^t), t >= 3
        a = lp.count(4)
        b = lp.count(3)
        return encode_pair(m, 7, a, b)

    # Now t == 1 (and L >= 1 since m >= 66)
    assert t == 1 and L >= 1
    last = lp[-1]

    # Branch B4: last >= 5, lam_1 > last
    if last >= 5:
        if lp[0] > last:
            return (last - 1, lp[:-1] + (2,))
        # Family F4: (a^c, 2), a >= 5, c = L >= 1
        return encode_single(m, 8, L)

    if last == 3:
        assert L >= 2
        prev = lp[-2]
        # Branch B5: prev in {3, 4}, lam_1 >= 6
        if prev in (3, 4) and lp[0] >= 6:
            return (4, lp[:-1])
        # Branch B6: prev >= 7
        if prev >= 7:
            nu = tuple(sorted(lp[:-2] + (prev - 4, 3), reverse=True))
            return (5, nu)
        # Branch B7: prev == 5, lam_1 >= 7
        if prev == 5 and lp[0] >= 7:
            return (5, lp[:-2] + (2, 2))
        # Branch B8: prev == 6, lam_1 >= 7
        if prev == 6 and lp[0] >= 7:
            return (5, lp[:-2] + (3, 2))
        # Remaining for last == 3:
        if prev in (3, 4):
            # Family F5: (5^a, 4^b, 3^c, 2), c >= 1
            a = lp.count(5)
            b = lp.count(4)
            return encode_pair(m, 8, a, b)
        # Family F7: (6^a, 5^b, 3, 2) with b >= 1, or (6^a, 3, 2) with b = 0, a >= 1
        a = lp.count(6)
        return encode_single(m, 9, a)

    # last == 4
    assert last == 4 and L >= 2
    prev = lp[-2]
    # Branch B9: prev in {4, 5}, lam_1 >= 7
    if prev in (4, 5) and lp[0] >= 7:
        return (5, lp[:-1])
    # Branch B10: prev >= 7, (lam_1 >= 8 or L == 2)
    if prev >= 7 and (lp[0] >= 8 or L == 2):
        nu = tuple(sorted(lp[:-2] + (prev - 4, 3), reverse=True))
        return (6, nu)
    # Branch B11: prev == 6, lam_1 >= 8
    if prev == 6 and lp[0] >= 8:
        return (6, lp[:-2] + (3, 2))
    # Remaining for last == 4:
    if prev in (4, 5):
        # Family F6: (6^a, 5^b, 4^c, 2), c >= 1
        a = lp.count(6)
        b = lp.count(5)
        return encode_pair(m, 9, a, b)
    # Family F8: (7^a, 6^b, 4, 2) with b >= 1, or (7^a, 4, 2) with b = 0, a >= 2
    a = lp.count(7)
    return encode_single(m, 10, a)


def psi2_inv(m: int, k: int, nu: tuple[int, ...]) -> tuple[int, ...]:
    """Explicit left-inverse Psi_2^{-1} on im(Psi_2) subset S(m)."""
    m2 = nu.count(2)
    nu_gt2 = nu[:-m2] if m2 > 0 else nu

    # Branch B2: k == 2, m2 in {1, 2}
    if k == 2 and m2 >= 1:
        if m2 == 2:
            return nu_gt2 + (3, 2, 2)
        # m2 == 1
        return nu_gt2[:-1] + (nu_gt2[-1] + 1, 2, 2)

    # Branch B3: k == 3, m2 >= 1
    if k == 3 and m2 >= 1:
        return nu + (2, 2)

    # Branch B1: m2 == 0 and min(nu) >= k + 1
    if m2 == 0 and nu[-1] >= k + 1:
        return nu + (k + 1,)

    # Branch B4: k >= 4, m2 == 1, min(nu_{>2}) >= k + 1
    if k >= 4 and m2 == 1 and nu_gt2[-1] >= k + 1:
        return nu_gt2 + (k + 1, 2)

    # Branch B5: k == 4, m2 == 0, min(nu) in {3, 4}
    if k == 4 and m2 == 0 and nu[-1] in (3, 4):
        return nu + (3, 2)

    # Branch B6: k == 5, m2 == 0, min(nu) == 3
    if k == 5 and m2 == 0 and nu[-1] == 3:
        rem = nu[:-1]  # drop one 3
        return rem[:-1] + (rem[-1] + 4, 3, 2)

    # Branch B7: k == 5, m2 == 2
    if k == 5 and m2 == 2:
        return nu_gt2 + (5, 3, 2)

    # Branch B8: k == 5, m2 == 1, min(nu_{>2}) == 3
    if k == 5 and m2 == 1 and nu_gt2[-1] == 3:
        return nu_gt2[:-1] + (6, 3, 2)

    # Branch B9: k == 5, m2 == 0, min(nu) in {4, 5}
    if k == 5 and m2 == 0 and nu[-1] in (4, 5):
        return nu + (4, 2)

    # Branch B10: k == 6, m2 == 0, min(nu) == 3
    if k == 6 and m2 == 0 and nu[-1] == 3:
        rem = nu[:-1]
        return rem[:-1] + (rem[-1] + 4, 4, 2)

    # Branch B11: k == 6, m2 == 1, min(nu_{>2}) == 3
    if k == 6 and m2 == 1 and nu_gt2[-1] == 3:
        return nu_gt2[:-1] + (6, 4, 2)

    # Small families in k in {7, 8, 9, 10}, m2 in {2, 3, 4}
    if k == 7 and m2 == 4:
        u = nu[1] - 3
        if u == 0:
            a = (m - 4) // 3
            return (3,) * a + (2, 2)
        return (m // u,) * u

    if k == 8 and m2 == 4:
        c = nu[1] - 3
        return ((m - 2) // c,) * c + (2,)

    if k == 9 and m2 == 4:
        a = nu[1] - 3
        b = (m - 5 - 6 * a) // 5
        return (6,) * a + (5,) * b + (3, 2)

    if k == 10 and m2 == 4:
        a = nu[1] - 3
        b = (m - 6 - 7 * a) // 6
        return (7,) * a + (6,) * b + (4, 2)

    if k in (7, 8, 9) and m2 in (2, 3):
        if m2 == 2:
            u, v = nu[1] - 3, nu[2] - 3
        else:
            v, u = nu[1] - 3, nu[2] - 3
        if k == 7:
            t = (m - 4 * u - 3 * v) // 2
            return (4,) * u + (3,) * v + (2,) * t
        if k == 8:
            c = (m - 2 - 5 * u - 4 * v) // 3
            return (5,) * u + (4,) * v + (3,) * c + (2,)
        if k == 9:
            c = (m - 2 - 6 * u - 5 * v) // 4
            return (6,) * u + (5,) * v + (4,) * c + (2,)

    raise ValueError(f"Unrecognized (k, nu) = ({k}, {nu})")


def gamma(m: int, copy: int, lam: tuple[int, ...]) -> tuple[int, ...]:
    """3-copy injection Gamma : {0, 1, 2} x P_2(m) -> P(m - 1) for m >= 66."""
    if copy == 0:
        return lam[:-1] + (lam[-1] - 1,)
    if copy == 1:
        if lam[0] == 2:
            # Special case (2^{m/2}) -> (m - 16, 2, 2, 1^11)
            return (m - 16, 2, 2) + (1,) * 11
        return lam[1:] + (1,) * (lam[0] - 1)
    if copy == 2:
        k, nu = psi2(m, lam)
        return nu + (1,) * k
    raise ValueError(copy)


def gamma_inv(m: int, mu: tuple[int, ...]) -> tuple[int, tuple[int, ...]]:
    """Explicit left-inverse Gamma^{-1} on im(Gamma) subset P(m - 1)."""
    k = mu.count(1)
    if k <= 1:
        return (0, mu[:-1] + (mu[-1] + 1,))
    nu = mu[:-k]
    if len(nu) == 0 or nu[0] <= k + 1:
        return (1, (k + 1,) + nu)
    # Now (k, nu) in S(m)
    if k == 11 and nu == (m - 16, 2, 2):
        return (1, (2,) * (m // 2))
    return (2, psi2_inv(m, k, nu))


# ============================================================================
# 4. Main verification suite
# ============================================================================

def main() -> None:
    # Check 1: Table 1 of arXiv:2611.38934v1 (n = 1..8)
    q_od = compute_q_od_eu_A(400)
    q_eu = compute_q_eu_od_A(400)
    p = compute_p(200)
    p2 = compute_p2(200)

    expected_q_eu = [0, 0, 1, 1, 2, 2, 3, 3, 6]
    expected_q_od = [0, 0, 0, 1, 0, 1, 0, 2, 1]
    assert q_eu[:9] == expected_q_eu, f"q_eu mismatch: {q_eu[:9]}"
    assert q_od[:9] == expected_q_od, f"q_od mismatch: {q_od[:9]}"
    print("[1/5] Table 1 of arXiv:2611.38934v1 (n = 1..8) matched verbatim.")

    # Check Remark 10.4: q_{eu}^{od,(A)}(2m) >= q_{od}^{eu,(A)}(2m) + p(m)
    for m in range(1, 201):
        assert q_eu[2 * m] >= q_od[2 * m] + p[m], f"Remark 10.4 failed at m={m}"
    print("[2/5] Remark 10.4 (q_{eu}^{od,(A)}(2m) >= q_{od}^{eu,(A)}(2m) + p(m)) verified for 1 <= m <= 200.")

    # Check 2 & 3: Bijection (b, a) <-> Q_{od}^{eu,(A)}(2m) and Psi_1 for m = 1..24
    total_psi1 = 0
    for m in range(1, 25):
        seen_img = set()
        cnt = 0
        for b, a in gen_ba_pairs(m):
            cnt += 1
            img = psi1(b, a)
            assert sum(img) == m, f"Psi_1 sum mismatch at m={m}: {(b, a)} -> {img}"
            assert all(x >= 2 for x in img), f"Psi_1 part < 2 at m={m}: {img}"
            assert list(img) == sorted(img, reverse=True), f"Psi_1 unsorted at m={m}: {img}"
            assert img not in seen_img, f"Psi_1 collision at m={m}: {img}"
            seen_img.add(img)
            rec = psi1_inv(img)
            assert rec == (b, a), f"Psi_1 inverse mismatch at m={m}: {(b, a)} -> {img} -> {rec}"
        assert cnt == q_od[2 * m], f"Bijection count mismatch at m={m}: {cnt} vs {q_od[2*m]}"
        total_psi1 += cnt
    print(f"[3/5] Bijection + Psi_1 & Psi_1^{{-1}} exhaustively verified for 1 <= m <= 24 ({total_psi1:,} partitions, 0 collisions).")

    # Check 4: Exhaustive verification of Gamma and Gamma^{-1} at m = 66
    m = 66
    count_p2 = 0
    for lam in gen_partitions(m, min_part=2):
        count_p2 += 1
        for copy in (0, 1, 2):
            mu = gamma(m, copy, lam)
            assert sum(mu) == m - 1, f"Gamma sum mismatch: ({copy}, {lam}) -> {mu}"
            assert all(x >= 1 for x in mu), f"Gamma part < 1: {mu}"
            assert list(mu) == sorted(mu, reverse=True), f"Gamma unsorted: {mu}"
            rec_copy, rec_lam = gamma_inv(m, mu)
            assert (rec_copy, rec_lam) == (copy, lam), (
                f"Gamma inverse mismatch: ({copy}, {lam}) -> {mu} -> ({rec_copy}, {rec_lam})"
            )
    assert count_p2 == p2[m], f"p_2(66) mismatch: {count_p2} vs {p2[m]}"
    # Verify strictness witness (k=12, nu=(m-17, 2, 2)) is in S(m) and outside im(Gamma)
    witness = (m - 17, 2, 2) + (1,) * 12
    assert sum(witness) == m - 1 and witness[0] >= 14
    try:
        gamma_inv(m, witness)
        raise AssertionError("Strictness witness unexpectedly inverted!")
    except ValueError:
        pass
    print(f"[4/5] 3-copy injection Gamma & Gamma^{{-1}} + strictness witness verified at m = 66 ({3 * count_p2:,} images across all {count_p2:,} partitions in P_2(66), 0 collisions).")

    # Check 5: Exact DP verification of 4 * q_{od}^{eu,(A)}(2m) < p(m) and Conjecture 10.3 for 1 <= m <= 200
    for m in range(1, 201):
        assert 4 * q_od[2 * m] < p[m], f"4 q_od < p failed at m={m}"
        assert q_eu[2 * m] > 5 * q_od[2 * m], f"Conjecture 10.3 failed at m={m}"
    print(f"[5/5] Exact DP verified 4*q_od(2m) < p(m) and q_eu(2m) > 5*q_od(2m) for all 1 <= m <= 200.")
    print(f"      Sample values: m=65 -> 4*q_od={4*q_od[130]:,} < p(65)={p[65]:,}; "
          f"m=100 -> 4*q_od={4*q_od[200]:,} < p(100)={p[100]:,}; "
          f"m=200 -> 4*q_od={4*q_od[400]:,} < p(200)={p[200]:,}.")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
