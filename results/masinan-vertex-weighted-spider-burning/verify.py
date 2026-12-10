#!/usr/bin/env python3
"""
Standalone zero-dependency verifier for Result #22:
Vertex-Weighted Graph Burning of Spiders (arXiv:2612.02839v1, Section 5 Open Problem).

Verifies:
1. Exact capacity identity cap_W(B) = W*q^2 + r*(2*q + 1) and cap_W(B) >= B^2 / W.
2. Algebraic Single-Active-Layer Lemma (Claims 1 and 2) for all W >= 2 and the unique
   W = 1 exception characterization.
3. Constructive burning sequence algorithm on:
   - All spiders of order n <= 18 for W in {1, 2, 3, 4} (exhaustive partitions of n - 1).
   - Non-uniform vertex-weighted spiders via exact round-by-round diffusion simulation
     (Definition 2.1 of Masinan et al., arXiv:2612.02839v1).
   - Tight extremal spiders at n = cap_W(B) across W in {1..8}, B in {1..25}, including
     the W = 1 extremal family (R legs of length R + 2).
"""

from __future__ import annotations

import math
import random
from collections import deque


def cap(W: int, B: int) -> int:
    """Path burning capacity cap_W(B) = sum_{r=0}^{B-1} (2*floor(r/W) + 1)."""
    return sum(2 * (r // W) + 1 for r in range(B))


def cap_closed(W: int, B: int) -> int:
    """Closed form W*q^2 + r*(2*q + 1) where B = q*W + r, 0 <= r < W."""
    q, r = divmod(B, W)
    return W * q * q + r * (2 * q + 1)


def min_B_for_cap(W: int, n: int) -> int:
    """Smallest B >= 1 such that cap_W(B) >= n."""
    B = 1
    while cap_closed(W, B) < n:
        B += 1
    return B


def build_spider_burning_sequence(W: int, legs: list[int], B: int) -> list[tuple[int, int]]:
    """
    Construct a burning sequence [x_1, ..., x_B] for the spider with leg lengths `legs`
    (positive integers) and uniform vertex weight W, assuming 1 + sum(legs) <= cap_W(B).

    Vertices are represented as:
      - (0, 0) for the center c
      - (j, p) for the p-th vertex on leg j (1-indexed: j in 1..k, p in 1..legs[j-1]),
        where (j, 1) is adjacent to (0, 0) and (j, p) is adjacent to (j, p+1).

    Returns a list `seq` of length B where `seq[i]` (0-indexed, corresponding to round i+1)
    is the source vertex placed at round i+1 (radius floor((B - 1 - i) / W)).
    """
    n = 1 + sum(legs)
    assert n <= cap_closed(W, B), f"n={n} exceeds cap_{W}({B})={cap_closed(W, B)}"
    assert B >= 1

    # Base case B = 1: n = 1, burn the center.
    if B == 1:
        return [(0, 0)]

    M = B - 1
    R = M // W

    # Case 0: R == 0 (so M < W and cap_W(B) = B). Every ball has radius 0 (capacity 1).
    if R == 0:
        verts = [(0, 0)]
        for j, L in enumerate(legs, start=1):
            for p in range(1, L + 1):
                verts.append((j, p))
        while len(verts) < B:
            verts.append((0, 0))
        return verts[:B]

    # Case 1 (Peeling): Some leg has length >= 2*R + 1.
    for idx, L in enumerate(legs):
        if L >= 2 * R + 1:
            # Place the radius-R ball at distance R from the leaf of leg (idx + 1).
            # It covers positions [L - 2*R .. L], i.e., 2*R + 1 vertices.
            source0 = (idx + 1, L - R)
            new_legs = list(legs)
            new_legs[idx] = L - (2 * R + 1)
            # Keep leg indices consistent by preserving 0-length legs in the recursive call.
            rem_seq = build_spider_burning_sequence_with_zeros(W, new_legs, B - 1)
            return [source0] + rem_seq

    # Case 2 (All legs have length <= 2*R).
    # Identify legs of length > R, with remaining lengths a_j = L_j - R in {1..R}.
    long_legs = [(idx + 1, L - R) for idx, L in enumerate(legs) if L > R]
    long_legs.sort(key=lambda x: -x[1])
    t = len(long_legs)
    assert t <= M, f"t={t} > M={M}"

    # Special Case 2a (Unique W = 1 exception):
    # W == 1, t == M == R, and every long leg has a_i == 2 (so length R + 2).
    if W == 1 and t == M and R >= 2 and all(a == 2 for _, a in long_legs):
        # Place radius-R ball at (leg1, 1) (distance 1 from center on leg 1).
        leg1 = long_legs[0][0]
        seq = [(leg1, 1)]
        # On each of the remaining R - 1 long legs, positions R, R+1, R+2 are uncovered (3 vertices).
        # Balls 1 .. R-1 have radii R-1 .. 1 (all >= 1, path capacity >= 3).
        # Place ball i at (leg_{i+1}, R + 1) to cover R, R+1, R+2.
        for i in range(1, R):
            leg_j = long_legs[i][0]
            seq.append((leg_j, R + 1))
        # Last ball (radius 0) covers the leaf (leg1, R + 2).
        seq.append((leg1, R + 2))
        assert len(seq) == B
        return seq

    # General Case 2b: Place radius-R ball at center (0, 0).
    seq = [(0, 0)]
    # Assign balls 1..t (radii r_i = (M - i) // W, capacities c_i = 2*r_i + 1) to long_legs[0..t-1].
    uncovered_verts = []
    for i, (leg_id, a_i) in enumerate(long_legs, start=1):
        r_i = (M - i) // W
        c_i = 2 * r_i + 1
        # Uncovered segment on leg_id is positions [R + 1 .. R + a_i].
        # Place ball i at position R + 1 + min(r_i, a_i - 1) to cover [R + 1 .. R + min(c_i, a_i)].
        center_pos = R + 1 + min(r_i, a_i - 1)
        seq.append((leg_id, center_pos))
        if a_i > c_i:
            for pos in range(R + c_i + 1, R + a_i + 1):
                uncovered_verts.append((leg_id, pos))

    # Deficit D = len(uncovered_verts) must satisfy D <= M - t.
    assert len(uncovered_verts) <= M - t, (
        f"Deficit {len(uncovered_verts)} > M - t = {M - t} for W={W}, B={B}, legs={legs}"
    )
    seq.extend(uncovered_verts)
    while len(seq) < B:
        seq.append((0, 0))
    assert len(seq) == B
    return seq


def build_spider_burning_sequence_with_zeros(W: int, legs: list[int], B: int) -> list[tuple[int, int]]:
    """Helper preserving 1-based leg IDs even when some peeled legs reach length 0."""
    # Map nonzero legs to compact indices, solve, and map back.
    active = [(j + 1, L) for j, L in enumerate(legs) if L > 0]
    compact_legs = [L for _, L in active]
    compact_seq = build_spider_burning_sequence(W, compact_legs, B)
    result = []
    for leg_id, pos in compact_seq:
        if leg_id == 0:
            result.append((0, 0))
        else:
            orig_leg_id = active[leg_id - 1][0]
            result.append((orig_leg_id, pos))
    return result


def spider_distance(u: tuple[int, int], v: tuple[int, int]) -> int:
    """Graph distance in a spider between u and v."""
    if u == v:
        return 0
    if u[0] == v[0]:
        return abs(u[1] - v[1])
    return u[1] + v[1]


def verify_uniform_cover(W: int, legs: list[int], seq: list[tuple[int, int]]) -> bool:
    """Verify Lemma 2.5 covering condition for uniform weight W."""
    B = len(seq)
    verts = [(0, 0)]
    for j, L in enumerate(legs, start=1):
        for p in range(1, L + 1):
            verts.append((j, p))
    for v in verts:
        covered = False
        for idx, x in enumerate(seq):
            # Round idx + 1 has remaining time B - (idx + 1) = B - 1 - idx.
            if spider_distance(x, v) * W <= B - 1 - idx:
                covered = True
                break
        if not covered:
            return False
    return True


def simulate_weighted_burning(legs: list[int], weights: dict[tuple[int, int], int], seq: list[tuple[int, int]]) -> bool:
    """
    Directly simulate the round-by-round vertex-weighted burning process (Definition 2.1
    of arXiv:2612.02839v1):
      - At round t (1..B), vertex seq[t-1] is activated if not yet active.
      - Any vertex v activated at round a(v) transmits fire to all its neighbors at
        round a(v) + w(v).
      - Returns True iff every vertex of the spider is activated at or before round B.
    """
    B = len(seq)
    # Build adjacency list.
    adj: dict[tuple[int, int], list[tuple[int, int]]] = {(0, 0): []}
    for j, L in enumerate(legs, start=1):
        for p in range(1, L + 1):
            v = (j, p)
            adj[v] = []
            prev = (0, 0) if p == 1 else (j, p - 1)
            adj[v].append(prev)
            adj[prev].append(v)

    act_time: dict[tuple[int, int], int] = {}
    for t in range(1, B + 1):
        # First, spread from already-active vertices whose activation + weight == t.
        newly_burned = []
        for v, tv in act_time.items():
            if tv + weights[v] == t:
                for nb in adj[v]:
                    if nb not in act_time:
                        newly_burned.append(nb)
        for nb in newly_burned:
            if nb not in act_time:
                act_time[nb] = t
        # Second, activate the round-t source seq[t - 1].
        src = seq[t - 1]
        if src not in act_time:
            act_time[src] = t

    return len(act_time) == len(adj)


def integer_partitions(n: int, max_part: int | None = None):
    """Yield all partitions of n in non-increasing order."""
    if max_part is None:
        max_part = n
    if n == 0:
        yield []
        return
    for first in range(min(n, max_part), 0, -1):
        for rest in integer_partitions(n - first, first):
            yield [first] + rest


def main():
    # 1. Capacity formula and quadratic lower bound W * cap_W(B) >= B^2.
    for W in range(1, 20):
        for B in range(1, 60):
            c1 = cap(W, B)
            c2 = cap_closed(W, B)
            assert c1 == c2, f"Mismatch at W={W}, B={B}: {c1} vs {c2}"
            assert W * c1 >= B * B, f"Quadratic bound failed at W={W}, B={B}"
    print("[PASS] 1. Exact capacity identity & W * cap_W(B) >= B^2 verified for W in 1..19, B in 1..59.")

    # 2. Algebraic Single-Active-Layer Lemma (Claims 1 and 2).
    checked_tuples = 0
    for W in range(1, 15):
        for R in range(2, 25):
            for s in range(W):
                M = W * R + s
                for d in range(M):
                    checked_tuples += 1
                    B0 = d * (R + 1) + (s + 2 - W) * R
                    q0 = d // W + 1
                    # Claim 1: for all h in {2*q0 + 1 .. R}, (h - 1) * (u_h + 1) > B0 (holds for ALL W >= 1!).
                    for h in range(2 * q0 + 1, R + 1):
                        uh = M - W * (h // 2)
                        assert (h - 1) * (uh + 1) > B0, f"Claim 1 failed at {(W, R, s, d, h)}"
                    # Claim 2: for h = 2*q0 <= R, min(M - d, B0 // (2*q0 - 1)) - u_h <= d for all W >= 2,
                    # and for W == 1 fails ONLY when d == 0 (where B0 = R, u_2 = R - 1).
                    h = 2 * q0
                    if h <= R and B0 > 0:
                        uh = M - W * q0
                        w_max = min(M - d, B0 // (h - 1))
                        if W >= 2:
                            assert w_max - uh <= d, f"Claim 2 failed at {(W, R, s, d)}"
                        else:
                            if w_max - uh > d:
                                assert d == 0 and h == 2 and B0 == R and uh == R - 1
    print(f"[PASS] 2. Algebraic Single-Active-Layer Lemma verified across {checked_tuples:,} parameter tuples.")

    # 3. Exhaustive test on all spiders of order n <= 18 for W in {1, 2, 3, 4}.
    total_exhaustive = 0
    for n in range(1, 19):
        for legs in integer_partitions(n - 1):
            for W in (1, 2, 3, 4):
                B_exact = min_B_for_cap(W, n)
                B_sqrt = math.isqrt(n * W - 1) + 1
                assert B_exact <= B_sqrt
                seq = build_spider_burning_sequence(W, legs, B_exact)
                assert verify_uniform_cover(W, legs, seq)
                total_exhaustive += 1
    print(f"[PASS] 3. Exhaustive burning construction verified on {total_exhaustive:,} spider-weight instances (n <= 18, W in 1..4).")

    # 4. Direct round-by-round diffusion simulation on non-uniform vertex-weighted spiders.
    rng = random.Random(20261210)
    nonuniform_tests = 0
    for W in range(1, 8):
        for B in range(2, 16):
            n_max = cap_closed(W, B)
            # Generate 5 random spiders of order n_max with non-uniform weights in [1..W].
            for _ in range(5):
                rem = n_max - 1
                legs = []
                while rem > 0:
                    L = rng.randint(1, min(rem, max(1, 2 * (B // W) + 2)))
                    legs.append(L)
                    rem -= L
                seq = build_spider_burning_sequence(W, legs, B)
                assert verify_uniform_cover(W, legs, seq)
                weights = {(0, 0): rng.randint(1, W)}
                for j, L in enumerate(legs, start=1):
                    for p in range(1, L + 1):
                        weights[(j, p)] = rng.randint(1, W)
                assert simulate_weighted_burning(legs, weights, seq)
                nonuniform_tests += 1
    print(f"[PASS] 4. Round-by-round weighted diffusion simulation verified on {nonuniform_tests:,} extremal non-uniform spiders.")

    # 5. Extremal W = 1 family (R legs of length R + 2, n = (R+1)^2) and tight W >= 2 spiders.
    for R in range(2, 25):
        legs = [R + 2] * R
        B = R + 1
        seq = build_spider_burning_sequence(1, legs, B)
        assert verify_uniform_cover(1, legs, seq)
    for W in range(2, 9):
        for B in range(2, 26):
            n = cap_closed(W, B)
            R = (B - 1) // W
            # Balanced near-extremal spider with legs of length R + 1 and R + 2.
            rem = n - 1
            legs = []
            while rem >= R + 2:
                legs.append(R + 2)
                rem -= R + 2
            if rem > 0:
                legs.append(rem)
            seq = build_spider_burning_sequence(W, legs, B)
            assert verify_uniform_cover(W, legs, seq)
    print("[PASS] 5. Extremal W = 1 exception family (R = 2..24) and tight W >= 2 spiders (B <= 25) verified.")
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
