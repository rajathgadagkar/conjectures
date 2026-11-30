# Exact Slices and Matching Lower Bounds for Open Ordered and Cyclic Ramsey Conjectures (arXiv:2611.08375)

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)

**Source:** Gaurav Kucheriya, Jan Petr, and Jun Yan, [*New results on cyclic and ordered Ramsey numbers*](https://arxiv.org/abs/2611.08375) (`arXiv:2611.08375v1`, November 5, 2026), Table 1 & Section 5 (open Conjectures 4.13, 4.22, and 4.32 of Bašić–Damnjanović–Stevanović–Stošić).

**Background:** Kucheriya, Petr, and Yan resolved 12 of the 15 ordered and cyclic Ramsey conjectures of Bašić et al., leaving only three open in Table 1:
- **Conjecture 4.13:** `R_ord(MC_k, AP_ℓ) = ⌈(k - 1/2)(ℓ - 1)⌉` for `k ≥ 3, ℓ ≥ 2`,
- **Conjecture 4.22:** `R_ord(K_k, AP_ℓ) = ⌈(3kℓ - 5k)/2⌉ - 2ℓ + 5` for `k ≥ 2, ℓ ≥ 3`,
- **Conjecture 4.32:** `R_cyc(NM_{2k}, MP_ℓ) = kℓ - k + 1 - (ℓ - 2)·1{2 | k}` for `k ≥ 1, ℓ ≥ 3` (lower bound only in Proposition 3.9).

In Section 5, the authors specifically note that for Conjectures 4.13 and 4.22 *"we do not even have general lower bound constructions that match the conjectured values, unlike for Conjecture 4.32."*

**Outcome:** **Three infinite families proved (all formalized in pure Lean 4 core):**

<p align="center">
  <img src="../../assets/ramsey_bounds.svg" alt="Exact Slices and Matching Lower Bounds for Open Ramsey Conjectures" width="880" />
</p>

| Theorem | Target Conjecture | Parameters | Result | Status |
| :--- | :--- | :--- | :--- | :--- |
| **Theorem 1** | Conjecture 4.32 | `k = 2`, all `ℓ ≥ 3` | `R_cyc(NM_4, MP_ℓ) = ℓ + 1` | **Exact (Proved)** |
| **Theorem 2** | Conjectures 4.13 & 4.22 | `ℓ = 3`, all `k ≥ 3` | `R_ord(MC_k, AP_3) = R_ord(K_k, AP_3) = 2k - 1` | **Exact (Proved)** |
| **Theorem 3** | Conjecture 4.22 | `ℓ = 4`, all `k ≥ 2` | `R_ord(K_k, AP_4) ≥ ⌈7k/2⌉ - 3` | **Matching LB (Proved)** |

---

## Detailed Proofs

### 1. Theorem 1 — Conjecture 4.32 at `k = 2`: `R_cyc(NM_4, MP_ℓ) = ℓ + 1` (`ℓ ≥ 3`)

- **Lower bound (`≥ ℓ + 1`):** On `N = ℓ` cyclically ordered vertices `0, 1, …, ℓ - 1`, color only the two boundary edges `(0, 1)` and `(1, 2)` red and all other edges blue. Every red edge touches vertex `1`, so no two red edges are vertex-disjoint (zero red cyclic `NM_4`). Any cyclic `MP_ℓ` on `ℓ` vertices uses `ℓ - 1` boundary edges of `C_ℓ`, omitting at most one boundary edge, so it must hit either `(0, 1)` or `(1, 2)` (zero blue cyclic `MP_ℓ`).
- **Upper bound (`≤ ℓ + 1`):** Let `N = ℓ + 1 ≥ 4` and consider the outer boundary cycle `C_N` with edges `e_i = (i, i + 1 mod N)`. Any two vertex-disjoint boundary edges are non-crossing and form a red cyclic `NM_4`. Thus if `G` avoids red `NM_4`, every pair of red boundary edges shares a vertex:
  1. If no boundary edge is red, deleting vertex `0` leaves `N - 2 = ℓ - 1` consecutive blue boundary edges — a blue cyclic `MP_ℓ`.
  2. Otherwise, pick a red boundary edge `e_{i₀}`. Because `N ≥ 4`, the neighboring edges `e_{i₀ - 1}` and `e_{i₀ + 1}` are vertex-disjoint and cannot both be red. If `e_{i₀ + 1}` is red, then `e_{i₀}` and `e_{i₀ + 1}` are the only red boundary edges (sharing vertex `v = (i₀ + 1) mod N`); otherwise every red boundary edge is `e_{i₀}` or `e_{i₀ - 1}` (sharing vertex `v = i₀`).
  Deleting `v` leaves the remaining `N - 1 = ℓ` vertices joined in clockwise order by `ℓ - 1` blue boundary edges — a blue cyclic `MP_ℓ`.

### 2. Theorem 2 — Conjectures 4.13 & 4.22 at `ℓ = 3`: `R_ord(MC_k, AP_3) = R_ord(K_k, AP_3) = 2k - 1` (`k ≥ 3`)

Since `MC_k ⊆ K_k`, we have `R_ord(MC_k, AP_3) ≤ R_ord(K_k, AP_3)`.
- **Lower bound (`R_ord(MC_k, AP_3) ≥ 2k - 1`):** On `N = 2k - 2` vertices `0 < 1 < … < 2k - 3`, color `(u, v)` blue iff `⌊u/2⌋ = ⌊v/2⌋` (the `k - 1` consecutive pairs `{2i, 2i+1}`) and red otherwise. Every vertex `c` has at most one blue neighbor `u < c`, so there is no triple `a < b < c` with `(a, c)` and `(b, c)` both blue (zero blue `AP_3`). Any strictly increasing `k`-tuple `v_0 < v_1 < … < v_{k-1}` picks `k` vertices from `k - 1` consecutive pairs, so by pigeonhole two consecutive vertices `v_j, v_{j+1}` lie in the same pair and form a blue edge (zero red `MC_k`).
- **Upper bound (`R_ord(K_k, AP_3) ≤ 2k - 1`):** On `N = 2k - 1` vertices, avoiding blue `AP_3` means every vertex `v` has at most one blue neighbor `u < v`. Color vertices left-to-right in `{0, 1}` by setting `c(v) = 1 - c(u)` if `v` has a unique left blue neighbor `u < v`, and `c(v) = 0` otherwise. Every blue edge joins opposite colors, so by pigeonhole the larger color class has size `≥ ⌈(2k - 1)/2⌉ = k` and induces a red `K_k`.

### 3. Theorem 3 — Matching Lower Bound for Conjecture 4.22 at `ℓ = 4`: `R_ord(K_k, AP_4) ≥ ⌈7k/2⌉ - 3` (`k ≥ 2`)

Define the 7-vertex ordered template `G_7` on `{0, 1, …, 6}` with 10 red edges:
```text
E_red(G_7) = {(0,3), (0,5), (0,6), (1,4), (1,6), (2,3), (2,5), (2,6), (3,4), (4,5)}.
```
Exhaustive check over all `C(7, 3) = 35` triples and `C(7, 4) = 35` quadruples confirms `G_7` has **zero red `K_3`** and **zero blue `AP_4`** (`a < b < c < d` with `(a, d), (b, d), (b, c)` blue).

For any `k ≥ 2`, let `m = ⌊(k - 1)/2⌋` and `e = 0` (`k` odd) or `e = 3` (`k` even), so `N = 7m + e = ⌈7k/2⌉ - 4`. Partition `{0, …, N - 1}` into `m` consecutive copies of `G_7` followed (when `k` is even) by one all-blue `K_3`, with **all cross-block edges red**:
- **Zero blue `AP_4`:** Because `AP_4` is connected and all cross-block edges are red, any blue `AP_4` must lie inside a single block — impossible in `G_7` and impossible in the 3-vertex trailing block.
- **Zero red `K_k`:** Any red clique takes at most `2` vertices from each `G_7` block (since `G_7` is red-`K_3`-free) and at most `1` vertex from the trailing all-blue block, giving size `≤ 2m + 1{e = 3} = k - 1 < k`.

Thus `R_ord(K_k, AP_4) ≥ N + 1 = ⌈7k/2⌉ - 3`, matching Conjecture 4.22 for every `k ≥ 2`.

---

## Files

- [`verify.py`](verify.py) — Zero-dependency Python 3 verifier (checks all three theorems, exhaustive boundary patterns to `N = 16`, `G_7`, and block blow-ups for `2 ≤ k ≤ 12`).
- [`OrderedCyclicRamsey.lean`](OrderedCyclicRamsey.lean) — Pure Lean 4 formalization of all three theorems (zero Mathlib, zero `sorry`, standard axioms only).
- [`paper.tex`](paper.tex) — Self-contained LaTeX note.

## Reproduce

```bash
python3 verify.py
lean OrderedCyclicRamsey.lean
```
