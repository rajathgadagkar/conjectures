# Verification & Fidelity Audit: Result #20 (`wang-tian-k-strongly-connected-digraphs`)

**Author:** Rajath Gadagkar  
**Target Preprint:** Qinglin Wang and Yingzhi Tian, *Extremal Problems for the Family of $k$-Strongly Connected Digraphs*, [arXiv:2605.01269](https://arxiv.org/abs/2605.01269) (May 2, 2026), Conjecture 1.  
**Diagram:** [`assets/wang_tian_k_strongly_connected.svg`](../../assets/wang_tian_k_strongly_connected.svg)

---

## 1. Mathematical & Logical Verification

| Component | Statement Checked | Status |
| :--- | :--- | :--- |
| Exact Bidirectional Identity | $`\lvert A(D) \rvert + m_0(D) = \binom{n}{2} + \lvert E(G_{\leftrightarrow}(D)) \rvert`$ for all simple digraphs $D$ | Verified in Lean 4 (`arcCount_add_nonAdjCount`) and Python (2,000 random digraphs) |
| Bidirectional Lifting | $D$ is $`\mathcal{D}_k`$-free $\implies$ $`G_{\leftrightarrow}(D)`$ is $`\mathcal{H}_k`$-free | Verified in Lean 4 (`dkFree_imp_bidir_hkFree`) |
| Universal Upper Reduction | $`\mathrm{ex}(n, \mathcal{D}_k) \le \binom{n}{2} + \mathrm{ex}(n, \mathcal{H}_k)`$ | Verified in Lean 4 (`mader_bound_implies_wang_tian`) |
| Extremal Construction $D(n, k)$ | $`\mathcal{D}_k`$-free for all $k \ge 2$, $q \ge 0$, $0 \le r \le k - 2$ | Verified in Lean 4 (`extremalDigraph_dkFree`) and Python (21 exact subgraph searches) |
| Exact Arc Count of $D(n, k)$ | $`2\lvert A(D(n, k)) \rvert + r(k - 1 - r) = n(n - 1) + (3k - 4)(n - k + 1)`$ | Verified in Lean 4 (`extremalDigraph_arcCount`) and Python (182 pairs $k \in [2, 8], n \in [k, 30]$) |
| Exact Unconditional $k = 1, 2$ | $`\mathrm{ex}(n, \mathcal{D}_1) = \binom{n}{2}`$, $`\mathrm{ex}(n, \mathcal{D}_2) = \binom{n}{2} + (n - 1)`$ | Verified from scratch in Lean 4 (`ex_D1_upper`, `ex_D2_upper`, `ex_D2_sharp`) |
| Exact $`k \in \{3, 4, 5, 6\}`$ | $`\mathrm{ex}(n, \mathcal{D}_k) = \binom{n}{2} + \frac{3k - 4}{2}(n - k + 1)`$ for $(k - 1) \mid n$, large $n$ | Follows from `mader_bound_implies_wang_tian` + Mader (1972, 1979) + `extremalDigraph_arcCount_divisible` |
| Strict Improvement $k \ge 7$ | $`\frac{19}{12}(k - 1)(n - k + 1) < \frac{11}{6}(k - 1)(n - k + 1) - \binom{k - 1}{2}`$ for $n \ge 3k - 4$ | Verified algebraically and in Python (460 $(k, n)$ pairs) |

## 2. Lean 4 Kernel & Axiom Audit

- **File:** `WangTianStronglyConnected.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0` (pure Lean 4 core, zero Mathlib)
- **Forbidden constructs:** `0` occurrences of `sorry`, `admit`, `native_decide`, or custom `axiom`
- **Axioms used:** Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), checked via `#print axioms` on all 9 exported main theorems
- **No-shortcuts check:** Every theorem is proved for arbitrary symbolic `n, k, q, r : Nat` — no finite-case enumeration

## 3. Independent Python 3 Verification (`verify.py`)

Zero third-party dependencies (Python 3.9+ standard library only: `itertools`, `random`):
- `[1/5]` 2,000 random digraphs confirm the exact bidirectional identity and universal upper bound.
- `[2/5]` 182 instances of $D(n, k)$ ($k \in [2, 8], n \in [k, 30]$) match the exact closed-form arc count.
- `[3/5]` 21 instances of $D(n, k)$ ($`k \in \{2, 3, 4\}`$, $n \le 9$) verified $`\mathcal{D}_k`$-free by exact subgraph connectivity search.
- `[4/5]` Exhaustive enumeration of all digraphs for $`(n, k) \in \{(2, 2), (3, 2), (4, 2), (4, 3)\}`$ confirms $`\mathrm{ex}(2, \mathcal{D}_2) = 2`$, $`\mathrm{ex}(3, \mathcal{D}_2) = 5`$, $`\mathrm{ex}(4, \mathcal{D}_2) = 9`$, and $`\mathrm{ex}(4, \mathcal{D}_3) = 11`$.
- `[5/5]` 460 pairs $(k, n)$ confirm strict improvement of the Bernshteyn–Kostochka reduction ($19/12$) over Wang–Tian's bound ($11/6$).
- **Result:** `ALL CHECKS PASSED.`
