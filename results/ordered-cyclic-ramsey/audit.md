# Verification Audit: Kucheriya–Petr–Yan, Open Conjectures 4.13, 4.22 & 4.32

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Preprint:** [arXiv:2611.08375](https://arxiv.org/abs/2611.08375) (November 2026)  
**Result:** Three infinite families covering Open Conjectures 4.13, 4.22, and 4.32  
**Lean Toolchain:** `leanprover/lean4:v4.36.0` (pure Lean 4 core, zero Mathlib)

---

## 1. Statement Fidelity

- **Definitions matched:** Ordered Ramsey numbers $R_{\mathrm{ord}}(\cdot, \cdot)$, cyclic Ramsey numbers $R_{\mathrm{cyc}}(\cdot, \cdot)$, non-crossing matchings $\mathrm{NM}_4$, monotone paths $\mathrm{MP}_\ell$, monotone cliques $\mathrm{MC}_k$, and alternating paths $\mathrm{AP}_3, \mathrm{AP}_4$.
- **Quantifiers matched:** All three theorems are proved universally for all $\ell \ge 3$ (Theorem 1), all $k \ge 3$ (Theorem 2), and all $k \ge 2$ (Theorem 3).

---

## 2. Lean 4 Kernel Audit (`OrderedCyclicRamsey.lean`, 533 lines)

- **Forbidden constructs:** `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, or Mathlib imports.
- **Compiler warnings:** `0`.
- **Axiom check (`#print axioms`):**

| Theorem | Axioms | Status |
| :--- | :--- | :---: |
| `OrderedCyclicRamsey.nm4_mp_upper` | `[propext, Quot.sound]` | PASS |
| `OrderedCyclicRamsey.nm4_mp_lower` | `[propext, Quot.sound]` | PASS |
| `OrderedCyclicRamsey.k_ap3_upper` | `[propext, Quot.sound]` | PASS |
| `OrderedCyclicRamsey.mc_ap3_lower_no_blue_AP3` | `[propext, Quot.sound]` | PASS |
| `OrderedCyclicRamsey.mc_ap3_lower_no_red_MC` | `[propext, Classical.choice, Quot.sound]` | PASS |
| `OrderedCyclicRamsey.g7_no_red_K3` | `[]` (no axioms) | PASS |
| `OrderedCyclicRamsey.g7_no_blue_AP4` | `[]` (no axioms) | PASS |
| `OrderedCyclicRamsey.blockRed_no_blue_AP4` | `[propext, Classical.choice, Quot.sound]` | PASS |
| `OrderedCyclicRamsey.blockRed_block_clique_bounds` | `[propext, Classical.choice, Quot.sound]` | PASS |
| `OrderedCyclicRamsey.block_size_and_clique_formula` | `[propext, Classical.choice, Quot.sound]` | PASS |

---

## 3. Independent Python Verification (`verify.py`)

Zero external dependencies (Python 3.9+ stdlib only):

- Verified Theorem 1 ($R_{\mathrm{cyc}}(\mathrm{NM}_4, \mathrm{MP}_\ell) = \ell + 1$) for $3 \le \ell \le 24$ (exact boundary check up to $N = 16$).
- Verified Theorem 2 ($R_{\mathrm{ord}}(\mathrm{MC}_k, \mathrm{AP}_3) = R_{\mathrm{ord}}(K_k, \mathrm{AP}_3) = 2k - 1$).
- Verified Theorem 3 ($R_{\mathrm{ord}}(K_k, \mathrm{AP}_4) \ge \lceil 7k/2 \rceil - 3$) for $2 \le k \le 12$, plus exact verification of the 7-vertex, 10-red-edge template $G_7$ (zero red $K_3$, zero blue $\mathrm{AP}_4$).

---

## 4. Artifacts

- [`paper.tex`](paper.tex) · [`paper.pdf`](paper.pdf)
- [`proof.md`](proof.md)
- [`OrderedCyclicRamsey.lean`](OrderedCyclicRamsey.lean)
- [`verify.py`](verify.py)
- Diagram: [`../../assets/ramsey_bounds.svg`](../../assets/ramsey_bounds.svg)
