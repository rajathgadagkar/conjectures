# Verification Audit: Allie–Du Preez–Hefty–Mafunda, Conjecture 4.4

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Preprint:** [arXiv:2611.27685](https://arxiv.org/abs/2611.27685) (November 2026)  
**Result:** Refutation of Conjecture 4.4  
**Lean Toolchain:** `leanprover/lean4:v4.36.0` (pure Lean 4 core, zero Mathlib)

---

## 1. Statement Fidelity

- **Definitions matched:** Segment sequence $D = (\ell_1, \dots, \ell_k)$, $D$-tree, starlike $D$-tree, $(\Delta, 2)$-$D$-tree, vertex transmission $\sigma_T(v)$, and remoteness $\rho(T) = \frac{1}{n-1} \max_{v \in V(T)} \sigma_T(v)$.
- **Quantifiers matched:** Conjecture 4.4 is universal over all tree segment sequences $D$; a single explicit sequence $D = (500, 100, 10^5, 1^7)$ and explicit $(8, 3)$-$D$-tree $T^*$ strictly beating every starlike and $(\Delta, 2)$-$D$-tree constitutes a complete refutation.

---

## 2. Lean 4 Kernel Audit (`AllieRemoteness.lean`, 264 lines)

- **Forbidden constructs:** `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, or Mathlib imports.
- **Compiler warnings:** `0`.
- **Axiom check (`#print axioms`):**

| Theorem | Axioms | Status |
| :--- | :--- | :---: |
| `AllieRemoteness.conjecture_4_4_refuted` | `[propext, Quot.sound]` | PASS |

---

## 3. Independent Python Verification (`verify.py`)

Zero external dependencies (Python 3.9+ stdlib only). Checks executed from raw graph BFS over all $658$ vertices:

- **Counterexample $T^*$ (raw BFS over all $658$ vertices):** $3$ branch vertices (degrees $[8, 4, 4]$), max transmission $= 201{,}252$ (excess $70{,}670$), remoteness $= 67{,}084 / 219 \approx 306.319635$.
- **Unique starlike $D$-tree $T_1$ (raw BFS):** max transmission $= 209{,}082$ (margin $+7{,}830$ over $T^*$).
- **Exhaustive enumeration of all $242$ non-isomorphic $(\Delta, 2)$-$D$-trees:** minimum max transmission $= 201{,}282$ (attained at $L = 500$, $A = [10, 10, 10]$, $B = [100, 10, 10, 1^7]$), independently confirmed by raw BFS (margin $+30$ over $T^*$).

---

## 4. Artifacts

- [`paper.tex`](paper.tex) · [`paper.pdf`](paper.pdf)
- [`proof.md`](proof.md)
- [`AllieRemoteness.lean`](AllieRemoteness.lean)
- [`verify.py`](verify.py)
- Diagram: [`../../assets/counterexample_tree.svg`](../../assets/counterexample_tree.svg)
