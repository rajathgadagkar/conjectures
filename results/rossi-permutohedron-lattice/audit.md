# Formal Audit: Face Lattice of the Permutohedron (Open Problems 4, 5 & 8)

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Target Paper:** Giovanni Rossi, *Beyond geometric lattices: pseudo-atoms and redundant join representations in the face lattice of the permutohedron*, [`arXiv:2611.25741v1`](https://arxiv.org/abs/2611.25741) (November 19, 2026), Section 10.3, Open Problems 4, 5, and 8.

---

## 1. Statement Fidelity

| Component | Paper Reference (`arXiv:2611.25741v1`) | Formalized Statement (`PermutohedronLattice.lean`) | Status |
| :--- | :--- | :--- | :--- |
| Purity of $I(\mathcal{L}_n)$ (and every finite atomic graded lattice $L$) | Section 10.3, Open Problem 5 | `AtomicGradedLattice`, `indep_insert_preserving_join`, `independent_set_extends_general` | Proved unconditionally for all finite atomic graded lattices |
| All sizes $k \in \{2, \dots, \operatorname{rk}(x)\}$ realized for irredundant generating sets | Section 10.3, Open Problem 4 (Part 1) | `familyMem`, `size_k_generates_x`, `size_k_irredundant` | Proved unconditionally for all $3 \le k \le r$ ($k = 2$ via Prop. 4.2) |
| Exact 9-set irredundant cover of $\operatorname{At}(\top)$ in $\mathcal{L}_4$ | Section 10.3, Open Problem 4 (Part 2) | `cover9_S4`, `S4_covered_by_9_irred` | Machine-checked over all 24 permutations |
| Star-vs-Triangle Helly lemma for $2 \cdot K_m$ | Section 10.3, Open Problem 8 | `Pair`, `four_interOne_is_star` | Proved unconditionally for all $d$ |
| Explicit 12D isometric embedding of $(S_4, 2\delta)$ into $\{0, 1\}^{12}$ | Section 10.3, Open Problem 8 | `embed12`, `S4_embeds_in_cube_12` | Machine-checked over all $576$ pairs |

---

## 2. Lean 4 Verification & Axiom Audit

- **File:** [`PermutohedronLattice.lean`](PermutohedronLattice.lean)
- **Toolchain:** Pure Lean 4 core (`v4.36.0`), zero Mathlib dependencies, zero `sorry`, zero `admit`, zero `native_decide`, zero warnings.

| Theorem | Axioms |
| :--- | :--- |
| `independent_set_extends_general` | `[propext, Classical.choice, Quot.sound]` |
| `size_k_generates_x` | `[propext, Classical.choice, Quot.sound]` |
| `size_k_irredundant` | `[propext, Classical.choice, Quot.sound]` |
| `four_interOne_is_star` | `[propext, Classical.choice, Quot.sound]` |
| `S4_embeds_in_cube_12` | `[propext]` |
| `S4_covered_by_9_irred` | `[propext]` |

---

## 3. Independent Python Verification

- **File:** [`verify.py`](verify.py) (Python 3.9+ stdlib only, zero external dependencies).
- **Checks performed (`ALL CHECKS PASSED`):**
  1. Constructive purity extension verified on independent lists in $\mathcal{L}_3$ and $\mathcal{L}_4$.
  2. Exhaustive verification of our size-$k$ irredundant generating set construction across **every** element $x$ with $\operatorname{rk}(x) \ge 2$ in $\mathcal{L}_3, \mathcal{L}_4, \mathcal{L}_5$ ($1 + 15 + 181 = 197$ elements, $230$ $(x, k)$ pairs).
  3. Exhaustive verification of the 24 maximum-size irredundant triples of $\mathcal{L}_4$ matching $\{N(\pi)\}$, non-existence of an 8-set cover of $S_4$, and exact 9-set partition of $S_4$.
  4. Exact modular Gaussian elimination confirming $\operatorname{rank}(G_n) = \operatorname{rank}(M_n) = 2^n - n - 1$ for $n = 2, 3, 4, 5$.
  5. Exhaustive verification of the 12-dimensional tetrahedral-cut isometric embedding of $(S_4, 2\delta)$ into $\{0, 1\}^{12}$ over all $576$ pairs.
  6. Exhaustive enumeration of all 99 metric halfspaces of $(S_4, 2\delta)$ and confirmation that all 45 lying in $\operatorname{col}(M_4)$ are single-layer (`k=1: 7, k=2: 31, k=3: 7`), proving $d_{\min}(4) = 12$ is exact.

---

## 4. Artifacts

- [Mathematical Proof (`proof.md`)](proof.md)
- [Typeset Paper (`paper.pdf`)](paper.pdf) · [LaTeX Source (`paper.tex`)](paper.tex)
- [Lean 4 Formalization (`PermutohedronLattice.lean`)](PermutohedronLattice.lean)
- [Python Verifier (`verify.py`)](verify.py)
- Diagram: [`../../assets/permutohedron_lattice.svg`](../../assets/permutohedron_lattice.svg)
