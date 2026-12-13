# Formal Audit: Group-Theoretical Gauss Function Accumulation Points

**Author:** Rajath Gadagkar  
**Target Paper:** M. Tărnăuceanu, *On some problems regarding a group-theoretical generalization of the Gauss formula*, [`arXiv:2611.34371v1`](https://arxiv.org/abs/2611.34371) (November 25, 2026), Remark 3.4 Open Problem (first resolved by A. Rey Sanchez, [`arXiv:2611.36760v1`](https://arxiv.org/abs/2611.36760), November 27, 2026).

---

## 1. Statement Fidelity

| Component | Prior Literature (`arXiv:2611.34371v1`, `arXiv:2611.36760v1`) | Formalized Statement (`GaussGroupAccumulation.lean`) | Status |
| :--- | :--- | :--- | :--- |
| Subgroup-type & automorphism sum $S(\mathbb{Z}_{p^a} \times \mathbb{Z}_{p^b})$ | Eq. (1), Section 1; Lemmas 2.1–2.2 on paper | `S_ab2 p a b` via `autAb2` and `numCycSubgroupsAb2` (taken as definitions) | Exact algebraic match |
| Exact closed form $f(\mathbb{Z}_{p^a}\times\mathbb{Z}_{p^b}) = L(p,b) - C(p,b)/p^{a+b}$ | First proved in `arXiv:2611.36760v1` Thm. 3.1; alternative proof here | `S_ab2_exact_closed_form`, `L_pb_closed_form`, `C_pb_closed_form` | Proved for all $p \ge 2, a \ge b \ge 1$ |
| Special case $f(\mathbb{Z}_{2^a}\times\mathbb{Z}_2) = 3 - 2^{-a} \to 3$ | Non-discreteness first proved in `arXiv:2611.36760v1` Thm. 4.1 | `S_ab2_p2_b1`, `f_ab2_strict_mono`, `three_in_derivedSet` | Proved for explicit rational product set |
| General-$b_i$ derived sets $\prod L(p_i, b_i) \in \operatorname{Im}(f)^{(r)}$ | Indicated in `arXiv:2611.36760v1` Rem. 4.4; full proof here | `derivedSet`, `iterDerived`, `prod_L_in_iterDerived`, `twentyone_in_second_derivedSet` | Proved for all $r \ge 0$ on `AbelianProdIm` |

---

## 2. Lean 4 Verification & Axiom Audit

- **File:** [`GaussGroupAccumulation.lean`](GaussGroupAccumulation.lean)
- **Toolchain:** Pure Lean 4 core (`v4.36.0`), zero Mathlib dependencies, zero `sorry`, zero `admit`, zero `native_decide`, zero warnings.

| Theorem | Axioms |
| :--- | :--- |
| `S_ab2_exact_closed_form` | `[propext, Quot.sound]` |
| `S_ab2_p2_b1` | `[propext, Quot.sound]` |
| `f_ab2_strict_mono` | `[propext, Quot.sound]` |
| `f_ab2_converges_to_L` | `[propext, Quot.sound]` |
| `prod_L_in_iterDerived` | `[propext, Classical.choice, Quot.sound]` |
| `three_in_derivedSet` | `[propext, Classical.choice, Quot.sound]` |
| `twentyone_in_second_derivedSet` | `[propext, Classical.choice, Quot.sound]` |

---

## 3. Independent Python Verification

- **File:** [`verify.py`](verify.py) (Python 3.9+ stdlib only, zero external dependencies).
- **Checks performed (`ALL CHECKS PASSED`):**
  1. Brute-force Cayley-table subgroup lattice and $|\operatorname{Aut}(H)|$ enumeration for 8 abelian $p$-groups ($\mathbb{Z}_2 \times \mathbb{Z}_2$ through $\mathbb{Z}_{16} \times \mathbb{Z}_2$, $\mathbb{Z}_4 \times \mathbb{Z}_4$, $\mathbb{Z}_8 \times \mathbb{Z}_4$, $\mathbb{Z}_3 \times \mathbb{Z}_3$, $\mathbb{Z}_9 \times \mathbb{Z}_3$), matching $p^{a+b} L(p, b) - C(p, b)$ identically.
  2. Subgroup-type summation vs. closed form across 280 $(p, a, b)$ triples ($p \le 19$, $1 \le b \le 5$, $b \le a \le b + 6$), confirming strict monotonicity below $L(p, b)$.
  3. Brute-force Cayley-table verification of the non-abelian modular $2$-groups $M_{16}, M_{32}$ ($f(M_{2^{a+1}}) = 3 - 2^{-a}$) and all four Table 1 corrections: $D_8$ ($S = 28, f = 7/2$), $D_{12}$ ($S = 54, f = 9/2$), $A_4$ ($S = 42, f = 7/2$), and $Q_8 \times \mathbb{Z}_2$ ($S = 334, f = 167/8$).
  4. Brute-force Cayley-table verification of coprime multiplicativity on $\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_3$ and $\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_3 \times \mathbb{Z}_3$ ($f = \frac{5}{2} \cdot \frac{19}{3} \to \frac{35}{2}$).
  5. Cantor–Bendixson derived-set witnesses for ranks $r = 1, 2, 3, 4, 5$ ($\prod_{i=1}^r L(p_i, 1) \in \{3, 21, 441, 18963, 2104893\}$).

---

## 4. Artifacts

- [Mathematical Proof (`proof.md`)](proof.md)
- [Typeset Paper (`paper.pdf`)](paper.pdf) · [LaTeX Source (`paper.tex`)](paper.tex)
- [Lean 4 Formalization (`GaussGroupAccumulation.lean`)](GaussGroupAccumulation.lean)
- [Python Verifier (`verify.py`)](verify.py)
- Diagram: [`../../assets/gauss_group_accumulation.svg`](../../assets/gauss_group_accumulation.svg)
