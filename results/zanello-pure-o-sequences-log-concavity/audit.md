# Formal Audit: Log-Concavity Failure for Pure $O$-Sequences (Zanello Question 9(2)–(3))

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Target Paper:** Fabrizio Zanello, *Log-concavity of level Hilbert functions and pure $O$-sequences*, [`arXiv:2210.09447v2`](https://arxiv.org/abs/2210.09447) (*J. Commut. Algebra* 16 (2024), no. 2, 245–256), Question 9(2) and Question 9(3).

---

## 1. Statement Fidelity

| Component | Paper Reference (`arXiv:2210.09447v2`) | Formalized Statement (`PureOSequenceLogConcavity.lean`) | Status |
| :--- | :--- | :--- | :--- |
| Zanello's Lemma 3 (`a > T_{k+1}` breaks log-concavity) | Lemma 3, Section 2 | `zanello_lemma3` | Proved unconditionally for all `k, a` |
| Question 9(2): Log-concavity fails for every $r \ge 3$ and all large $t$ | Question 9(2), Section 3 | `zanello_question_9_2_and_9_3` | **Proved unconditionally** |
| Question 9(3): Exact threshold $t_0(r) = 2$ with zero gaps for all $r \ge 4$ | Question 9(3), Section 3 | `r4_disjoint_divisors`, `r4_union_iff`, `boxSimplexCount_eq`, `r4_plateau_gt_tri`, `r4_non_log_concave` | **Resolved completely for all $r \ge 4, t \ge 2$** |
| Question 9(3) for $r = 3$: zero gaps for all $t \ge 4$ | Question 9(3), Section 3 | `r3_generator_count`, `r3_disjoint_*`, `r3_corner_union_iff`, `r3_plateau_gt_tri`, `r3_non_log_concave` | **Proved for all $t \ge 4$** (only $(3, 2)$ and $(3, 3)$ remain open) |

---

## 2. Lean 4 Verification & Axiom Audit

- **File:** [`PureOSequenceLogConcavity.lean`](PureOSequenceLogConcavity.lean)
- **Toolchain:** Pure Lean 4 core (`v4.36.0`), zero Mathlib dependencies, zero `sorry`, zero `admit`, zero `native_decide`, zero warnings.

| Theorem | What It Certifies | Axioms |
| :--- | :--- | :--- |
| `zanello_lemma3` | $(T_{k+1} + a)^2 < (T_{k+2} + a)(T_k + a)$ whenever $a > T_{k+1}$ | `[propext, Quot.sound]` |
| `r4_disjoint_divisors` | Exact divisor disjointness of $F$ and $\{G_0, \dots, G_d\}$ for $r \ge 4$ | `[propext, Quot.sound]` |
| `r4_union_iff` | Exact union characterization of divisors of $\{G_0, \dots, G_d\}$ | `[propext, Quot.sound]` |
| `boxSimplexCount_eq` | Exact $(a_2, a_3)$ count equals $T_{d+9} - 20$ for all $d \ge 0$ | `[propext, Quot.sound]` |
| `r4_plateau_gt_tri` | $5 \cdot 2^{r-4}(T_{d+9} - 20) > T_{d+r+10}$ for all $r \ge 4, d \ge 0$ | `[propext, Quot.sound]` |
| `r4_non_log_concave` | Strict log-concavity failure for every $r \ge 4, t \ge 2$ | `[propext, Quot.sound]` |
| `r3_generator_count` | Exact generator count $1 + (d_1+1) + (d_2+1) + (d_3+1) = t$ | `[propext, Quot.sound]` |
| `r3_disjoint_F_G1` … `r3_disjoint_G2_G3` | Pairwise divisor disjointness of all 4 blocks for $r = 3, t \ge 6$ | `[propext, Quot.sound]` |
| `r3_corner_union_iff` | Exact corner divisor characterization $a_2 + a_3 \le d_1$ | `[propext, Quot.sound]` |
| `r3_plateau_gt_tri` | $T_{d_1+1} + T_{d_2+1} + T_{d_3+1} > T_{d_3+2}$ for all $t \ge 6$ | `[propext, Classical.choice, Quot.sound]` |
| `r3_non_log_concave` | Strict log-concavity failure for $r = 3$ and every $t \ge 4$ | `[propext, Classical.choice, Quot.sound]` |
| `zanello_question_9_2_and_9_3` | Unified resolution for all $(r = 3, t \ge 4)$ and $(r \ge 4, t \ge 2)$ | `[propext, Classical.choice, Quot.sound]` |

---

## 3. Independent Python Verification

- **File:** [`verify.py`](verify.py) (Python 3.9+ stdlib only, zero external dependencies).
- **Checks performed (`ALL CHECKS PASSED`):**
  1. Zanello's Lemma 3 algebraic equivalence verified across $k = 1, \dots, 50$.
  2. Exact monomial divisor enumeration verifying codimension $3$, exact closed forms, and strict log-concavity failure for all $t = 4, \dots, 14$.
  3. Exact monomial divisor enumeration verifying codimension $r$, exact closed forms, and strict log-concavity failure across 12 $(r, t)$ pairs in $r \in \{4, 5, 6\}$.
  4. Exact $(a_2, a_3)$ box-simplex count $\binom{d+10}{2} - 20$ and union equivalence verified for $d = 0, \dots, 40$.
  5. Strict plateau inequalities verified across 495 $r = 3$ types ($t = 6, \dots, 500$) and 3,663 $(r, t)$ pairs ($4 \le r \le 40, 2 \le t \le 100$).

---

## 4. Artifacts

- [Mathematical Proof (`proof.md`)](proof.md)
- [Typeset Paper (`paper.pdf`)](paper.pdf) · [LaTeX Source (`paper.tex`)](paper.tex)
- [Lean 4 Formalization (`PureOSequenceLogConcavity.lean`)](PureOSequenceLogConcavity.lean)
- [Python Verifier (`verify.py`)](verify.py)
- Diagram: [`../../assets/pure_o_sequences_log_concavity.svg`](../../assets/pure_o_sequences_log_concavity.svg)
