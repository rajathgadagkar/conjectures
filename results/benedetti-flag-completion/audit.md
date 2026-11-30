# Verification Audit: Benedetti–Menara, Question 9.1 (Normality of Pure Flag Completions)

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Preprint:** [arXiv:2611.08071v1](https://arxiv.org/abs/2611.08071) (November 5, 2026)  
**Result:** Negative answer to Question 9.1 for every $k \ge 2$ ($d = k + 2$)  
**Lean Toolchain:** `leanprover/lean4:v4.36.0` (pure Lean 4 core, zero Mathlib)

---

## 1. Statement Fidelity

- **Definitions matched:** Pure $(d-1)$-dimensional simplicial complex, dual graph $G(\Delta)$, normality (every face star including $\emptyset$ is dual-connected), property $(G_k)$ (no minimal nonfaces of size $3, \dots, d - k$), and flag completion $\widehat{\Delta}$ (clique complex of the $1$-skeleton).
- **Quantifiers matched:** Question 9.1 asks whether normality of $\Delta$, $(G_k)$, and purity of $\widehat{\Delta}$ imply normality of $\widehat{\Delta}$ for $k \ge 2$; we refute this for every $k \ge 2$ via $\Delta_k = \Delta_0 * \langle c_1, \dots, c_{k-2} \rangle$ ($d = k + 2$).

---

## 2. Lean 4 Kernel Audit (`FlagCompletionNormality.lean`, 542 lines)

- **Forbidden constructs:** `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, or Mathlib imports.
- **Compiler warnings:** `0`.
- **Axiom check (`#print axioms`):**

| Theorem | Axioms | Status |
| :--- | :--- | :---: |
| `FlagCompletionNormality.delta0_pure_and_distinct` | `[propext]` | PASS |
| `FlagCompletionNormality.adj0_is_exact_1skel` | `[propext]` | PASS |
| `FlagCompletionNormality.verifyStarConnected_sound` | `[propext, Quot.sound]` | PASS |
| `FlagCompletionNormality.delta0_empty_star_ok` | `[propext]` | PASS |
| `FlagCompletionNormality.delta0_all_vertex_stars_ok` | `[propext]` | PASS |
| `FlagCompletionNormality.delta0_all_edge_stars_ok` | `[propext]` | PASS |
| `FlagCompletionNormality.delta0_hat_pure` | `[propext]` | PASS |
| `FlagCompletionNormality.delta0_hat_isolated_K4` | `[propext, Quot.sound]` | PASS |
| `FlagCompletionNormality.cone_inter_mask` | `[propext, Quot.sound]` | PASS |
| `FlagCompletionNormality.question_9_1_refuted_for_all_k` | `[propext, Quot.sound]` | PASS |

---

## 3. Independent Python Verification (`verify.py`)

Zero external dependencies (Python 3.9+ stdlib only):

- **Base counterexample $\Delta_0$ ($k = 2, d = 4$):** $|V| = 32$, $f$-vector $= [1, 32, 139, 189, 81]$, $\chi = 1$, exhaustively normal on all $361$ faces; Bron–Kerbosch confirms $\widehat{\Delta_0}$ is pure $3$-dimensional ($83$ facets, extra cliques `[(0, 1, 2, 3), (13, 14, 15, 16)]`) with dual-graph components `[1, 1, 81]`.
- **Cone lifting ($k = 3, 4$; $d = 5, 6$):** Exhaustively verified pure normal $\Delta_k$ and pure $\widehat{\Delta_k}$ with dual-graph components `[1, 1, 81]`.

---

## 4. Artifacts

- [`paper.tex`](paper.tex) · [`paper.pdf`](paper.pdf)
- [`proof.md`](proof.md)
- [`FlagCompletionNormality.lean`](FlagCompletionNormality.lean)
- [`verify.py`](verify.py)
- Diagram: [`../../assets/flag_completion_normality.svg`](../../assets/flag_completion_normality.svg)
