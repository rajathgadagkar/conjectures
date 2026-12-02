# Independent Audit — Result #16: Ashburn's Conjecture 15 on the Kimberling Array

**Author:** Rajath Gadagkar  
**Target paper:** Alex Ashburn, *On three conjectures of Kimberling concerning the array $\lfloor k \varphi^n \rfloor$*, [arXiv:2610.05776v1](https://arxiv.org/abs/2610.05776) (October 5, 2026)  
**Diagram:** [`kimberling_lucas_minimality.svg`](../../assets/kimberling_lucas_minimality.svg)

## 1. Exact Scope of Formalization

The Lean 4 file [`KimberlingLucasMinimality.lean`](KimberlingLucasMinimality.lean) is 100% self-contained in pure Lean 4 core (no Mathlib, no external imports). Every algebraic inequality in $\mathbb{Q}(\sqrt{5})$ is encoded over the exact integer structure `Z5` (`a + b * sqrt(5)` with exact positivity predicate `Z5.Pos`), eliminating floating-point arithmetic and real-analysis dependencies entirely.

| Theorem in `KimberlingLucasMinimality.lean` | Mathematical Statement |
| --- | --- |
| `consecutive_rows_disjoint` | $R_m \cap R_{m+1} = \emptyset$ for all $m \ge 1$ (Ashburn Corollary 8(1)) |
| `pairwise_intersection_lower_bound` | $N \in R_i \cap R_j$ ($1 \le i < j$) $\implies N \ge L_{2i+1}$ |
| `proposition_10` | For odd $m \ge 3$, $L_m \in R_i \iff (i \text{ odd} \land 2i+1 \le m) \lor i = m$ |
| `conjecture_15_lower_bound` | Every $N$ appearing in at least $v \ge 2$ distinct rows satisfies $N \ge L_{4v-5}$ |
| `ashburn_conjecture_15` | Combined theorem: $L_{4v-5}$ appears in exactly $v$ rows and is minimal for all $v \ge 2$ |

## 2. Verification Checks

- **Python (`verify.py`):** 6 independent exact-integer test suites using `math.isqrt`, all passing (`ALL CHECKS PASSED`):
  1. Fibonacci/Lucas norm and cross-product identities ($n \le 80$).
  2. Consecutive row disjointness $R_m \cap R_{m+1} = \emptyset$ ($m = 1 \dots 25$, $N \le 20000$).
  3. Pairwise Intersection Theorem $\min(R_i \cap R_j) \ge L_{2i+1}$ ($i = 1 \dots 15$, confirming equality iff $i$ is odd).
  4. Exact occurrence sets $\mathcal{M}(L_m)$ for all odd $m = 3 \dots 45$ (up to $L_{45} = 2{,}537{,}720{,}636$).
  5. Ashburn's Conjecture 15 values $a(L_{4v-5}) = v$ for $v = 2 \dots 15$ and exhaustive minimality scan for $N \le 1364$ ($v = 2 \dots 5$).
  6. Exact integer parity/norm obstruction bounds on $\mathbb{Z}[\sqrt{5}]$.
- **Lean 4 (`KimberlingLucasMinimality.lean`):** Pure Lean 4 core, zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## 3. Novelty & Attribution

- Ashburn (`arXiv:2610.05776v1`, Oct 5, 2026) proved Corollary 8(1) and Proposition 10, verified Conjecture 15 numerically for $2 \le v \le 10$ up to $N \le 10^8$, and left Conjecture 15 open in Section 5.
- The **Pairwise Intersection Theorem** ($N \in R_i \cap R_j \implies N \ge L_{2i+1}$) and its Galois-conjugate / $\mathbb{Z}[\sqrt{5}]$ parity-obstruction proof are new and resolve Conjecture 15 completely for all $v \ge 2$, strengthening it to all $N$ with $a(N) \ge v$.
