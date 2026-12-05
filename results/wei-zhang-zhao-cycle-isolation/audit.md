# Verification & Audit Report: Wei–Zhang–Zhao Conjecture 1.5 on $C_k$-Isolation

**Author:** Rajath Gadagkar  
**Result:** Disproved Conjecture 1.5 of Wei, Zhang, and Zhao ([arXiv:2310.17337v1](https://arxiv.org/abs/2310.17337); *Discrete Mathematics, Algorithms and Applications*, 2026)

---

## 1. Statement Fidelity Audit

| Paper Statement (`arXiv:2310.17337v1`, Conjecture 1.5) | Formalized / Proved Claim | Fidelity |
| --- | --- | --- |
| Connected simple graph $G \not\cong C_k$ of size $m = \lvert E(G) \rvert$ | Subdivided $K_4$ graph $G(a, b, c)$ ($m = 2k$, four degree-$3$ vertices), chained copies $G_q(a, b, c)$ ($m_q = (2k+3)q - 3$), and $3$-subdivided torus $H_t = (T_{4t})_3$ ($m_t = 96t^2$, degree-$4$ branch vertices) | Exact |
| $C_k$-isolating set $D \subseteq V(G)$: $G - N_G[D]$ has no $C_k$ subgraph | Explicit simple $k$-cycle avoiding `inClosedNbr x` for every valid vertex $x$ (`subdivK4_survives_single_deletion`) and explicit simple comb cycle of length $8t^2 + 2t$ avoiding any $\lvert S \rvert \le t$ (`torus_comb_cycle_exists`) | Exact |
| Conjectured bound $\iota(G, C_k) \le (m + 1)/(k + 2)$ | Strictly violated for every $k \ge 9$ (`2 * (k + 2) > m + 1`), with unbounded additive excess `(q + 2)/(k + 2)` (`chainedK4_unbounded_additive_gap`) and unbounded multiplicative ratio `> (t + 1) / 4` (`torus_unbounded_multiplicative_violation`) | Exact |

---

## 2. Lean 4 Formalization Audit

- **File:** [CycleIsolationCounterexamples.lean](CycleIsolationCounterexamples.lean)
- **Toolchain:** Pure Lean 4 core (`v4.36.0`, zero Mathlib, zero external imports)
- **Forbidden constructs:** Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.

| Formalized Theorem | Role | Axioms (`#print axioms`) |
| --- | --- | --- |
| `CycleIsolationCounterexamples.subdivK4_survives_single_deletion` | Every single closed-neighborhood deletion $N[x]$ in $G(a, b, c)$ ($a, b, c \ge 3$) leaves a valid, injective, cyclically adjacent $k$-cycle ($k = a + b + c$) | `[propext, Classical.choice, Quot.sound]` |
| `CycleIsolationCounterexamples.subdivK4_violates_conjecture` | For all $k \ge 9$, $a = 3, b = 3, c = k - 6$ gives $m = 2k$ and $2(k + 2) > m + 1$ | `[propext, Classical.choice, Quot.sound]` |
| `CycleIsolationCounterexamples.chainedK4_unbounded_additive_gap` | For all $k \ge 9, q \ge 1$, $m_q = (2k+3)q - 3$ satisfies $2q(k+2) = (m_q + 1) + (q + 2)$ | `[propext, Classical.choice, Quot.sound]` |
| `CycleIsolationCounterexamples.torus_comb_cycle_exists` | For all $t \ge 1$ and any $S$ with $\lvert S \rvert \le t$ in $T_{4t}$, constructs an explicit pairwise-distinct comb cycle of exact length $8t^2 + 2t$ avoiding $S$ | `[propext, Quot.sound]` |
| `CycleIsolationCounterexamples.torus_unbounded_multiplicative_violation` | For all $t \ge 1$ ($m_t = 96t^2, k_t = 24t^2 + 6t$), proves $m_t + 1 < 4(k_t + 2)$, $4(t+1)(k_t+2) > (t+1)(m_t+1)$, and for $t \ge 3$, $(t+1)(k_t+2) > m_t + 1$ | `[propext, Quot.sound]` |

---

## 3. Standalone Python Verification Audit

- **File:** [verify.py](verify.py) (Python 3.9+, stdlib only)
- **Checks passed (`ALL CHECKS PASSED.`):**
  1. Subdivided $K_4$ family $G(3, 3, k - 6)$ for all $k \in \{9, \dots, 40\}$: verified connectedness, $n = 2k - 2$, $m = 2k$, surviving $C_k$ after every single deletion $N[x]$, acyclicity of $G - N[\{0, 1\}]$ (confirming $\iota = 2$), and $2(k+2) > m + 1$.
  2. Chained copies $G_q(3, 3, k - 6)$ for $k \in \{9, 10, 15, 25\}$ and $q \in \{1, 2, 5, 10\}$: verified connectedness, $m_q = (2k+3)q - 3$, single-copy closed-neighborhood locality, acyclicity after deleting $2q$ branch neighborhoods, and exact numerator gap $q + 2$.
  3. Torus Comb Cycle Lemma on $T_{4t}$ for $t \in \{1, \dots, 6\}$ across adversarial and 300 random deletion sets of size $t$: verified exact length $8t^2 + 2t$, vertex distinctness, torus adjacency, and disjointness from $S$.
  4. $3$-subdivided torus $H_t = (T_{4t})_3$ for $t \in \{1, 2, 3, 4\}$: verified $m_t = 96t^2$, $k_t = 24t^2 + 6t$, single-branch locality of every $N[x]$, lifted $k_t$-cycles in $H_t - N[D]$ across 100 random $t$-sets, $(m_t+1)/(k_t+2) < 4$, and ratio $> (t+1)/4$.
  5. Small $3$-regular counterexample $GP(8, 2)$ ($n = 16, m = 24, k = 11$): verified $C_{11} \subseteq GP(8, 2) - N[v]$ for all $16$ vertices, confirming $\iota \ge 2 > 25/13 \approx 1.9231$.

---

## 4. Artifacts

- Proof writeup: [proof.md](proof.md)
- Lean 4 formalization: [CycleIsolationCounterexamples.lean](CycleIsolationCounterexamples.lean)
- Python verifier: [verify.py](verify.py)
- LaTeX manuscript & PDF: [paper.tex](paper.tex), [paper.pdf](paper.pdf)
- Diagram: [../../assets/cycle_isolation_counterexamples.svg](../../assets/cycle_isolation_counterexamples.svg)
