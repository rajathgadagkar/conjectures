# Verification & Audit Report — Alghafri–Dossou-Olory Conjecture 51

**Source Preprint:** Ahmed Alghafri and Audace A. V. Dossou-Olory, *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*, [`arXiv:2612.00029v1`](https://arxiv.org/abs/2612.00029) (`[math.CO]`, 22 November 2026), Conjecture 51 (Section 8.4, Open Problem (3)).

**Outcome:** **Proved unconditionally** for all $2$-connected graphs $B$ of order $k \ge 3$ and all nonempty $S \subseteq V(B)$, via the strictly stronger **Pair-Hitting Generalization (Theorem 51+)**: $N(B)_{S;\mathcal{P}} \ge 1 + \mu_{\ell+q}(k-\ell)$.

---

## 1. Statement Fidelity Audit

- **Definitions checked against `arXiv:2612.00029v1`:**
  - $N(G)_S$: number of nonempty connected vertex sets (connected induced subgraphs) of $G$ containing $S$ (Section 2).
  - $T(g) = \binom{g+1}{2} = g(g+1)/2$ and $\mu_\ell(m) = \min\{\sum_{i=1}^\ell T(g_i) : g_i \ge 0,\; \sum g_i = m\} = (\ell - \rho)T(q) + \rho T(q+1)$ where $m = q\ell + \rho$, $0 \le \rho < \ell$ (Section 8.4).
  - Quantifiers: $B$ is any $2$-connected graph of order $k \ge 3$ and $S \subseteq V(B)$ has size $\ell \ge 1$.
  - Setting $q = 0$ ($\mathcal{P} = \emptyset$) in Theorem 51+ recovers Conjecture 51 verbatim.
- **Edge cases audited:**
  - $\ell = 1$: $S = \{s_1\}$ on $C_k$ gives a single gap of length $k - 1$; $V(C_k) \setminus \{s_1\}$ omitted leaves $\{s_1\}$ connected, valid iff $\mathcal{P} = \emptyset$. Handled cleanly in the base case.
  - $t = 0$ (chord ear): $B'$ is a spanning $2$-connected subgraph of $B$, so $N(B)_{S;\mathcal{P}} \ge N(B')_{S;\mathcal{P}}$ immediately.
  - $d = 0$ in Subcase 4: $\mu_{R+1}(0) = 0$, $\mu_{R+1}(c) - c = 0$ for $c \le 2 \le R+1$, and $\mu_{L+1}(m') \ge \mu_{L+R}(m')$.
  - $d \ge 1$ in Subcase 5: guaranteed because $P_i \cap S = \emptyset$ and $v_1 \in W \implies v_1 \in W \setminus S_P \implies d \ge 1$.
  - Distinctness of $B_0$ and $B_R$ when $R = r + q_2 \ge 1$: either a vertex barrier $w_s \in S_P$ or a tightened edge barrier $\{w_a, w_{a+1}\}$ strictly separates $B_0$ from $B_R$.
  - Single boundary point $(c = 2, m' = 3, R = 1)$ in Subcases 4 and 5a: handled explicitly in both prose and Lean 4.

---

## 2. Lean 4 Kernel & Axiom Audit

- **File:** `ConnectedSetsBlockBound.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0` (pure Lean 4 core, zero Mathlib dependencies)
- **Command:** `lean ConnectedSetsBlockBound.lean`
- **Result:** Exit code `0`, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`.
- **Axioms printed by `#print axioms`:** Every exported theorem depends strictly on standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`:
  - `ConnectedSetsBlockBound.sum_T_ge_mu`
  - `ConnectedSetsBlockBound.mu_superadd`
  - `ConnectedSetsBlockBound.ear_step_subcase1`
  - `ConnectedSetsBlockBound.ear_step_subcase2`
  - `ConnectedSetsBlockBound.ear_step_subcase3`
  - `ConnectedSetsBlockBound.ear_step_subcase4`
  - `ConnectedSetsBlockBound.ear_step_subcase5a`
  - `ConnectedSetsBlockBound.ear_step_subcase5b_le1`
  - `ConnectedSetsBlockBound.ear_step_subcase5b_eq2`
  - `ConnectedSetsBlockBound.base_case_cycle_bound`
  - `ConnectedSetsBlockBound.ear_blocks_aug_one`
  - `ConnectedSetsBlockBound.ear_blocks_aug_two`
  - `ConnectedSetsBlockBound.ear_blocks_split_vertex`

---

## 3. Independent Python 3 Verification Audit

- **File:** `verify.py` (standalone, Python standard library only)
- **Command:** `python3 verify.py`
- **Checks performed:**
  1. Algebraic identities of $\mu_k(m)$ (step formula, quadratic identity, superadditivity, anti-monotonicity).
  2. Exhaustive grid checks of all 5 ear-step inequalities (0 violations).
  3. Exhaustive brute-force verification of Conjecture 51 and sampled Theorem 51+ on all cycles $C_3$–$C_9$ (confirming exact sharpness).
  4. Brute-force verification of Conjecture 51 and Theorem 51+ on theta graphs $\Theta(a,b,c)$ and the non-Hamiltonian Petersen graph ($n = 10$).
  5. Randomized verification of Theorem 51+ on 100 random minimally $2$-connected graphs ($6 \le n \le 11$, $q \in \{0,1,2,3,4\}$), 3,000 instances total, 0 violations (`min_slack = 0`).
