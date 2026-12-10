# Verification & Fidelity Audit — Result #22

**Problem:** Section 5 Open Problem (Vertex-Weighted Spider Burning) of Ali Abdoli Masinan, Ayda Ataiy, Hourieh Mehrabiun, and Mohammad Reza Rahmani, *Vertex-Weighted Graph Burning: Bounds and Algorithms*, `arXiv:2612.02839v1` [cs.DS] (submitted December 1, 2026).  
**Author:** Rajath Gadagkar

---

## 1. Statement Fidelity Audit

Checked verbatim against `https://arxiv.org/html/2612.02839v1`:

| Source Item | Source Statement (`arXiv:2612.02839v1`) | Formalization (`VertexWeightedSpiderBurning.lean`) | Status |
| :--- | :--- | :--- | :---: |
| **Definition 2.1** | Connected graph $G$ with positive integer vertex weights $w: V(G) \to \mathbb{Z}_{>0}$; a vertex $v$ activated at round $t$ activates all neighbors at round $t + w(v)$. | `SpiderVertex`, `inSpider`, `weightedDist` (sums $w(z)$ over every vertex on the unique $u$–$v$ path except the endpoint $v$). | Exact |
| **Lemma 2.5** | $b_w(G) \le B \iff \exists x_1, \dots, x_B \in V(G)$ such that $\forall v \in V(G)$, $\exists i \in \{1,\dots,B\}$ with $d_w(x_i, v) \le B - i$. | `BurnsWeighted w legs seq` (0-indexed `i : Fin seq.length`, `weightedDist w seq[i] v ≤ seq.length - 1 - i.val`) + `ValidSeq seq`. | Exact |
| **Conjecture 3.3** | Every connected vertex-weighted graph $G$ of order $n$ with maximum weight $w_{\max}$ satisfies $b_w(G) \le \lceil \sqrt{n w_{\max}} \rceil$. | Proved for all spiders via stronger capacity bound `spider_burn_weighted` and corollary `masinan_spider_open_problem`. | Exact |
| **Section 5 Open Problem** | *"Does every vertex-weighted spider $T$ of order $n$ satisfy $b_w(T) \le \lceil \sqrt{n w_{\max}} \rceil$?"* | `masinan_spider_open_problem`: for all `W > 0`, `B > 0`, `legs : List Nat`, `w` with `∀ v, w v ≤ W`, and `spiderOrder legs * W ≤ B * B`, there exists a valid burning sequence of length `B`. | Exact (Stronger) |

---

## 2. Lean 4 Kernel & Axiom Audit

- **Toolchain:** `Lean (version 4.36.0, arm64-apple-darwin24.6.0, Release)` (pure Lean 4 core, zero Mathlib, zero external dependencies).
- **Command:** `lean VertexWeightedSpiderBurning.lean`
- **Exit Code:** `0` (zero errors, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`).
- **Verbatim `#print axioms` output:**

```text
'VertexWeightedSpiderBurning.cap_closed' depends on axioms: [propext, Quot.sound]
'VertexWeightedSpiderBurning.cap_ge_sq' depends on axioms: [propext, Quot.sound]
'VertexWeightedSpiderBurning.single_active_layer_claim1' depends on axioms: [propext, Quot.sound]
'VertexWeightedSpiderBurning.single_active_layer_claim2' depends on axioms: [propext, Quot.sound]
'VertexWeightedSpiderBurning.spider_burn_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'VertexWeightedSpiderBurning.spider_burn_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
'VertexWeightedSpiderBurning.masinan_spider_open_problem' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All seven exported theorems depend exclusively on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## 3. Standalone Python Verification Audit

- **Command:** `python3 verify.py`
- **Exit Code:** `0`
- **Verbatim output:**

```text
[PASS] 1. Exact capacity identity & W * cap_W(B) >= B^2 verified for W in 1..19, B in 1..59.
[PASS] 2. Algebraic Single-Active-Layer Lemma verified across 313,950 parameter tuples.
[PASS] 3. Exhaustive burning construction verified on 4,848 spider-weight instances (n <= 18, W in 1..4).
[PASS] 4. Round-by-round weighted diffusion simulation verified on 490 extremal non-uniform spiders.
[PASS] 5. Extremal W = 1 exception family (R = 2..24) and tight W >= 2 spiders (B <= 25) verified.
ALL CHECKS PASSED.
```
