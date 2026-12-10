# Result #22: Vertex-Weighted Graph Burning of Spiders

**Source Preprint:** Ali Abdoli Masinan, Ayda Ataiy, Hourieh Mehrabiun, and Mohammad Reza Rahmani, *Vertex-Weighted Graph Burning: Bounds and Algorithms*, [arXiv:2612.02839v1](https://arxiv.org/abs/2612.02839) [cs.DS], submitted December 1, 2026 — **Section 5 Open Problem on Spiders** (special case of Conjecture 3.3).

**Author:** Rajath Gadagkar

**Outcome:** **Proved Unconditionally (Stronger Exact Capacity Bound).** Every vertex-weighted spider $T$ of order $n$ with maximum vertex weight $w_{\max}$ satisfies
$$b_w(T) \le \min\bigl\{ B \in \mathbb{Z}_{>0} : \operatorname{cap}_{w_{\max}}(B) \ge n \bigr\} \le \bigl\lceil \sqrt{n w_{\max}} \bigr\rceil,$$
where $\operatorname{cap}_W(B) = \sum_{r=0}^{B-1} (2\lfloor r/W \rfloor + 1) = W q^2 + r(2q + 1)$ for $B = qW + r$ ($0 \le r < W$).

---

<p align="center">
  <img src="../../assets/vertex_weighted_spider_burning.svg" alt="Vertex-Weighted Spider Burning: Peeling, Center Placement, and Single-Active-Layer Proof" width="880" />
</p>

---

## Proof Summary

1. **Exact Capacity & Weight Monotonicity:** Writing $B = qW + r$ ($0 \le r < W$), $\operatorname{cap}_W(B) = W q^2 + r(2q + 1)$ satisfies $W \cdot \operatorname{cap}_W(B) - B^2 = r(W - r) \ge 0$, so $n \le \operatorname{cap}_W(\lceil \sqrt{nW} \rceil)$. Raising all vertex weights to $W = w_{\max}$ cannot decrease the burning number ($d_w(u, v) \le W \cdot \operatorname{dist}_T(u, v)$), reducing the problem to proving $b_W(T) \le B$ whenever $n \le \operatorname{cap}_W(B)$.
2. **Induction on $B$ (Peeling vs. Center Placement):** For $B = M + 1 \ge 2$ with $R = \lfloor M/W \rfloor$:
   - If any leg has length $\ell_j \ge 2R + 1$, placing the radius-$R$ ball at distance $R$ from its leaf peels $2R + 1 = \operatorname{cap}_W(B) - \operatorname{cap}_W(M)$ vertices and finishes by induction.
   - Otherwise every leg has $\ell_j \le 2R$. The $t$ legs of length $> R$ satisfy $t \le M$ (since $(M+1)(R+1) - (\operatorname{cap}_W(B) - 1) = (W - 1 - s)R + 1 \ge 1$) and have excess lengths $R \ge a_0 \ge \dots \ge a_{t-1} \ge 1$ with $\sum a_i + tR \le \operatorname{cap}_W(M) + 2R$.
3. **Single-Active-Layer Phenomenon:** Placing the radius-$R$ ball at the center $c$ and matching balls $1, \dots, t$ (capacities $c_i = 2\lfloor (M - 1 - i)/W \rfloor + 1$) against $a_0, \dots, a_{t-1}$ leaves total deficit
   $$D = \sum_{i=0}^{t-1} \max(0, a_i - c_i) = \sum_{h=2}^R \max(0, w_h - u_h), \qquad u_h = M - W\lfloor h/2 \rfloor,$$
   with Young-diagram budget $\sum_{h=2}^R w_h \le B_0 = d(R + 1) + (s + 2 - W)R$ where $d = M - t$. For **every** $W \ge 1$, **at most one** height layer $h = 2 q_0$ ($q_0 = \lfloor d/W \rfloor + 1$) can ever have $w_h > u_h$ (all lower layers satisfy $w_h \le t \le u_h$; all higher layers satisfy $(h - 1)(u_h + 1) > B_0$).
4. **Deficit Bound & Unique $W = 1$ Boundary Case:** At the unique layer $h = 2 q_0$, $w_{2 q_0} - u_{2 q_0} \le d = M - t$ holds unconditionally for all $W \ge 2$ (allowing the $M - t$ unused unit-capacity balls to cover all remaining vertices). For $W = 1$, the sole exception is $t = M = R \ge 2$ with $a_0 = \dots = a_{R-1} = 2$ ($R$ legs of length $R + 2$), which is resolved in four lines by shifting the radius-$R$ ball to distance $1$ from $c$ on leg $1$.

---

## Artifacts

- [`proof.md`](proof.md) — Complete human-readable mathematical proof
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf) — Self-contained LaTeX manuscript and compiled PDF
- [`VertexWeightedSpiderBurning.lean`](VertexWeightedSpiderBurning.lean) — Pure Lean 4 core formalization (`leanprover/lean4:v4.36.0`, zero Mathlib, zero `sorry`, zero `native_decide`)
- [`verify.py`](verify.py) — Standalone zero-dependency Python 3 verifier (algebraic checks, exhaustive $n \le 18$ spider verification, and direct round-by-round weighted diffusion simulation)
- [`audit.md`](audit.md) — Statement fidelity, Lean 4 kernel axiom audit, and computational verification log
