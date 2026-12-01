# Resolution of Open Problems 4, 5, and 8 on the Face Lattice of the Permutohedron (`arXiv:2611.25741v1`)

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Source:** Giovanni Rossi, *Beyond geometric lattices: pseudo-atoms and redundant join representations in the face lattice of the permutohedron*, [`arXiv:2611.25741v1`](https://arxiv.org/abs/2611.25741) (November 19, 2026), Section 10.3.

## Outcome

**Three open problems from Section 10.3 resolved:**

1. **Open Problem 5 (Universal Purity):** Proved unconditionally that the independent-set complex $I(L)$ is **pure of dimension $\operatorname{rk}(L) - 1$** for **every** finite atomic graded lattice $L$, and in particular $I(\mathcal{L}_n)$ is pure of dimension $n - 1$ for every $n \ge 2$.
2. **Open Problem 4 (Irredundant Size Spectrum & Covering):** Proved unconditionally that **every** integer $k \in \{2, 3, \dots, \operatorname{rk}(x)\}$ occurs as the size of an irredundant generating set of $x$ for every $x \in \mathcal{L}_n$ with $\operatorname{rk}(x) \ge 2$; characterized all maximum-size ($\operatorname{rk}(x) \ge 3$) irredundant sets as the $s(x)$ open neighborhoods $N_x(\pi)$ in the face $1$-skeleton; and determined exact covering numbers $\gamma(\mathcal{L}_3) = 3$ and $\gamma(\mathcal{L}_4) = 9 > 24/3 = 8$.
3. **Open Problem 8 (Minimum Hypercube Dimension of $(S_n, 2\delta)$):** Proved the universal exponential lower bound $d_{\min}(n) \ge 2^n - n - 1$ for all $n \ge 2$ via $\operatorname{rank}(M_n) = 2^n - n - 1$, constructed an explicit **12-dimensional** tetrahedral-cut isometric embedding of $(S_4, 2\delta)$ into $\{0, 1\}^{12}$ beating $2^4 - 2 = 14$, and proved $d_{\min}(2) = 2$, $d_{\min}(3) = 6$, and $d_{\min}(4) = 12$ are exact.

<p align="center">
  <img src="../../assets/permutohedron_lattice.svg" alt="Resolution of Open Problems 4, 5, and 8 on the Face Lattice of the Permutohedron" width="880" />
</p>

## Artifacts

- [`proof.md`](proof.md) — Complete self-contained mathematical proof
- [`audit.md`](audit.md) — Statement fidelity, Lean 4 axiom audit, and Python verification summary
- [`paper.pdf`](paper.pdf) · [`paper.tex`](paper.tex) — Typeset paper and LaTeX source
- [`PermutohedronLattice.lean`](PermutohedronLattice.lean) — Pure Lean 4 core formalization (zero Mathlib, zero `sorry`, zero `native_decide`)
- [`verify.py`](verify.py) — Standalone zero-dependency Python 3 verifier
