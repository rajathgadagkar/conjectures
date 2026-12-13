# Chamber Uniqueness of Gap-Complete and Singer Golomb Rulers: An Independent Mathlib-Free Lean 4 Proof (`arXiv:2611.22656`)

**Author:** Rajath Gadagkar  
**Outcome:** Independent Mathlib-free Lean 4 formalization and general gap-complete / prefix-supported dual certificate framework for Notik's Singer-ruler chamber uniqueness conjecture (first proved by Ma–Zhang, `doi:10.5281/zenodo.24446067`, and Levinstein, `doi:10.5281/zenodo.24536094`; incorporated into Notik `arXiv:2611.22656v3`).

---

## Problem

In *Golomb rulers with real marks: the real and integer optima agree up to ten marks* ([arXiv:2611.22656](https://arxiv.org/abs/2611.22656), November 2026), Esther Notik studies real $1$-separated Golomb rulers $0 = x_1 < \dots < x_n$ ($x_j - x_i \ge 1$ and $|(x_j - x_i) - (x_\ell - x_k)| \ge 1$). Fixing the ordering of all $\binom{n}{2}$ pairwise differences partitions the feasible set into polyhedral **chambers**.

In **Section 7** of v1, Notik verified via exact LP dual certificates for all prime powers $m \le 103$ ($24{,}450$ distinct rulers, up to $104$ marks) that every **Singer ruler** (a cyclic $(m^2+m+1, m+1, 1)$ Singer difference set $t \cdot D$ cut at its largest cyclic gap $G$) is the **unique shortest point of its own chamber**, and conjectured this for all prime powers $m$. The conjecture was independently proved by Ma–Zhang (`doi:10.5281/zenodo.24446067`) and Levinstein (`doi:10.5281/zenodo.24536094`), and incorporated into `arXiv:2611.22656v3`.

## Summary of What This Note Adds

1. **General Gap-Complete Chamber Uniqueness (Theorem 1):** Call an integer Golomb ruler $0 = a_1 < \dots < a_n$ **gap-complete** if $\{1, 2, \dots, g_{\mathrm{int}}\} \subseteq \Delta(a)$, where $g_{\mathrm{int}} = \max_t (a_{t+1} - a_t)$. By induction along the tight chain $1, 2, \dots, g_{\mathrm{int}}$, every $x$ in the chamber $C(a)$ satisfies $x_{t+1} - x_t \ge a_{t+1} - a_t$ for all $t$, telescoping to $x_n \ge a_n$ with equality if and only if $x_t = a_t$ for all $t$.
2. **Application to Planar Difference Sets and Singer Rulers (Theorem 2):** For **any** cyclic $(q, n, 1)$ planar difference set (taking the planar-difference-set property as a hypothesis in Lean 4; Singer's 1938 theorem supplies the existence for all prime powers $m$) cut at its largest gap $G = q - a_n$:
   - $G \notin \Delta(a)$ (since $q - G = a_n - a_1 \in \Delta(a)$ and $\lambda = 1$), so every internal gap satisfies $g_t^* \le G - 1$;
   - for every $1 \le d \le G - 1$, $q - d > a_n$ cannot belong to $\Delta(a)$, forcing $d \in \Delta(a)$.
   Hence $\{1, \dots, g_{\mathrm{int}}\} \subseteq \{1, \dots, G - 1\} \subseteq \Delta(a)$, so every Singer ruler is gap-complete and is the unique shortest point of its chamber.
3. **Closed-Form Prefix-Supported Positive Integer Dual Certificate (Theorem 3):** The explicit positive integer vector $y_r = \lvert \{t : g_t^{\ast} \ge r\} \rvert$ ($1 \le r \le g_{\mathrm{int}}$) satisfies $y_r \ge 1$, $\sum_r y_r A_r = (1, \dots, 1)$ (by Abel summation), $\sum_r y_r = L$ (layer-cake identity), and full rank $n - 1$ ($\sum_{r=1}^{g_t^{\ast}} A_r = e_t$).
4. **Sharpness:** Every non-largest-gap cut $g < G$ misses $g \notin \Delta(a)$ below $G = g_{\mathrm{int}}$. At $m = 11$ ($n = 12, q = 133$), cutting at $g = 18 < G = 32$ admits a valid half-integral ruler of length $229/2 = 114.5 < 115$ inside its chamber.

<p align="center">
  <img src="../../assets/singer_golomb_chambers.svg" alt="Chamber Uniqueness of Gap-Complete and Singer Golomb Rulers" width="880" />
</p>

## Files

- [`proof.md`](proof.md) — Complete human-readable proof
- [`SingerGolombChambers.lean`](SingerGolombChambers.lean) — Pure Lean 4.36 core formalization (zero Mathlib, zero `sorry`, standard axioms only; takes the cyclic $(q, n, 1)$ planar-difference-set property as a hypothesis)
- [`verify.py`](verify.py) — Standalone Python 3 verifier (`339` Singer rulers across all 16 prime powers $m \le 29$, non-largest-gap sharpness at $m = 11$, and optimal rulers $n = 3..10$)
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf) — Self-contained LaTeX manuscript
- [`audit.md`](audit.md) — Statement fidelity, Lean axiom, and Python verification audit
