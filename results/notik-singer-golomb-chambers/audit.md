# Verification & Fidelity Audit: Result #18 (`notik-singer-golomb-chambers`)

**Author:** Rajath Gadagkar  
**Target Preprint:** Esther Notik, *Golomb rulers with real marks: the real and integer optima agree up to ten marks*, [arXiv:2611.22656v1](https://arxiv.org/abs/2611.22656) (`math.CO`, November 17, 2026), Section 7.  
**Diagram:** [`assets/singer_golomb_chambers.svg`](../../assets/singer_golomb_chambers.svg)

---

## 1. Statement Fidelity

| Aspect | Source Preprint (`arXiv:2611.22656v1`, Section 7) | Formalization & Proof |
| :--- | :--- | :--- |
| Real $1$-separated ruler | $0 = x_1 < \dots < x_n$ with $x_j - x_i \ge 1$ and $\lvert (x_j - x_i) - (x_\ell - x_k) \rvert \ge 1$ | Exact (`InChamber` over any `OrderedAddGroup α`, in particular $\mathbb{R}$) |
| Polyhedral chamber | Fixed difference order: $d_1(x) \ge 1$ and $d_{r+1}(x) - d_r(x) \ge 1$ | Exact (`InChamber` enforces $d_1 \ge 1$ and $d_{r+1} - d_r \ge 1$ on all adjacent integer differences) |
| Singer ruler | $(m^2+m+1, m+1, 1)$ Singer difference set $t \cdot D$ ($\gcd(t, q) = 1$) cut at largest cyclic gap $G$ | Proved for **all** cyclic $(q, n, 1)$ planar difference sets (`IsCyclicPlanarDiffSet` + `CutAtLargestGap`), strictly generalizing all prime powers $m$ and all multipliers $t$ |
| Unique shortest point | $x_n \ge a_n$ with equality iff $x = a$; LP dual $y > 0$ on rank-$(n-1)$ rows with $\sum y_r A_r = \mathbf{1}$ and $\sum y_r = L$ | Both primal uniqueness (`notik_singer_conjecture`) and closed-form full-rank positive integer dual (`dualWeight_pos`, `dualWeight_sum_eq_length`, `dual_certificate_feasible`, `dual_support_spans_basis`) proved unconditionally |

## 2. Lean 4 Kernel & Axiom Audit

- **File:** `SingerGolombChambers.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0` (pure Lean 4 core, zero Mathlib)
- **Forbidden constructs:** `0` occurrences of `sorry`, `admit`, `native_decide`, or custom `axiom`
- **Axioms used:** Standard Lean axioms only (`propext`, `Quot.sound` — or empty for pure `decide` witnesses)
- **Verified theorems:**
  - `gap_complete_chamber_unique` (Theorem A over arbitrary `OrderedAddGroup α`)
  - `notik_singer_conjecture` (Theorem B for all cyclic $(q, n, 1)$ planar difference sets cut at largest gap)
  - `dualWeight_pos`, `dualWeight_sum_eq_length`, `dual_certificate_feasible`, `dual_support_spans_basis` (Theorem C)
  - `singer_m2_verified`, `singer_m3_verified`, `singer_m4_verified`, `singer_m5_verified`, `singer_m7_verified` (concrete Singer witnesses, including non-globally-optimal $m = 7, n = 8$)

## 3. Independent Python 3 Verification (`verify.py`)

Zero third-party dependencies (exact `int` and `fractions.Fraction` arithmetic):
- `[1/4]` Constructs and verifies $(q, m+1, 1)$ Singer difference sets over $\mathbb{F}_{m^3}$ for all 16 prime powers $m \le 29$ (including $\mathbb{F}_4, \mathbb{F}_8, \mathbb{F}_9, \mathbb{F}_{16}, \mathbb{F}_{25}, \mathbb{F}_{27}$).
- `[2/4]` Verifies prefix completeness $\{1, \dots, G-1\} \subseteq \Delta(a)$, strict internal gap bound $g_{\mathrm{int}} \le G - 1$, and exact closed-form integer dual certificate $y_r = \lvert \{t : g_t^{\ast} \ge r\} \rvert$ across **339 distinct Singer rulers** (every coprime multiplier for $m \le 19$ plus canonical multipliers for $m \le 29$).
- `[3/4]` Confirms all 49 non-largest-gap cuts for $m \le 11$ violate prefix completeness at $g < G$, and exhibits an explicit $m = 11$ ($n = 12, q = 133$) cut at $g = 18 < G = 32$ shrinking length $115 \to 229/2 = 114.5$ inside its chamber.
- `[4/4]` Certifies non-Singer optimal Golomb rulers for $n = 3, \dots, 10$ via the same closed-form dual.
