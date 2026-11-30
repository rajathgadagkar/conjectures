# Counterexample to Conjecture 4.4 of Allie, Du Preez, Hefty, and Mafunda (arXiv:2611.27685)

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)

**Source:** Imran Allie, Brandon Du Preez, Zion Hefty, and Sonwabile Mafunda, [*Proximity and Remoteness in Trees with given Segment Sequence*](https://arxiv.org/abs/2611.27685) (`arXiv:2611.27685v1`, November 20, 2026).

**Conjecture 4.4:** *Let D = (ℓ₁, ℓ₂, …, ℓₖ) be a segment sequence. Then the D-tree with minimum remoteness is starlike or a (Δ, 2)-D-tree.*

**Outcome:** **Refuted.**

<p align="center">
  <img src="../../assets/counterexample_tree.svg" alt="Counterexample T* vs Best (Delta, 2)-D-tree" width="860" />
</p>

## Summary of the Counterexample

Consider the 14-segment sequence:

```text
D = (500, 100, 10, 10, 10, 10, 10, 1, 1, 1, 1, 1, 1, 1)
```

Every D-tree has order `n = 658` (`M = n - 1 = 657`) and segment-sum constant `C(D) = ∑ ℓ(ℓ + 1)/2 = 130,582`.

Let `T*` be the (8, 3)-D-tree with three branch vertices `b₀ —(100)— b₁ —(500)— b₂`, attaching:
- 7 pendant segments of length `1` at `b₀` (`deg(b₀) = 8`),
- 2 pendant segments of length `10` at `b₁` (`deg(b₁) = 4`),
- 3 pendant segments of length `10` at `b₂` (`deg(b₂) = 4`).

| D-tree family | Branch vertices | Best max transmission σ | Remoteness ρ(T) | Margin vs. T* |
| :--- | :-: | :-: | :-: | :-: |
| **Counterexample T\*** | **3** (degrees 8, 4, 4) | **201,252** | **306.3196** (`67084/219`) | — |
| Best (Δ, 2)-D-tree (of 242) | 2 | 201,282 | 306.3653 | +30 |
| Unique starlike D-tree | 1 | 209,082 | 318.2374 | +7,830 |

## Mechanism: Subset-Sum Gap

For any (Δ, 2)-D-tree with internal segment `L = 500` and the length-100 segment on side `A`, balancing the two sides yields a continuous optimum at `W_B* = 29.27` (excess transmission `70,335`). Because `{10, 10, 10, 10, 10, 1, 1, 1, 1, 1, 1, 1}` has **no subset summing to `28` or `29`**, every (Δ, 2)-D-tree is forced to:
- `W_B ≤ 27` → excess transmission `≥ 71,470` (total `≥ 202,052`), or
- `W_B ≥ 30` → excess transmission `≥ 70,700` (total `≥ 201,282`).

Making the length-100 segment internal in `T*` bypasses this discrete gap and achieves excess transmission `70,670` (total `201,252`).

## Files

- [`verify.py`](verify.py) — Zero-dependency Python 3 verifier (raw BFS over all 658 vertices + exhaustive check of all 242 non-isomorphic (Δ, 2)-D-trees).
- [`AllieRemoteness.lean`](AllieRemoteness.lean) — Pure Lean 4 formalization (zero Mathlib, zero `sorry`, axioms `[propext, Quot.sound]` only).
- [`paper.tex`](paper.tex) — Self-contained LaTeX note with full algebraic proof.

## Reproduce

```bash
python3 verify.py
lean AllieRemoteness.lean
```
