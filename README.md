# conjectures

**Formally verified proofs and refutations of open mathematical conjectures and questions from recent arXiv preprints.**

This repository collects self-contained resolutions of open problems in combinatorics, graph theory, discrete mathematics, and elementary number theory. Every result pairs a human-readable mathematical writeup (`paper.tex`) with a **zero-`sorry` Lean 4 formalization** (checked strictly against standard axioms) and an **independent zero-dependency Python 3 verifier**, all automatically checked on every push via [GitHub Actions](.github/workflows/verify.yml).

---

## Results

| # | Problem | Source Preprint | Outcome | Artifacts |
| :-: | :--- | :--- | :--- | :--- |
| 1 | [Allie–Du Preez–Hefty–Mafunda, Conjecture 4.4](results/allie-remoteness-segment-sequence/) | [arXiv:2611.27685](https://arxiv.org/abs/2611.27685) (Nov 2026) | **Refuted** — explicit (8, 3)-D-tree (n = 658) achieves max transmission **201,252**, beating the starlike tree (**209,082**) and all 242 (Δ, 2)-D-trees (**≥ 201,282**) | [Lean 4](results/allie-remoteness-segment-sequence/AllieRemoteness.lean) · [Python BFS](results/allie-remoteness-segment-sequence/verify.py) · [LaTeX](results/allie-remoteness-segment-sequence/paper.tex) |

---

## Featured Result: Refutation of Conjecture 4.4 (arXiv:2611.27685)

In *Proximity and Remoteness in Trees with given Segment Sequence* ([arXiv:2611.27685v1](https://arxiv.org/abs/2611.27685)), Allie, Du Preez, Hefty, and Mafunda study trees with a prescribed **segment sequence** D = (ℓ₁, ℓ₂, …, ℓₖ) — the non-increasing list of edge-lengths of maximal degree-2 paths between leaves and branch vertices (vertices of degree ≥ 3). The **remoteness** ρ(T) of a tree T of order n is the maximum average distance of a vertex, equivalently `(1 / (n - 1)) * max_v σ(v, T)` where `σ(v, T)` is the sum of distances from `v` to all other vertices.

**Conjecture 4.4** states that for every segment sequence D, a remoteness-minimising D-tree is always either **starlike** (1 branch vertex) or a **(Δ, 2)-D-tree** (2 branch vertices).

We refute this conjecture using the 14-segment sequence:

```text
D = (500, 100, 10, 10, 10, 10, 10, 1, 1, 1, 1, 1, 1, 1)    (order n = 658, M = 657)
```

<p align="center">
  <img src="assets/counterexample_tree.svg" alt="Counterexample T* vs Best (Delta, 2)-D-tree" width="880" />
</p>

### Why the Conjecture Fails
- **Exact excess-transmission decomposition:** Subtracting the sequence-only constant `C(D) = ∑ ℓ(ℓ + 1)/2 = 130,582`, every leaf `x` on a length-`ℓ` pendant segment at branch vertex `b` has excess transmission `∑_S ℓ_S · d_T(b, S) + ℓ(M - ℓ)`.
- **Discrete subset-sum gap for (Δ, 2)-D-trees:** When the length-500 segment is internal and the length-100 segment lies on side `A`, balancing the two sides gives a continuous optimum at `W_B* = 29.27`. However, no sub-multiset of `{10, 10, 10, 10, 10, 1, 1, 1, 1, 1, 1, 1}` sums to `28` or `29`, forcing every (Δ, 2)-D-tree to either `W_B ≤ 27` (max transmission ≥ **202,052**) or `W_B ≥ 30` (max transmission ≥ **201,282**).
- **Bypassing the gap with 3 branch vertices:** Making both the length-100 and length-500 segments internal in the (8, 3)-D-tree `T*` (with 7 length-1 leaves at `b₀`, 2 length-10 leaves at `b₁`, and 3 length-10 leaves at `b₂`) achieves max transmission **201,252** (`ρ(T*) = 67,084 / 219 ≈ 306.3196`), strictly below every starlike and (Δ, 2)-D-tree.

Full proof, raw BFS verification, and Lean 4 formalization: [results/allie-remoteness-segment-sequence/](results/allie-remoteness-segment-sequence/).

---

## Repository Structure

```text
conjectures/
├── .github/workflows/verify.yml   # Automated CI: Python verifiers + Lean 4 kernel & axiom audit
├── assets/                        # Diagrams and visual summaries
├── lean-toolchain                 # Pinned Lean 4 toolchain (leanprover/lean4:v4.36.0)
├── results/
│   └── <result-slug>/
│       ├── README.md              # Problem statement, summary, and reproduction steps
│       ├── <Module>.lean          # Pure Lean 4 formalization (zero sorry, standard axioms only)
│       ├── verify.py              # Standalone zero-dependency Python 3 verifier
│       └── paper.tex              # Self-contained LaTeX proof note
├── LICENSE                        # MIT License
└── README.md
```

---

## Verification & Audit Standards

Every entry added under `results/<slug>/` must satisfy four requirements before merging:

1. **Statement Fidelity:** Every definition, quantifier, and boundary condition is checked verbatim against the source preprint to prevent subtle formalization mismatches.
2. **Kernel-Verified Lean 4 Proof (`*.lean`):** Compiles cleanly under the pinned `lean-toolchain` with zero `sorry`, zero `admit`, and zero `native_decide`. CI inspects `#print axioms` output and fails if any non-standard axiom (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`) appears.
3. **Independent Computational Verification (`verify.py`):** A standalone, zero-dependency Python 3 script verifies every witness directly from raw combinatorial/graph definitions (e.g., all-pairs BFS on explicit vertex-edge graphs), independent of the algebraic shortcuts used in the formal proof.
4. **Self-Contained Writeup (`paper.tex`):** A concise, human-readable LaTeX note presenting the complete proof, exact bounds, and transparent provenance.

---

## Reproducing Locally

Prerequisites: Python 3.10+ and [elan](https://github.com/leanprover/elan) (which automatically reads `lean-toolchain`).

```bash
# 1. Run all standalone Python verifiers
for f in results/*/verify.py; do python3 "$f"; done

# 2. Compile and axiom-check all Lean 4 formalizations
for f in results/*/*.lean; do lean "$f"; done

# 3. (Optional) Compile LaTeX notes to PDF
cd results/allie-remoteness-segment-sequence && pdflatex paper.tex
```

---

## License & Disclosure

Released under the [MIT License](LICENSE).

*Disclosure: Results in this repository are developed with AI assistance during exploration, counterexample search, proof drafting, and Lean 4 formalization. Every claim is independently verified by the Lean 4 kernel and standalone computational checkers; preprints are externally unrefereed.*
