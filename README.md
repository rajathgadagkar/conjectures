# Conjectures

**Formally verified proofs and refutations of open mathematical conjectures and questions from recent arXiv preprints.**

This repository collects self-contained resolutions of open problems across mathematics—spanning combinatorics, graph theory, number theory, algebra, and discrete mathematics. Every result pairs a human-readable mathematical writeup (`paper.tex`) with a **zero-`sorry` Lean 4 formalization** (checked strictly against standard axioms) and an **independent zero-dependency Python 3 verifier**, all automatically verified on every push via [GitHub Actions](.github/workflows/verify.yml).

---

## Results

| # | Domain | Problem | Source Preprint | Outcome | Artifacts |
| :-: | :--- | :--- | :--- | :--- | :--- |
| 1 | Graph Theory | [Allie–Du Preez–Hefty–Mafunda, Conjecture 4.4](results/allie-remoteness-segment-sequence/) | [arXiv:2611.27685](https://arxiv.org/abs/2611.27685) (Nov 2026) | **Refuted** — explicit (8, 3)-D-tree (n = 658) achieves max transmission **201,252**, beating the starlike tree (**209,082**) and all 242 (Δ, 2)-D-trees (**≥ 201,282**) | [Lean 4](results/allie-remoteness-segment-sequence/AllieRemoteness.lean) · [Python BFS](results/allie-remoteness-segment-sequence/verify.py) · [LaTeX](results/allie-remoteness-segment-sequence/paper.tex) |
| 2 | Number Theory | [Mandal–Mohan, Conjecture 1.19](results/mandal-mohan-fibonacci-harmonic/) | [arXiv:2611.32519](https://arxiv.org/abs/2611.32519) (Nov 2026) | **Proved** — for all k ≥ 3, `n^k / ∑_{i=1}^n F_i^{-k} ∈ ℕ` iff `n ∈ {1, 2}`, via combined 2-adic + 3-adic valuation and `L_{4·3^h} ≡ 1 (mod 3)` non-cancellation | [Lean 4](results/mandal-mohan-fibonacci-harmonic/MandalMohanHarmonic.lean) · [Python](results/mandal-mohan-fibonacci-harmonic/verify.py) · [LaTeX](results/mandal-mohan-fibonacci-harmonic/paper.tex) |

---

## Result Spotlights

### 1. Refutation of Conjecture 4.4 on Tree Remoteness (`arXiv:2611.27685`)

Allie, Du Preez, Hefty, and Mafunda conjectured that for every tree segment sequence D = (ℓ₁, …, ℓₖ), a remoteness-minimising D-tree is always either starlike (1 branch vertex) or a (Δ, 2)-D-tree (2 branch vertices). For the 14-segment sequence `D = (500, 100, 10⁵, 1⁷)` (`n = 658`), the continuous (Δ, 2) optimum `W_B* = 29.27` falls in the unreachable subset-sum gap `{28, 29}` of `{10⁵, 1⁷}`, forcing every (Δ, 2)-D-tree to max transmission ≥ **201,282**. Making both the length-100 and length-500 segments internal in the (8, 3)-D-tree `T*` bypasses the gap and attains **201,252**.

<p align="center">
  <img src="assets/counterexample_tree.svg" alt="Counterexample T* vs Best (Delta, 2)-D-tree" width="880" />
</p>

### 2. Proof of Conjecture 1.19 on Fibonacci Generalized Harmonic Means (`arXiv:2611.32519`)

Mandal and Mohan showed that `n^k / ∑_{i=1}^n F_i^{-k} ∈ ℕ` holds only for `n ∈ {1, 2}` (`k = 1`) and `n ∈ {1, 2, 3}` (`k = 2`), and conjectured that for every `k ≥ 3` only `n ∈ {1, 2}` work. Combining the 2-adic valuation (`ν₂(V_{n,k}) = k(h₂ + 3)`) with the 3-adic valuation (`ν₃(V_{n,k}) = k(h₃ + 1)`, where the two-maximizer case `R, 2R` never cancels modulo 3 because `L_{4·3^h} ≡ 1 (mod 3)`) yields `V_{n,k} ≥ (2^{h₂+3} · 3^{h₃+1})^k > (n²/6)^k ≥ n^k` for every `n ≥ 6`. The remaining cases `n = 4, 5` satisfy `U_{n,k} > n^k` directly, and `n = 3` reduces to `2^{k+1} + 1 = 3^a`, which is impossible for `k ≥ 3` modulo 16.

---

## Repository Structure

```text
conjectures/
├── .github/workflows/verify.yml   # Automated CI: Python verifiers + Lean 4 kernel & axiom audit
├── assets/                        # Diagrams and visual summaries
├── lean-toolchain                 # Pinned Lean 4 toolchain (leanprover/lean4:v4.36.0)
├── results/
│   ├── allie-remoteness-segment-sequence/
│   │   ├── README.md
│   │   ├── AllieRemoteness.lean
│   │   ├── verify.py
│   │   └── paper.tex
│   └── mandal-mohan-fibonacci-harmonic/
│       ├── README.md
│       ├── MandalMohanHarmonic.lean
│       ├── verify.py
│       └── paper.tex
├── LICENSE                        # MIT License
└── README.md
```

---

## Verification & Audit Standards

Every entry added under `results/<slug>/` satisfies four requirements:

1. **Statement Fidelity:** Definitions, quantifiers, and edge cases are verified verbatim against the source preprint.
2. **Kernel-Verified Lean 4 Proof (`*.lean`):** Compiles cleanly under the pinned `lean-toolchain` with zero `sorry`, zero `admit`, and zero `native_decide`. CI audits `#print axioms` and rejects any non-standard axiom (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).
3. **Independent Computational Verification (`verify.py`):** A standalone, zero-dependency Python 3 script checks every witness and identity from raw definitions.
4. **Self-Contained Writeup (`paper.tex`):** A concise LaTeX note with the complete human-readable proof.

---

## Reproducing Locally

Prerequisites: Python 3.10+ and [elan](https://github.com/leanprover/elan) (which automatically reads `lean-toolchain`).

```bash
# 1. Run all standalone Python verifiers
for f in results/*/verify.py; do python3 "$f"; done

# 2. Compile and axiom-check all Lean 4 formalizations
for f in results/*/*.lean; do lean "$f"; done

# 3. (Optional) Compile a LaTeX note to PDF
cd results/mandal-mohan-fibonacci-harmonic && pdflatex paper.tex
```

---

## License & Disclosure

Released under the [MIT License](LICENSE).

*Disclosure: Results in this repository are developed with AI assistance during exploration, counterexample search, proof drafting, and Lean 4 formalization. Every claim is independently verified by the Lean 4 kernel and standalone computational checkers; preprints are externally unrefereed.*
