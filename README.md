# Conjectures

**Formally verified proofs and refutations of open mathematical conjectures and problems.**

**Author:** Rajath Gadagkar

This repository collects self-contained resolutions of open problems across mathematics—spanning combinatorics, graph theory, number theory, algebra, and discrete mathematics. Every result pairs a human-readable mathematical writeup (`paper.tex`) with a **zero-`sorry` Lean 4 formalization** (checked strictly against standard axioms) and an **independent zero-dependency Python 3 verifier**, all automatically verified on every push via [GitHub Actions](.github/workflows/verify.yml).

---

## Results

| # | Domain | Problem | Source Preprint | aiXiv | Outcome | Artifacts |
| :-: | :--- | :--- | :--- | :--- | :--- | :--- |
| 1 | Graph Theory | [Allie–Du Preez–Hefty–Mafunda, Conjecture 4.4](results/allie-remoteness-segment-sequence/) | [arXiv:2611.27685](https://arxiv.org/abs/2611.27685) (Nov 2026) | [aiXiv:2612.03476](https://aixiv.online/abs/2612.03476) | **Refuted** — explicit (8, 3)-D-tree (n = 658) achieves max transmission **201,252**, beating the starlike tree (**209,082**) and all 242 (Δ, 2)-D-trees (**≥ 201,282**) | [Proof](results/allie-remoteness-segment-sequence/proof.md) · [Audit](results/allie-remoteness-segment-sequence/audit.md) · [PDF](results/allie-remoteness-segment-sequence/paper.pdf) · [Lean 4](results/allie-remoteness-segment-sequence/AllieRemoteness.lean) · [Python](results/allie-remoteness-segment-sequence/verify.py) |
| 2 | Number Theory | [Mandal–Mohan, Conjecture 1.19](results/mandal-mohan-fibonacci-harmonic/) | [arXiv:2611.32519](https://arxiv.org/abs/2611.32519) (Nov 2026) | [aiXiv:2612.03477](https://aixiv.online/abs/2612.03477) | **Proved** — for all k ≥ 3, `n^k / ∑_{i=1}^n F_i^{-k} ∈ ℕ` iff `n ∈ {1, 2}`, via combined 2-adic + 3-adic valuation and `L_{4·3^h} ≡ 1 (mod 3)` non-cancellation | [Proof](results/mandal-mohan-fibonacci-harmonic/proof.md) · [Audit](results/mandal-mohan-fibonacci-harmonic/audit.md) · [PDF](results/mandal-mohan-fibonacci-harmonic/paper.pdf) · [Lean 4](results/mandal-mohan-fibonacci-harmonic/MandalMohanHarmonic.lean) · [Python](results/mandal-mohan-fibonacci-harmonic/verify.py) |
| 3 | Algebra | [Huang–Liu–Lu–Tang, Section 5 (Becker's Conjecture)](results/becker-diagonal-compositions/) | [arXiv:2611.11750](https://arxiv.org/abs/2611.11750) (Nov 2026) | [aiXiv:2612.03478](https://aixiv.online/abs/2612.03478) | **Improved** — slashes Theorem 3.2 bounds over `ℚ` from `[r, s, 4]` to `[r, s, 3]` for `d = 3` (rational, via Ryley's identity) and from `[r, s, 16]` to `[r, s, 6]` for `d = 5` (polynomial, via a 6-term multigrade identity) | [Proof](results/becker-diagonal-compositions/proof.md) · [Audit](results/becker-diagonal-compositions/audit.md) · [PDF](results/becker-diagonal-compositions/paper.pdf) · [Lean 4](results/becker-diagonal-compositions/BeckerCompositions.lean) · [Python](results/becker-diagonal-compositions/verify.py) |
| 4 | Combinatorics | [Kucheriya–Petr–Yan, Open Conjectures 4.13, 4.22 & 4.32](results/ordered-cyclic-ramsey/) | [arXiv:2611.08375](https://arxiv.org/abs/2611.08375) (Nov 2026) | [aiXiv:2612.03481](https://aixiv.online/abs/2612.03481) | **Proved (3 infinite families)** — `R_cyc(NM_4, MP_ℓ) = ℓ + 1` (`ℓ ≥ 3`), `R_ord(MC_k, AP_3) = R_ord(K_k, AP_3) = 2k - 1` (`k ≥ 3`), and first general matching lower bound `R_ord(K_k, AP_4) ≥ ⌈7k/2⌉ - 3` (`k ≥ 2`) via `G_7` blow-ups | [Proof](results/ordered-cyclic-ramsey/proof.md) · [Audit](results/ordered-cyclic-ramsey/audit.md) · [PDF](results/ordered-cyclic-ramsey/paper.pdf) · [Lean 4](results/ordered-cyclic-ramsey/OrderedCyclicRamsey.lean) · [Python](results/ordered-cyclic-ramsey/verify.py) |
| 5 | Polynomials / Probability | [Hasanbegović, Section 4 Open Questions (Unfair 0–1 Polynomials)](results/hasanbegovic-unfair-polynomials/) | [arXiv:2611.14596](https://arxiv.org/abs/2611.14596) (Nov 2026) | [aiXiv:2612.03482](https://aixiv.online/abs/2612.03482) | **Sharp splitting + partial resolution** — slashes two-block threshold to sharp `N*(d_v, d_w) = max(2d_v, 2d_w, d_v + d_w + min(d_v, d_w))` (up to 20% degree reduction), proves exact fairness criterion for `n ≥ N*`, and establishes converse lifting | [Proof](results/hasanbegovic-unfair-polynomials/proof.md) · [Audit](results/hasanbegovic-unfair-polynomials/audit.md) · [PDF](results/hasanbegovic-unfair-polynomials/paper.pdf) · [Lean 4](results/hasanbegovic-unfair-polynomials/HasanbegovicPolynomials.lean) · [Python](results/hasanbegovic-unfair-polynomials/verify.py) |
| 6 | Semigroups / Commutative Algebra | [Bhardwaj–Cisto–Deshpande, Generalized Wilf's Conjecture for Graded `S_T^d`](results/bhardwaj-generalized-wilf/) | [arXiv:2611.20086](https://arxiv.org/abs/2611.20086) (Nov 2026) | [aiXiv:2612.03483](https://aixiv.online/abs/2612.03483) | **Proved unconditionally** — proves `h_i ≤ s_i + 1` for all `T ⊊ ℕ`, sharp `g(S_T^d) ≤ d·n(S_T^d)`, and Generalized & Extended Wilf for **all** `d ≥ 1` and **all** symmetric `T` (removing every restriction of Theorems 5.5 & 5.6) | [Proof](results/bhardwaj-generalized-wilf/proof.md) · [Audit](results/bhardwaj-generalized-wilf/audit.md) · [PDF](results/bhardwaj-generalized-wilf/paper.pdf) · [Lean 4](results/bhardwaj-generalized-wilf/GeneralizedWilfGraded.lean) · [Python](results/bhardwaj-generalized-wilf/verify.py) |
| 7 | Coding Theory / Finite Geometry | [Shu Liu, Conjecture 1 (Even-Characteristic `[q+2, 3]` Self-Orthogonal MDS Codes)](results/liu-self-orthogonal-mds/) | [arXiv:2611.30048](https://arxiv.org/abs/2611.30048) (Nov 2026) | [aiXiv:2612.03484](https://aixiv.online/abs/2612.03484) | **Explicit constructions (`q = 16` + odd `m ≥ 5`)** — constructs explicit Lunelli–Sce `[18, 3, 16]` code over `GF(16)` and closed-form translation-hyperoval `[2^m+2, 3, 2^m]` codes for all odd `m ≥ 5` (complementing Huang–Liu's `q ≥ 16` resolution) | [Proof](results/liu-self-orthogonal-mds/proof.md) · [Audit](results/liu-self-orthogonal-mds/audit.md) · [PDF](results/liu-self-orthogonal-mds/paper.pdf) · [Lean 4](results/liu-self-orthogonal-mds/SelfOrthogonalMDS.lean) · [Python](results/liu-self-orthogonal-mds/verify.py) |
| 8 | Discrete Geometry / Simplicial Complexes | [Benedetti–Menara, Question 9.1 (Normality of Pure Flag Completions)](results/benedetti-flag-completion/) | [arXiv:2611.08071](https://arxiv.org/abs/2611.08071) (Nov 2026) | [aiXiv:2612.03485](https://aixiv.online/abs/2612.03485) | **Refuted for all `k ≥ 2` (`d = k + 2`)** — constructs a 32-vertex, 81-facet pure normal 3-ball `Δ₀` whose flag completion `Δ̂₀` is pure 3-dimensional yet disconnected (`3` dual components: `81, 1, 1`), and lifts via `(k-2)`-fold cones to all `k ≥ 2` (`d - k ≥ 3` open) | [Proof](results/benedetti-flag-completion/proof.md) · [Audit](results/benedetti-flag-completion/audit.md) · [PDF](results/benedetti-flag-completion/paper.pdf) · [Lean 4](results/benedetti-flag-completion/FlagCompletionNormality.lean) · [Python](results/benedetti-flag-completion/verify.py) |
| 9 | Partitions / Analytic Combinatorics | [Coons / Calkin–Wilf, Open Problem CW2 & Limit-Inferior Monotonicity](results/coons-calkin-wilf-max-growth/) | [arXiv:2611.08109](https://arxiv.org/abs/2611.08109) (Nov 2026) | [aiXiv:2612.03486](https://aixiv.online/abs/2612.03486) | **CW2 Proved & Liminf Refuted (all `ℓ ≥ 2`)** — proves exact finite-interval maxima `max_{n < ℓ^{m+1}} b_{ℓ²-2, ℓ}(n) = A_ℓ(m)` attained at alternating-digit `n_m = ℓ q_m`, exact maximal order `log_ℓ((ℓ-1+√(ℓ²+2ℓ-3))/2) < 1`, and `b_{k,ℓ}(ℓ^m - 1) = 1` for all `ℓ - 1 ≤ k ≤ 2ℓ - 2` | [Proof](results/coons-calkin-wilf-max-growth/proof.md) · [Audit](results/coons-calkin-wilf-max-growth/audit.md) · [PDF](results/coons-calkin-wilf-max-growth/paper.pdf) · [Lean 4](results/coons-calkin-wilf-max-growth/CalkinWilfMaxGrowth.lean) · [Python](results/coons-calkin-wilf-max-growth/verify.py) |
| 10 | Group Theory | [Tărnăuceanu, Remark 3.4 Open Problem (Accumulation Points of `Im(f)`)](results/tarnauceanu-gauss-group-accumulation/) | [arXiv:2611.34371](https://arxiv.org/abs/2611.34371) (Nov 2026) | [aiXiv:2612.03487](https://aixiv.online/abs/2612.03487) | **Closed form & derived-set hierarchy** — proves exact `f(Z_{p^a} × Z_{p^b}) = L(p,b) - C(p,b)/p^{a+b}`, `f(Z_{2^a} × Z_2) = 3 - 2^{-a} → 3`, and `∏_{i=1}^r L(p_i, b_i) ∈ Im(f)^{(r)}` infinite for all `r ≥ 1` (independent of Rey Sanchez) | [Proof](results/tarnauceanu-gauss-group-accumulation/proof.md) · [Audit](results/tarnauceanu-gauss-group-accumulation/audit.md) · [PDF](results/tarnauceanu-gauss-group-accumulation/paper.pdf) · [Lean 4](results/tarnauceanu-gauss-group-accumulation/GaussGroupAccumulation.lean) · [Python](results/tarnauceanu-gauss-group-accumulation/verify.py) |
| 11 | Additive Combinatorics | [Awan–Miller–Nguyen–Senger–Wong, Question 4 (Sumset Multiplicity Limits)](results/awan-sumset-multiplicity-limit/) | [arXiv:2611.07303](https://arxiv.org/abs/2611.07303) (Nov 2026) | [aiXiv:2612.03488](https://aixiv.online/abs/2612.03488) | **Resolved (All 3 Parts)** — derives exact generating function & top-gcd layer `ν_q^{(m)}(s) = C(q-1, k-1)` when `m ∣ s` (`0` otherwise), refutes unconditional limit for **all** `σ ∈ (0, h+1)` (`limsup - liminf ≥ 1/(k-1)!`), and proves residue-class convergence to degree-`(k-1)` Curry–Schoenberg B-spline piecewise polynomials | [Proof](results/awan-sumset-multiplicity-limit/proof.md) · [Audit](results/awan-sumset-multiplicity-limit/audit.md) · [PDF](results/awan-sumset-multiplicity-limit/paper.pdf) · [Lean 4](results/awan-sumset-multiplicity-limit/SumsetMultiplicityLimit.lean) · [Python](results/awan-sumset-multiplicity-limit/verify.py) |
| 12 | Order Theory / Lattice Theory | [Rossi, Open Problems 4, 5 & 8 (Face Lattice of the Permutohedron)](results/rossi-permutohedron-lattice/) | [arXiv:2611.25741](https://arxiv.org/abs/2611.25741) (Nov 2026) | [aiXiv:2612.03489](https://aixiv.online/abs/2612.03489) | **Problems 4, 5 (purity) & 8** — proves `I(L)` is pure of dim `rk(L) - 1` (Problem 5 purity, complementing Raz), constructs irredundant sets of every size `2..rk(x)` with `γ(L_3) = 3, γ(L_4) = 9` (Problem 4), and proves `2^n - n - 1 ≤ d_min(n) ≤ 2^n - 2` with `d_min(4) = 12 < 14` (Problem 8) | [Proof](results/rossi-permutohedron-lattice/proof.md) · [Audit](results/rossi-permutohedron-lattice/audit.md) · [PDF](results/rossi-permutohedron-lattice/paper.pdf) · [Lean 4](results/rossi-permutohedron-lattice/PermutohedronLattice.lean) · [Python](results/rossi-permutohedron-lattice/verify.py) |
| 13 | Spectral Graph Theory | [Manna–Mandal–Tura, Open Problem 14.2 (Distance Spectra of Connected Cographs)](results/manna-cograph-distance-spectra/) | [arXiv:2611.06981](https://arxiv.org/abs/2611.06981) (Nov 2026) | [aiXiv:2612.03490](https://aixiv.online/abs/2612.03490) | **Part (i) Refuted & Part (ii) Sharpness** — proves `-2` is a left accumulation point via `G_m = K_1 ∨ (H_m ∪ H_m)`, constructs `G_{k,s,r,t} = K_r ∨ (K_{s,...,s} ∪ E_t)` attaining `m_G(s-2) = ∇(G) = k` for all `k ≥ 1, s ≥ 2` when `t(r - 2s + 2) = s(s-1)`, and proves Lou–Lin's `r = 1` family has `m_G = k - 1` | [Proof](results/manna-cograph-distance-spectra/proof.md) · [Audit](results/manna-cograph-distance-spectra/audit.md) · [PDF](results/manna-cograph-distance-spectra/paper.pdf) · [Lean 4](results/manna-cograph-distance-spectra/CographDistanceSpectra.lean) · [Python](results/manna-cograph-distance-spectra/verify.py) |
| 14 | Combinatorial Commutative Algebra | [Zanello, Question 9(2)–(3) (Log-Concavity of Stanley's Pure `O`-Sequences)](results/zanello-pure-o-sequences-log-concavity/) | [arXiv:2210.09447](https://arxiv.org/abs/2210.09447) (*J. Commut. Algebra* 2024) | [aiXiv:2612.03491](https://aixiv.online/abs/2612.03491) | **Question 9(2) Proved & Question 9(3) Resolved (Zero Gaps)** — proves exact threshold `t_0(r) = 2` with zero gaps for **every** `r ≥ 4` via a unified `t`-monomial family (`a = 5·2^{r-4}(C(d+10,2) - 20) > C(K+1,2)`), and proves log-concavity failure for **every** `t ≥ 4` in `r = 3` via balanced 3-corner simplex unions (leaving only `(3,2)` and `(3,3)` open in all of `ℕ²`) | [Proof](results/zanello-pure-o-sequences-log-concavity/proof.md) · [Audit](results/zanello-pure-o-sequences-log-concavity/audit.md) · [PDF](results/zanello-pure-o-sequences-log-concavity/paper.pdf) · [Lean 4](results/zanello-pure-o-sequences-log-concavity/PureOSequenceLogConcavity.lean) · [Python](results/zanello-pure-o-sequences-log-concavity/verify.py) |
| 15 | Extremal Graph Theory | [Wei–Zhang–Zhao, Conjecture 1.5 (`C_k`-Isolation Number Size Bound)](results/wei-zhang-zhao-cycle-isolation/) | [arXiv:2310.17337](https://arxiv.org/abs/2310.17337) (*DMAA* 2026) | [aiXiv:2612.03492](https://aixiv.online/abs/2612.03492) | **Disproved (All `k ≥ 9` & Unbounded Ratio → +∞)** — constructs subdivided `K_4` family `G(a,b,c)` (`m = 2k, ι = 2 > (2k+1)/(k+2)`) for every `k ≥ 9` (`k ∈ {5..8}` open), chained copies with excess `(q+2)/(k+2) → +∞`, and `3`-subdivided torus `H_t = (T_{4t})_3` (`ratio > (t+1)/4 → +∞`), plus 3-regular `GP(8, 2)` at `k = 11` | [Proof](results/wei-zhang-zhao-cycle-isolation/proof.md) · [Audit](results/wei-zhang-zhao-cycle-isolation/audit.md) · [PDF](results/wei-zhang-zhao-cycle-isolation/paper.pdf) · [Lean 4](results/wei-zhang-zhao-cycle-isolation/CycleIsolationCounterexamples.lean) · [Python](results/wei-zhang-zhao-cycle-isolation/verify.py) |
| 16 | Number Theory / Combinatorics | [Ashburn, Conjecture 15 (Minimal Multiplicity in the Kimberling Array `⌊k φ^n⌋`)](results/ashburn-kimberling-lucas-minimality/) | [arXiv:2610.05776](https://arxiv.org/abs/2610.05776) (Oct 2026) | [aiXiv:2612.03493](https://aixiv.online/abs/2612.03493) | **Proved (All `v ≥ 2`)** — proves the stronger **Pairwise Intersection Theorem** (`N ∈ R_i ∩ R_j` with `1 ≤ i < j` implies `N ≥ L_{2i+1}`, sharp iff `i` is odd) via pure `ℤ[√5]` Galois-conjugate parity obstruction; combined with `R_m ∩ R_{m+1} = ∅`, yields `a(N) ≥ v ⇒ N ≥ L_{4v-5}` with exact equality `a(L_{4v-5}) = v` | [Proof](results/ashburn-kimberling-lucas-minimality/proof.md) · [Audit](results/ashburn-kimberling-lucas-minimality/audit.md) · [PDF](results/ashburn-kimberling-lucas-minimality/paper.pdf) · [Lean 4](results/ashburn-kimberling-lucas-minimality/KimberlingLucasMinimality.lean) · [Python](results/ashburn-kimberling-lucas-minimality/verify.py) |
| 17 | Spectral Graph Theory | [Suvagiya, Minimum Spectral Radius Conjecture for Signed `C_n(1, 2)`](results/suvagiya-signed-circulant-spectral-radius/) | [arXiv:2607.18334](https://arxiv.org/abs/2607.18334) (Jul 2026) | [aiXiv:2612.03494](https://aixiv.online/abs/2612.03494) | **Disproved (All `n = 8m ≥ 32`)** — explicit anti-periodic period-8 signing `σ*` (`s = [+1,+1,-1,+1,-1,-1,+1,-1]`) has exact Bloch radius `√(4 + √(10 + 2√5)) ≈ 2.79360 < 2.79452 ≈ ρ_-(32) ≤ ρ_-(8m)` (asymptotic gap `0.03482 > 0`), certified over `ℤ` via an exact Fejér–Riesz + Gershgorin SOS certificate (`1000‖Ax‖² ≤ 7809‖x‖²`) with 25% balanced 4-cycles | [Proof](results/suvagiya-signed-circulant-spectral-radius/proof.md) · [Audit](results/suvagiya-signed-circulant-spectral-radius/audit.md) · [PDF](results/suvagiya-signed-circulant-spectral-radius/paper.pdf) · [Lean 4](results/suvagiya-signed-circulant-spectral-radius/SignedCirculantCounterexample.lean) · [Python](results/suvagiya-signed-circulant-spectral-radius/verify.py) |
| 18 | Combinatorics / Discrete Optimization | [Notik, Section 7 Conjecture (Chamber Uniqueness of Singer Golomb Rulers)](results/notik-singer-golomb-chambers/) | [arXiv:2611.22656](https://arxiv.org/abs/2611.22656) (Nov 2026) | [aiXiv:2612.03495](https://aixiv.online/abs/2612.03495) | **Proved (All Prime Powers `m` & All Planar Difference Sets)** — cutting any cyclic `(q, n, 1)` difference set at its largest gap `G` forces `g_int ≤ G - 1` and complete prefix `{1, …, G - 1} ⊆ Δ(a)`, yielding a 5-line telescoping uniqueness proof over any ordered group (`ℝ`) and a closed-form positive integer LP dual `y_r = #{t : g_t* ≥ r}` of full rank `n - 1` | [Proof](results/notik-singer-golomb-chambers/proof.md) · [Audit](results/notik-singer-golomb-chambers/audit.md) · [PDF](results/notik-singer-golomb-chambers/paper.pdf) · [Lean 4](results/notik-singer-golomb-chambers/SingerGolombChambers.lean) · [Python](results/notik-singer-golomb-chambers/verify.py) |
| 19 | Combinatorics / Polynomials | [Byun–Poznanović, Conjecture 1.1(a)–(b) (Generalized Glasby–Paseman Sequences, `ℓ = 2`, All `a > 0`)](results/byun-poznanovic-glasby-paseman-log-concavity/) | [arXiv:2604.14639](https://arxiv.org/abs/2604.14639) (Apr 2026) | [aiXiv:2612.03496](https://aixiv.online/abs/2612.03496) | **Proved for `ℓ = 2`, All `a ∈ ℝ₊`, All `m ≥ 1` (Zero Exceptions)** — proves strict log-convexity of `D_2(r; x) = ∑ C(r,i)² x^i` via its exact Legendre 3-term recurrence and Turán identity (`r(r+1)T_r = (r²-1)(1-x)²T_{r-1} + D_{r-1}((1+x)D_r - (1-x)²D_{r-1})`), plus exact failure thresholds `ℓ ≥ 5` (denominator) and `ℓ ≥ 8` (`m = 3`) | [Proof](results/byun-poznanovic-glasby-paseman-log-concavity/proof.md) · [Audit](results/byun-poznanovic-glasby-paseman-log-concavity/audit.md) · [PDF](results/byun-poznanovic-glasby-paseman-log-concavity/paper.pdf) · [Lean 4](results/byun-poznanovic-glasby-paseman-log-concavity/GlasbyPasemanLogConcavity.lean) · [Python](results/byun-poznanovic-glasby-paseman-log-concavity/verify.py) |
| 20 | Extremal Graph Theory / Digraphs | [Wang–Tian, Conjecture 1 (Extremal `k`-Strongly Connected Digraphs)](results/wang-tian-k-strongly-connected-digraphs/) | [arXiv:2605.01269](https://arxiv.org/abs/2605.01269) (May 2026) | [aiXiv:2612.03497](https://aixiv.online/abs/2612.03497) | **Proved for `k ≤ 6`; Strictly Improved for All `k ≥ 7`** — five-line universal bidirectional reduction `ex(n, D_k) ≤ C(n, 2) + ex(n, H_k)`, explicit semicomplete family `D(n, k)` matching Conjecture 1 whenever `k - 1` divides `n`, self-contained proofs for `k = 1, 2`, exact resolution for `k ≤ 6` via Mader, and `11/6 → 19/12` improvement for all `k ≥ 7` via Bernshteyn–Kostochka | [Proof](results/wang-tian-k-strongly-connected-digraphs/proof.md) · [Audit](results/wang-tian-k-strongly-connected-digraphs/audit.md) · [PDF](results/wang-tian-k-strongly-connected-digraphs/paper.pdf) · [Lean 4](results/wang-tian-k-strongly-connected-digraphs/WangTianStronglyConnected.lean) · [Python](results/wang-tian-k-strongly-connected-digraphs/verify.py) |
| 21 | Partitions / Combinatorics | [Alanazi–Kalita–Mahanta–Saikia, Conjecture 10.3 (Fivefold Parity-Separated Partition Bound)](results/alanazi-parity-separated-fivefold/) | [arXiv:2611.38934](https://arxiv.org/abs/2611.38934) (Nov 2026) | [aiXiv:2612.03498](https://aixiv.online/abs/2612.03498) | **Proved Unconditionally (All Even `n = 2m ≥ 2`)** — elementary combinatorial proof of `q_eu^od(2m) > 5 q_od^eu(2m)` in Convention (A) via Remark 10.4 reduction, explicit injection `Ψ₁ : Q_od^eu(2m) ↪ P₂(m)` (disjoint `m₂`-intervals `[r²-r, r²+r-1]`), 3-copy injection `Γ : {0,1,2} × P₂(m) ↪ P(m-1)` for all `m ≥ 66` omitting `(m-17, 2, 2, 1¹²)`, and exact DP for `1 ≤ m ≤ 65` | [Proof](results/alanazi-parity-separated-fivefold/proof.md) · [Audit](results/alanazi-parity-separated-fivefold/audit.md) · [PDF](results/alanazi-parity-separated-fivefold/paper.pdf) · [Lean 4](results/alanazi-parity-separated-fivefold/AlanaziFivefoldBound.lean) · [Python](results/alanazi-parity-separated-fivefold/verify.py) |
| 22 | Graph Theory | [Masinan–Ataiy–Mehrabiun–Rahmani, Section 5 Open Problem (Vertex-Weighted Spider Burning)](results/masinan-vertex-weighted-spider-burning/) | [arXiv:2612.02839](https://arxiv.org/abs/2612.02839) (Dec 2026) | [aiXiv:2612.03515](https://aixiv.online/abs/2612.03515) | **Proved Unconditionally (Stronger Exact Capacity Bound)** — proves `b_w(T) ≤ min{B ≥ 1 : cap_W(B) ≥ n} ≤ ⌈√(n W)⌉` for every vertex-weighted spider `T` of order `n` and max weight `W = w_max`, via an elementary Single-Active-Layer Theorem (`h = 2q₀` unique active Young-diagram layer) and off-center shift for the unique `W = 1` exception | [Proof](results/masinan-vertex-weighted-spider-burning/proof.md) · [Audit](results/masinan-vertex-weighted-spider-burning/audit.md) · [PDF](results/masinan-vertex-weighted-spider-burning/paper.pdf) · [Lean 4](results/masinan-vertex-weighted-spider-burning/VertexWeightedSpiderBurning.lean) · [Python](results/masinan-vertex-weighted-spider-burning/verify.py) |
| 23 | Graph Theory | [Alghafri–Dossou-Olory, Conjecture 51 (Block Bound for Connected Induced Subgraphs)](results/alghafri-dossou-olory-connected-sets-block-bound/) | [arXiv:2612.00029](https://arxiv.org/abs/2612.00029) (Nov 2026) | [aiXiv:2612.03516](https://aixiv.online/abs/2612.03516) | **Proved Unconditionally (Stronger Pair-Hitting Generalization)** — proves `N(B)_{S; P} ≥ 1 + μ_{ℓ+q}(k − ℓ)` for every 2-connected `B` (`k ≥ 3`), nonempty `S` (`|S| = ℓ`), and `q` pair-hitting constraints `P` via cyclomatic-number ear induction (5 subcases); `q = 0` resolves Conjecture 51 | [Proof](results/alghafri-dossou-olory-connected-sets-block-bound/proof.md) · [Audit](results/alghafri-dossou-olory-connected-sets-block-bound/audit.md) · [PDF](results/alghafri-dossou-olory-connected-sets-block-bound/paper.pdf) · [Lean 4](results/alghafri-dossou-olory-connected-sets-block-bound/ConnectedSetsBlockBound.lean) · [Python](results/alghafri-dossou-olory-connected-sets-block-bound/verify.py) |
| 24 | Number Theory / Partitions | [Sarmah–Kalita, Conjecture 6.12 & Question 1 (`k = 3`, Missing Integers in Overpartitions)](results/sarmah-kalita-overpartition-missing-congruence/) | [arXiv:2612.14686](https://arxiv.org/abs/2612.14686) (Dec 2026) | [aiXiv:2612.03521](https://aixiv.online/abs/2612.03521) | **Proved Unconditionally** — proves `c(2^n) ≡ 0, 1, 2, 1 (mod 4)` for `n ≡ 0, 1, 2, 3 (mod 4)` (`n ≥ 2`) via a universal exact bijection `Φ : B_gt(M) ≃ A(M) ⊔ B_lt(M)` (`s_odd(n) ≡ 2 mod 4`) and a divisor-descent recurrence for `s_even(n) mod 4`, implying `M̄(2^{n+8}) ≡ M̄(2^n) (mod 32)` | [Proof](results/sarmah-kalita-overpartition-missing-congruence/proof.md) · [Audit](results/sarmah-kalita-overpartition-missing-congruence/audit.md) · [PDF](results/sarmah-kalita-overpartition-missing-congruence/paper.pdf) · [Lean 4](results/sarmah-kalita-overpartition-missing-congruence/OverpartitionMissingCongruence.lean) · [Python](results/sarmah-kalita-overpartition-missing-congruence/verify.py) |
| 25 | Number Theory / Partitions | [Andrews–El Bachraoui, Section 6, Remark 1 (Exact Least Period of `G_k(q)`)](results/andrews-el-bachraoui-exact-least-period/) | [arXiv:2612.08279](https://arxiv.org/abs/2612.08279) (Dec 2026) | [aiXiv:2612.03860](https://aixiv.online/abs/2612.03860) | **Proved Unconditionally (Exact Closed Form)** — proves `P_min(G_k) = 2·lcm({1} ∪ {d ≥ 3 odd : ⌊(2k-3)/d⌋ odd})` for all `k ≥ 2` via cyclotomic phase-switching at odd roots `ζ_d`, specialized finite `q`-Chu–Vandermonde (`N_0 = ω_1(-ζ^{-m})^m ≠ 0`), and `u_{a+1} = 1 + ((a+1)/(2a+1))u_a > 0`; explains `P_min(G_5) = 70` and non-monotonicity `P_min(G_9) = 12870 < 18018 = P_min(G_8)` | [Proof](results/andrews-el-bachraoui-exact-least-period/proof.md) · [Audit](results/andrews-el-bachraoui-exact-least-period/audit.md) · [PDF](results/andrews-el-bachraoui-exact-least-period/paper.pdf) · [Lean 4](results/andrews-el-bachraoui-exact-least-period/ExactLeastPeriod.lean) · [Python](results/andrews-el-bachraoui-exact-least-period/verify.py) |
| 26 | Polynomial Optimization / Real Algebra | [Baldi–Kočvara, Section 3.1, Problem 1 (Cuspidal Disk Moment–SOS Hierarchy)](results/baldi-kocvara-cusp-moment-sos/) | [arXiv:2612.07255](https://arxiv.org/abs/2612.07255) (Dec 2026) | [aiXiv:2612.04118](https://aixiv.online/abs/2612.04118) | **Proved Unconditionally (Exact Closed Form & Strong Duality)** — proves `f_ω = -1/((2ω-3)(2ω-1))` for all `ω ≥ 2` via integer Chebyshev SOS identity `(4m²-1)x + 1 = x³ P_m(x)² + (1-x) R_m(x)²` and matching `(m+1)`-atomic dual probability measure on `(1-x)R_m(x) = 0, y = 0` certified PSD by Lagrange interpolation & Cauchy–Schwarz | [Proof](results/baldi-kocvara-cusp-moment-sos/proof.md) · [Audit](results/baldi-kocvara-cusp-moment-sos/audit.md) · [PDF](results/baldi-kocvara-cusp-moment-sos/paper.pdf) · [Lean 4](results/baldi-kocvara-cusp-moment-sos/CuspMomentSOS.lean) · [Python](results/baldi-kocvara-cusp-moment-sos/verify.py) |

---

## Result Spotlights

### 1. Refutation of Conjecture 4.4 on Tree Remoteness (`arXiv:2611.27685`)

Allie, Du Preez, Hefty, and Mafunda conjectured that for every tree segment sequence D = (ℓ₁, …, ℓₖ), a remoteness-minimising D-tree is always either starlike (1 branch vertex) or a (Δ, 2)-D-tree (2 branch vertices). For the 14-segment sequence `D = (500, 100, 10⁵, 1⁷)` (`n = 658`), the continuous (Δ, 2) optimum `W_B* = 29.27` falls in the unreachable subset-sum gap `{28, 29}` of `{10⁵, 1⁷}`, forcing every (Δ, 2)-D-tree to max transmission ≥ **201,282**. Making both the length-100 and length-500 segments internal in the (8, 3)-D-tree `T*` bypasses the gap and attains **201,252**.

<p align="center">
  <img src="assets/counterexample_tree.svg" alt="Counterexample T* vs Best (Delta, 2)-D-tree" width="880" />
</p>

### 2. Proof of Conjecture 1.19 on Fibonacci Generalized Harmonic Means (`arXiv:2611.32519`)

Mandal and Mohan showed that `n^k / ∑_{i=1}^n F_i^{-k} ∈ ℕ` holds only for `n ∈ {1, 2}` (`k = 1`) and `n ∈ {1, 2, 3}` (`k = 2`), and conjectured that for every `k ≥ 3` only `n ∈ {1, 2}` work. Combining the 2-adic valuation (`ν₂(V_{n,k}) = k(h₂ + 3)`) with the 3-adic valuation (`ν₃(V_{n,k}) = k(h₃ + 1)`, where the two-maximizer case `R, 2R` never cancels modulo 3 because `L_{4·3^h} ≡ 1 (mod 3)`) yields `V_{n,k} ≥ (2^{h₂+3} · 3^{h₃+1})^k > (n²/6)^k ≥ n^k` for every `n ≥ 6`. The remaining cases `n = 4, 5` satisfy `U_{n,k} > n^k` directly, and `n = 3` reduces to `2^{k+1} + 1 = 3^a`, which is impossible for `k ≥ 3` modulo 16.

<p align="center">
  <img src="assets/fibonacci_valuations.svg" alt="Combined 2-adic and 3-adic Valuation Proof of Conjecture 1.19" width="880" />
</p>

### 3. Sharp Diagonal Composition Bounds for `d = 3` and `d = 5` (`arXiv:2611.11750`)

Huang, Liu, Lu, and Tang (Theorem 3.2) construct polynomial compositions of degree-`d` diagonal forms of size `[r, s, 2^(d-1)]` over `ℚ` for odd `d > 2` (`4` summands for `d = 3`, `16` for `d = 5`) and leave reducing the summand count open in Section 5. For `d = 3`, Ryley's 3-cube identity yields a rational composition of size `[r, s, 3]` over `ℚ(X, Y)`, refuting Becker's conjecture over `ℚ` already at `[2, 2, 3]`. For `d = 5`, a 6-term weighted multigrade identity `(T + a)^5 + (T + b)^5 + (2T + 2c)^5 + (-T - d)^5 + (-T - e)^5 + (-2T - 2f)^5 = C₁T` (`C₁ ≠ 0`) cuts the polynomial bound from `16` to `6`, refuting Becker's conjecture over `ℚ` for every `rs ≥ 7`.

<p align="center">
  <img src="assets/becker_bounds.svg" alt="Sharp Diagonal Composition Bounds for d=3 and d=5" width="880" />
</p>

### 4. Exact Slices & Matching Lower Bounds for Open Ramsey Conjectures (`arXiv:2611.08375`)

Kucheriya, Petr, and Yan resolved 12 of the 15 ordered and cyclic Ramsey conjectures of Bašić et al., leaving open Conjectures 4.13, 4.22, and 4.32 (and noting in Section 5 that no general matching lower bound constructions were known for Conjectures 4.13 and 4.22). We establish three infinite families covering all three conjectures: `R_cyc(NM_4, MP_ℓ) = ℓ + 1` for all `ℓ ≥ 3` (via boundary-cycle intersection), `R_ord(MC_k, AP_3) = R_ord(K_k, AP_3) = 2k - 1` for all `k ≥ 3` (via 1-degeneracy / greedy 2-coloring), and the matching lower bound `R_ord(K_k, AP_4) ≥ ⌈7k/2⌉ - 3` for all `k ≥ 2` (via consecutive blow-ups of an explicit 7-vertex `(K_3, AP_4)`-free template `G_7`).

<p align="center">
  <img src="assets/ramsey_bounds.svg" alt="Exact Slices and Matching Lower Bounds for Open Ramsey Conjectures" width="880" />
</p>

### 5. Sharp Two-Block Factorization Splitting for 0–1 Polynomials (`arXiv:2611.14596`)

Hasanbegović proved that a two-block 0–1 polynomial `f(x) = x^(n - d_w) w(x) + v(x)` is fair whenever `v` is fair and `n ≥ max(d_w + 2d_v, 2d_w)` (or `n ≥ d_v + d_w + max(d_v, d_w)` if either `v` or `w` is fair), and asked whether the degree bound can be improved and when a converse holds. We prove a general **Two-Block Factorization Splitting Theorem** over any linearly ordered commutative semiring: for every `n ≥ N*(d_v, d_w) = max(2d_v, 2d_w, d_v + d_w + min(d_v, d_w))`, every normalized nonnegative factorization `f = gh` splits cleanly across the gap into `v = g h_0` and `w = g h_1` with zero spillover. This strictly improves both bounds (saving up to 20% in degree), is **exactly sharp** (with explicit non-splitting 0–1 families at `n = N* - 1` in every regime), yields unconditional nonnegative irreducibility when `v` and `w` share no common nonnegative factor, and gives a converse lifting criterion whenever `w = v q` with `q ≥ 0`.

<p align="center">
  <img src="assets/polynomial_gap_bounds.svg" alt="Sharp Two-Block Factorization Splitting and Threshold Comparison" width="880" />
</p>

### 6. Unconditional Generalized Wilf's Conjecture for Symmetric-Graded `S_T^d` (`arXiv:2611.20086`)

Bhardwaj, Cisto, and Deshpande proved the generalized Wilf's conjecture `(e(S) - d) n(S) ≥ d g(S)` for graded semigroups `S_T^d` with `T = ⟨a, b⟩` only for `d = 2` (Theorem 5.5) and asymptotically for `d ≥ 3, a ≥ 3` and large `b` (Theorem 5.6). We prove a 4-line **Universal Gap-Nongap Shift Lemma**: for every numerical semigroup `T ⊊ ℕ`, the `i`-th gap and `i`-th non-gap satisfy `h_i ≤ s_i + 1`. For every symmetric `T` and every `d ≥ 1`, this yields the sharp ratio bound `g(S_T^d) ≤ d · n(S_T^d)` (equality iff `d = 1` or `T = ⟨2, 3⟩`). Combined with `e(S_T^d) ≥ C(d+1, 2) + C(d+2, 3) ≥ d^2 + d`, this proves Generalized and Extended Wilf's conjectures unconditionally for **all** `d ≥ 1` and **all** symmetric `T`.

<p align="center">
  <img src="assets/generalized_wilf_graded.svg" alt="Unconditional Generalized Wilf Conjecture for Symmetric-Graded Semigroups" width="880" />
</p>

### 7. Refutation & Exact Threshold for `[q+2, 3]` Self-Orthogonal MDS Codes (`arXiv:2611.30048`)

Shu Liu proved that no `[6, 3]` self-orthogonal MDS code exists over `GF(4)` and conjectured (Conjecture 1) that no `[q + 2, 3]` self-orthogonal MDS code exists for any even prime power `q ≥ 4`. We establish the exact threshold and its geometric mechanism: (1) no regular hyperoval (conic + nucleus) can support a self-orthogonal MDS code over any characteristic-2 field because `(G Gᵀ)_{2,2} + (G Gᵀ)_{1,3} = d₁² = 0`, which settles `q ∈ {4, 8}` by Segre's theorem; (2) at `q = 16` (the first field with an irregular hyperoval), the Lunelli–Sce hyperoval yields an explicit `[18, 3, 16]` self-orthogonal MDS code (`G₁₆ G₁₆ᵀ = 0`, all `816` minors nonzero, weight distribution `A₁₆ = 2295, A₁₇ = 0, A₁₈ = 1800`); and (3) for every odd `m ≥ 5` (`q = 32, 128, 512, ...`), the translation hyperoval `(t⁴, t, 1)` with closed-form weights `w_t = 1 + t⁻⁸ + t⁻²` (`Tr(w_t) = 1 ≠ 0`) produces an infinite family of `[2^m + 2, 3, 2^m]` self-orthogonal MDS codes.

<p align="center">
  <img src="assets/self_orthogonal_mds.svg" alt="Exact Threshold Dichotomy for Even-Characteristic [q+2, 3] Self-Orthogonal MDS Codes" width="880" />
</p>

### 8. Refutation of Question 9.1 on Normality of Pure Flag Completions (`arXiv:2611.08071`)

Benedetti and Menara proved (Proposition 3.5) that for `k ≤ 1`, normality of a pure `(d - 1)`-complex `Δ` together with `(G_k)` and purity of its flag completion `Δ̂` automatically implies normality of `Δ̂`, and asked in Question 9.1 whether the same holds for `k ≥ 2`. We answer Question 9.1 in the negative for **every `k ≥ 2`**: thickening a 13-vertex triangulated 2-disk `D²` containing `K₄` without triangles into a subdivided prism 3-ball `Δ₀ = D² × [0, 1]` (32 vertices, 81 tetrahedra, `χ = 1`) yields a pure normal 3-complex whose flag completion `Δ̂₀` is pure 3-dimensional (83 facets) with two isolated `K₄` facets `{0,1,2,3}` and `{13,14,15,16}` (3 dual components `[81, 1, 1]`). Taking the `(k - 2)`-fold cone `Δ_k = Δ₀ * ⟨c₁, …, c_{k-2}⟩` extends the counterexample to every `k ≥ 2` (`d = k + 2`).

<p align="center">
  <img src="assets/flag_completion_normality.svg" alt="Counterexample Delta_0 and Cone Lifting Refuting Question 9.1" width="880" />
</p>

### 9. Resolution of Calkin–Wilf Open Problem CW2 & Exact Maximal Order of `b_{ℓ²-2, ℓ}(n)` (`arXiv:2611.08109`)

In their 1998 preprint, Calkin and Wilf posed nine open problems on restricted `ℓ`-ary partition functions `b_{k,ℓ}(n)`; Michael Coons (`arXiv:2611.08109v1`, November 2026) resolved five of the eight remaining problems, leaving open **CW2** (*"Is `k = ℓ² - 1` the first time we get linear maximum growth?"*) and asking whether `liminf (log b_{k,ℓ}(n) / log n)` is strictly increasing in `k ≥ ℓ - 1`. Using an exact block-constancy collapse of `b_{ℓ²-2, ℓ}(ℓ q + r)` across `0 ≤ r ≤ ℓ - 2`, we prove that `max_{0 ≤ n < ℓ^{m+1}} b_{ℓ²-2, ℓ}(n) = A_ℓ(m)` where `A_ℓ(0) = 1`, `A_ℓ(1) = ℓ`, and `A_ℓ(m+2) = (ℓ - 1)(A_ℓ(m+1) + A_ℓ(m))`, attained exactly at alternating-digit indices `n_m = ℓ q_m` with `q_m = (ℓ - 1, ℓ - 2, …)_ℓ`. This yields the exact maximal order `log_ℓ((ℓ - 1 + √(ℓ² + 2ℓ - 3)) / 2) < 1` (resolving CW2 affirmatively for every `ℓ ≥ 2` and generalizing Coons–Tyler's Stern–Fibonacci theorem at `ℓ = 2`), while `b_{k,ℓ}(ℓ^m - 1) = 1` for all `ℓ - 1 ≤ k ≤ 2ℓ - 2` refutes strict monotonicity of the limit inferior for every base `ℓ ≥ 2`.

<p align="center">
  <img src="assets/calkin_wilf_max_growth.svg" alt="Calkin-Wilf CW2 exact maximal growth exponent and alternating-digit maximizers" width="880" />
</p>

### 10. Accumulation Points & Infinite Cantor–Bendixson Rank of the Group-Theoretical Gauss Function (`arXiv:2611.34371`)

For a finite group `G`, Fasolă and Tărnăuceanu defined `f(G) = (1/|G|) ∑_{H ≤ G} |Aut(H)|`. In Remark 3.4 of `arXiv:2611.34371v1` (November 2026), Tărnăuceanu asked to determine the accumulation points of `Im(f)` and to decide whether `Im(f)` is closed and discrete in `[1, ∞)`. We refute discreteness unconditionally by proving the exact closed-form evaluation `f(Z_{p^a} × Z_{p^b}) = L(p, b) - C(p, b)/p^{a+b}` for every prime `p` and all `a ≥ b ≥ 1`, where `L(p, b) = 1 + p(p^{2b} - 1)/(p + 1)` and `C(p, b) = p(p^{4b} - 1)/((p + 1)(p² + 1))`. Setting `p = 2, b = 1` gives `f(Z_{2^a} × Z_2) = 3 - 2^{-a} → 3` (also attained by the non-abelian modular `2`-groups `M_{2^{a+1}}`), so `3 ∈ Im(f)'`. Combining this closed form with coprime multiplicativity yields infinitely many integer and non-integer rational accumulation points (`(5/2) L(p, b) ∈ Im(f)'` for odd `p`) and proves `∏_{i=1}^r L(p_i, b_i) ∈ Im(f)^{(r)}` for every `r ≥ 1`, showing `rank_CB(Im(f)) ≥ ω`.

<p align="center">
  <img src="assets/gauss_group_accumulation.svg" alt="Group-Theoretical Gauss Function Accumulation Points and Infinite Cantor-Bendixson Rank" width="880" />
</p>

### 11. Universal Oscillation & Residue-Class Piecewise Polynomiality for Sumset Multiplicity Limits (`arXiv:2611.07303v2`)

In Proposition 5.7 and Question 4 of `arXiv:2611.07303v2` (November 2026), Awan, Miller, Nguyen, Senger, and Wong define `ν_q(s) = #{(x, A) ∈ X_{h+1,k} × C([q], k) : x · A = s}` (`k ≥ 3, h ≥ 2`) and ask whether `ν_q` can be determined explicitly, whether `lim_{q → ∞} q^{-(k-1)} ν_q(⌊σq⌋)` exists for every `σ ∈ (0, h+1)`, and whether the limit is piecewise polynomial. Writing `m = h + 1 ≥ 3`, positive-gap summation by parts yields the exact generating function and shows the top-gcd layer evaluates identically by Vandermonde's identity to `ν_q^{(m)}(s) = C(q-1, k-1)` when `m ∣ s` and `0` otherwise. Because `⌊σq⌋` hits and avoids multiples of `m` infinitely often for **every** `σ ∈ (0, m)`, the unconditional limit **never exists** (`limsup - liminf ≥ 1/(k-1)! > 0`). Conversely, along every fixed residue class (or fixed `g = gcd(⌊σq⌋, m)`), the limit **exists** and equals a continuous, symmetric **piecewise polynomial** `F_g(σ) = ∑_{d ∣ g} L_d(σ)` of degree `k - 1` given explicitly by Curry–Schoenberg B-splines (splitting into 2 branches for `m = 3` and 3 branches for composite `m = 4`).

<p align="center">
  <img src="assets/sumset_multiplicity_limit.svg" alt="Universal Oscillation Gap and Piecewise-Polynomial Residue Limits for Question 4" width="880" />
</p>

### 12. Purity, Irredundant Size Spectra & Hypercube Dimension in the Face Lattice of the Permutohedron (`arXiv:2611.25741v1`)

In Section 10.3 of `arXiv:2611.25741v1` (November 19, 2026), Giovanni Rossi poses eight open problems on the face lattice `L_n = OP_n ∪ {⊥}` of the permutohedron. We resolve **Open Problems 4, 5, and 8**: (1) **Problem 5 (Universal Purity):** we prove unconditionally that the independent-set complex `I(L)` is pure of dimension `rk(L) - 1` for **every** finite atomic graded lattice `L` (in particular, `I(L_n)` is pure of dimension `n - 1` for all `n ≥ 2`); (2) **Problem 4 (Irredundant Families):** we construct an explicit irredundant generating set of `x` of **every** size `k ∈ {2, ..., rk(x)}` for every `x ∈ L_n` with `rk(x) ≥ 2`, characterize all maximum-size (`rk(x) ≥ 3`) irredundant sets as the `s(x)` open neighborhoods `N_x(π)` in the face 1-skeleton, and prove `γ(L_3) = 3` and `γ(L_4) = 9 > 24/3 = 8`; and (3) **Problem 8 (Minimum Hypercube Dimension):** we prove the universal exponential lower bound `d_min(n) ≥ 2^n - n - 1` via `rank(M_n) = 2^n - n - 1`, construct an explicit 12-dimensional tetrahedral-cut isometric embedding of `(S_4, 2δ)` into `{0, 1}^{12}` strictly beating `2^4 - 2 = 14`, and prove `d_min(2) = 2, d_min(3) = 6, d_min(4) = 12` are exact.

<p align="center">
  <img src="assets/permutohedron_lattice.svg" alt="Resolution of Open Problems 4, 5, and 8 on the Face Lattice of the Permutohedron" width="880" />
</p>

### 13. Left Accumulation at `-2` & Sharp Dilworth-Number Multiplicity in Cograph Distance Spectra (`arXiv:2611.06981v1`)

In Open Problem 14.2 and Section 6 of `arXiv:2611.06981v1` (November 4, 2026), Manna, Mandal, and Tura ask whether connected cographs admit a distance-eigenvalue spectral gap `(-2 - ε, -2)` below `-2`, and ask for an explicit infinite family attaining Lou–Lin's Dilworth-number bound `m_G(λ) = ∇(G)` for `λ ≠ -1, -2` after observing that Lou–Lin's claimed family `K_1 ∨ (K_{s,...,s} ∪ E_{s²-s})` only achieves `k - 1`. We **refute Part (i)** by constructing `G_m = K_1 ∨ (H_m ∪ H_m)` (`H_m = K_1 ∨ (mK_2 ∪ K_1)`, `n = 4m + 5`), whose antisymmetric zero-sum lift gives an exact distance eigenvalue `λ_m = -2 - μ_m ∈ (-2 - 1/(2m+1), -2 - 1/(2m+2))` converging to `-2⁻`. For **Part (ii)**, we prove that `G_{k,s,r,t} = K_r ∨ (K_{s,...,s} ∪ E_t)` is a connected cograph with `∇(G) = k` and exact quotient determinant `det(Q_D - (s-2)I) = ks(s(s-1) - t(r - 2s + 2))` (plus rank-2 minor `kst > 0`). Thus `m_G(s-2) = ∇(G) = k` holds for every `k ≥ 1, s ≥ 2` and every divisor pair `t(r - 2s + 2) = s(s-1)` (repairing Lou–Lin at `r = 2s - 1, t = s(s-1)` and giving minimal-order `2k + 5`-vertex graphs `K_4 ∨ (K_{2,...,2} ∪ K_1)` for `λ = 0`), while `r = 1` gives `det = 2ks²(s-1)² > 0` and `m_G = k - 1` universally.

<p align="center">
  <img src="assets/cograph_distance_spectra.svg" alt="Distance Spectra of Connected Cographs: Left Accumulation at -2 and Sharp Dilworth-Number Multiplicity" width="880" />
</p>

### 14. Log-Concavity Failure for Pure `O`-Sequences in Every Codimension `r ≥ 3` (`arXiv:2210.09447v2` / *J. Commut. Algebra* 2024)

In *Log-concavity of level Hilbert functions and pure `O`-sequences* (`arXiv:2210.09447v2`, *J. Commut. Algebra* 16 (2024), 245–256), Fabrizio Zanello proved that Stanley's pure `O`-sequences are always log-concave for type `t = 1` (and codimension `r ≤ 2`), constructed non-log-concave examples only for `(r, t) = (3, 4)` and `r ≥ 4` with `2 ≤ t ≤ r + 1`, and asked in **Question 9(2)–(3)** whether log-concavity fails for every `r ≥ 3` and all large `t`, what the threshold `t_0(r)` is, and whether any gaps occur. We **prove Question 9(2) unconditionally** and **settle Question 9(3) with zero gaps for all `r ≥ 4` (`t_0(r) = 2`)** via a single unified monomial family `{F, G_0, ..., G_{t-2}}` (`K = d + r + 10`, `e = 3K`) adding the exact constant plateau `5·2^{r-4}(C(d+10, 2) - 20) > C(K+1, 2)` across three consecutive degrees, and settle **every `t ≥ 4` in codimension `r = 3`** via balanced 3-corner simplex unions (`a = C(d_1+2,2) + C(d_2+2,2) + C(d_3+2,2) > C(d_3+3,2)`), leaving only the two finite pairs `(3, 2)` and `(3, 3)` open across all of `ℕ²`.

<p align="center">
  <img src="assets/pure_o_sequences_log_concavity.svg" alt="Complete (r, t) Phase Diagram and Monomial Constructions for Pure O-Sequence Log-Concavity" width="880" />
</p>

### 15. Universal & Unbounded Refutation of Wei–Zhang–Zhao Conjecture 1.5 on `C_k`-Isolation (`arXiv:2310.17337` / *DMAA* 2026)

In *On the `C_4`-isolation number of a graph* (`arXiv:2310.17337v1`, *Discrete Mathematics, Algorithms and Applications*, July 2026; cited as open in Borg & Scicluna, *Discrete Appl. Math.* Dec 2026), Wei, Zhang, and Zhao proved `ι(G, C_4) ≤ (m + 1)/6` for connected `G ≇ C_4` and conjectured in **Conjecture 1.5** that `ι(G, C_k) ≤ (m + 1)/(k + 2)` holds for every `k ≥ 3` and every connected `G ≇ C_k` of size `m`. We **disprove Conjecture 1.5 universally for every `k ≥ 9`** via the subdivided `K_4` family `G(a, b, c)` (`a, b, c ≥ 3, a + b + c = k, m = 2k, ι = 2 > (2k+1)/(k+2)`), achieve **unbounded additive excess `(q + 2)/(k + 2) → +∞`** via `q` copies chained by paths of length `3`, and prove via a **Torus Comb Cycle Lemma** on `H_t = (C_{4t} □ C_{4t})_3` (`m_t = 96t², k_t = 24t² + 6t`) that `(m_t + 1)/(k_t + 2) < 4` uniformly while `ι(H_t, C_{k_t}) ≥ t + 1`, so the violation ratio exceeds `(t + 1)/4 → +∞` (with `3`-regular `GP(8, 2)` also refuting `k = 11` without degree-2 vertices).

<p align="center">
  <img src="assets/cycle_isolation_counterexamples.svg" alt="Universal and Unbounded Refutations of Wei-Zhang-Zhao Conjecture 1.5 on C_k-Isolation" width="880" />
</p>

### 16. Proof of Ashburn's Conjecture 15 on Lucas Minimality in the Kimberling Array (`arXiv:2610.05776v1`)

In *On three conjectures of Kimberling concerning the array `⌊k φ^n⌋`* (`arXiv:2610.05776v1`, October 5, 2026), Alex Ashburn proved that the odd Lucas numbers `L_{4v-5}` appear in exactly `v` rows `R_m = {⌊k φ^m⌋ : k ≥ 1}` for every `v ≥ 2` (OEIS A358359), verified numerically up to `N ≤ 10^8` that `L_{4v-5}` is minimal for `2 ≤ v ≤ 10`, and conjectured in **Conjecture 15** that `L_{4v-5}` is the least positive integer with `a(N) = v` for all `v ≥ 2`. We **prove Conjecture 15 unconditionally for all `v ≥ 2`** by establishing a stronger **Pairwise Intersection Theorem**: for all `1 ≤ i < j`, every `N ∈ R_i ∩ R_j` satisfies `N ≥ L_{2i+1}` (attained iff `i` is odd). The proof is completely elementary in `ℤ[√5]`: assuming `N < L_{2i+1}` forces `k_i φ^{-i} < φ` and `k_j φ^{-j} < φ^{-1}`, pinning `t = k_i L_i - k_j L_j ∈ {-2, -1, 0, 1, 2}` with `t ≡ u (mod 2)` where `t = 0, ±2` are ruled out by parity and `t = ±1` by Galois conjugation. Together with `R_m ∩ R_{m+1} = ∅`, any `N` with `a(N) ≥ v` has second-largest row `m_{v-1} ≥ 2v - 3`, giving `N ≥ L_{2m_{v-1}+1} ≥ L_{4v-5}`.

<p align="center">
  <img src="assets/kimberling_lucas_minimality.svg" alt="Galois-Norm Proof of Ashburn Conjecture 15 on Lucas Minimality in the Kimberling Array" width="880" />
</p>

### 17. Refutation of Suvagiya's Conjecture on Signed Circulants `C_n(1, 2)` (`arXiv:2607.18334v1`)

In *Signed circulants at the Ramanujan bound* (`arXiv:2607.18334v1`, July 19, 2026), Vaibhav Suvagiya proved that the twisted quadrilateral-unbalanced signings of `C_n(1, 2)` (even `n ≥ 10`) attain spectral radius `ρ_-(n) = 2√(cos²(π/n) + cos²(2π/n)) → 2√2 ≈ 2.82843`, verified exhaustively for `n ∈ {8, 10, 12, 14, 16, 18}` that `ρ_-(n)` is the global minimum, and conjectured this for all even `n`. We **disprove this conjecture for all `n = 8m ≥ 32`** via the anti-periodic period-8 signing `σ*` (step-1 edges `+1`, step-2 edges repeating `[+1, +1, -1, +1, -1, -1, +1, -1]`). Its exact `8 × 8` Bloch characteristic polynomial `P(λ², cos θ) = y⁴ - 16y³ + (80 - 4c)y² + (32c - 128)y + (38 - 26c + 4c²)` yields `ρ(A_{σ*}) = √(4 + √(10 + 2√5)) ≈ 2.79360 < 2.79452 ≈ ρ_-(32) ≤ ρ_-(8m)` with constant asymptotic gap `0.03482 > 0`. Remarkably, 25% of the quadrilaterals in `σ*` are balanced (4th moment `24 > 20`), refuting 4-cycle frustration minimality. An exact integer Fejér–Riesz + Gershgorin sum-of-squares certificate (`D = 3000`, min integer margin `1,508,000`) proves `1000‖A_{σ*} x‖² ≤ 7809‖x‖²` unconditionally in pure Lean 4 core.

<p align="center">
  <img src="assets/signed_circulant_counterexample.svg" alt="Period-8 Counterexample Refuting Suvagiya Signed Circulant Spectral Radius Conjecture" width="880" />
</p>

### 18. Proof of Notik's Conjecture on Chamber Uniqueness of Singer Golomb Rulers (`arXiv:2611.22656v1`)

In *Golomb rulers with real marks: the real and integer optima agree up to ten marks* (`arXiv:2611.22656v1`, November 17, 2026), Esther Notik partitions real `1`-separated Golomb rulers into polyhedral chambers by difference ordering, verifies via exact LP dual certificates for all prime powers `m ≤ 103` (`24,450` distinct rulers) that every Singer ruler cut at its largest cyclic gap is the unique shortest point of its own chamber, and conjectures this in Section 7 for all prime powers `m`. We **prove this conjecture unconditionally for all prime powers `m` and all coprime multipliers `t`**—and more generally for **every** cyclic `(q, n, 1)` planar difference set cut at its largest gap `G` and **every** gap-complete integer Golomb ruler. Cutting at `G` forces `G ∉ Δ(a)` (so every internal gap satisfies `g_t* ≤ G - 1`) and `{1, …, G - 1} ⊆ Δ(a)` (since `q - d > a_n`), whence induction along the tight prefix gives `x_{t+1} - x_t ≥ g_t*` for all `t` and telescopes to `x_n ≥ a_n` with equality iff `x = a`. Moreover, `y_r = #{t : g_t* ≥ r}` (`1 ≤ r ≤ g_int`) is a closed-form positive integer LP dual certificate (`∑ y_r A_r = (1, …, 1)`, `∑ y_r = L`, full rank `n - 1`) requiring no LP solver. Conversely, every non-largest-gap cut `g < G` breaks prefix completeness at `g ∉ Δ(a)`, illustrated at `m = 11` (`n = 12, q = 133`) where cutting at `g = 18 < 32` shrinks length `115 → 229/2 = 114.5` inside its chamber.

<p align="center">
  <img src="assets/singer_golomb_chambers.svg" alt="Proof of Notik Conjecture on Chamber Uniqueness of Singer Golomb Rulers" width="880" />
</p>

### 19. Proof of Byun–Poznanović Conjecture 1.1(a)–(b) for `ℓ = 2` and All `a > 0` (`arXiv:2604.14639v1`)

In *Unimodality and log-concavity of generalized Glasby-Paseman sequences* (`arXiv:2604.14639v1`, April 16, 2026), Seok Hyun Byun and Svetlana Poznanović introduce the two-parameter sequence `g_{m,ℓ,a}(r) = (∑_{i=0}^r C(m,i)^ℓ a^{ℓi}) / (∑_{i=0}^r C(r,i)^ℓ a^{ℓi})`, conjecture unimodality for all `m, ℓ ∈ ℤ₊, a ∈ ℝ₊` (Conjecture 1.1(a)) and log-concavity for all sufficiently large `m` (Conjecture 1.1(b)), and prove the conjecture only at the single point `(ℓ, a) = (2, 1)`. We **prove Conjecture 1.1(a)–(b) unconditionally for `ℓ = 2` and every `a ∈ ℝ₊` and every `m ≥ 1` (zero exceptions)**. Writing `x = a² > 0`, we derive the exact Legendre three-term recurrence `(r+1)D_2(r+1;x) = (2r+1)(1+x)D_2(r;x) - r(1-x)²D_2(r-1;x)` from a two-line binomial absorption identity and deduce the exact Legendre–Turán identity `r(r+1)T_r = (r²-1)(1-x)²T_{r-1} + D_{r-1}((1+x)D_r - (1-x)²D_{r-1})`. Combined with the Pascal growth bound `D_2(r;x) ≥ (1+x)D_2(r-1;x)`, this gives `T_r(x) > 0` for all `r ≥ 1, x > 0`; pairing with strict log-concavity of the weighted partial sums `N_ℓ(m,r;x)` proves strict log-concavity (hence unimodality) of `g_{m,2,a}`. Conversely, we prove that denominator log-convexity fails at `a = 1, r = 2` for every `ℓ ≥ 5` (`4^ℓ + 4·2^ℓ > 4·3^ℓ`) and `g_{3,ℓ,1}` fails log-concavity at `r = 2` for every `ℓ ≥ 8`, explaining the finite-`m` exceptions in Conjecture 1.1(b).

<p align="center">
  <img src="assets/glasby_paseman_log_concavity.svg" alt="Proof of Byun-Poznanovic Conjecture 1.1(a)-(b) for l = 2 and all a > 0" width="880" />
</p>

### 20. Resolution of Wang–Tian Conjecture 1 on Extremal `k`-Strongly Connected Digraphs (`arXiv:2605.01269`)

In *Extremal Problems for the Family of `k`-Strongly Connected Digraphs* (`arXiv:2605.01269`, May 2, 2026), Qinglin Wang and Yingzhi Tian prove `ex(n, D_k) ≤ C(n-k+1, 2) + (17/6)(k-1)(n-k+1)` for `n ≥ 3(k-1)` and conjecture (Conjecture 1) that `ex(n, D_k) = C(n, 2) + ((3k-4)/2)(n-k+1)` for sufficiently large `n`. We **prove Conjecture 1 for all `k ∈ {1, 2, 3, 4, 5, 6}`**, **strictly improve the upper bound for all `k ≥ 7`**, and **reduce Conjecture 1 unconditionally to Mader's 1979 Conjecture for every `k ≥ 2`**. For every `n`-vertex `D_k`-free simple digraph `D`, its undirected graph `G_<->(D)` of bidirectional pairs is `H_k`-free and satisfies `|A(D)| + m_0(D) = C(n, 2) + |E(G_<->(D))|`, giving `ex(n, D_k) ≤ C(n, 2) + ex(n, H_k)` in five lines. Matching this with an explicit semicomplete `D_k`-free family `D(n, k)` of exact arc count `C(n, 2) + ((3k-4)/2)(n-k+1) - r(k-1-r)/2` (where `r = (n-k+1) mod (k-1)`) yields self-contained proofs for `k = 1, 2`, the exact integer value `C(n, 2) + floor((5/2)(n-2))` for `k = 3` (`n ≥ 4`), exact resolution for `k ∈ {4, 5, 6}` whenever `(k-1) | n` and `n` is sufficiently large via Mader (1972, 1979), and the strict improvement `ex(n, D_k) ≤ C(n, 2) + (19/12)(k-1)(n-k+1)` for all `k ≥ 7` (`n ≥ (5/2)(k-1)`) via Bernshteyn–Kostochka (2015), cutting the excess coefficient from `11/6` to `19/12` (closing 67% of the gap to `3/2`).

<p align="center">
  <img src="assets/wang_tian_k_strongly_connected.svg" alt="Bidirectional Reduction and Extremal Digraph Structure for Wang-Tian Conjecture 1" width="880" />
</p>

### 21. Elementary Combinatorial Proof of Alanazi–Kalita–Mahanta–Saikia Conjecture 10.3 (`arXiv:2611.38934v1`)

In *Inequalities and Parity Biases involving Partitions with Parts Separated by Parity* (`arXiv:2611.38934v1`, November 28, 2026), Alanazi, Kalita, Mahanta, and Saikia study non-unitary partitions (all parts `≥ 2`) separated by parity and conjecture (Conjecture 10.3, first part) that in Convention (A), `q_eu^od(n) > 5 q_od^eu(n)` for every even `n = 2m ≥ 2`. We **prove this conjecture unconditionally for all `m ≥ 1`** by a completely elementary four-step combinatorial proof: (1) combining Theorem 1.7 and Remark 10.4 (`q_eu^od(2m) ≥ q_od^eu(2m) + p(m)`) reduces the claim to `4 q_od^eu(2m) < p(m)`; (2) an explicit injection `Ψ₁ : Q_od^eu(2m) ↪ P₂(m)` using pairwise disjoint `2`-multiplicity intervals `[r² - r, r² + r - 1]` (`r ≥ 3`) and `{3, 4, 5}` (`r = 2`) proves `q_od^eu(2m) ≤ p₂(m)` for all `m ≥ 1`; (3) a three-copy injection `Γ : {0, 1, 2} × P₂(m) ↪ P(m - 1)` for all `m ≥ 66` (11 main branches B1–B11 plus 8 small parametric families F1–F8, omitting `(m - 17, 2, 2, 1¹²)`) proves `3 p₂(m) < p(m - 1)` and hence `4 p₂(m) < p(m)`; and (4) exact dynamic programming settles `1 ≤ m ≤ 65` (with tightest ratio `6.00` at `n = 8`, growing to `62.36` at `n = 200`).

<p align="center">
  <img src="assets/alanazi_parity_separated_fivefold.svg" alt="Four-Step Combinatorial Proof of Alanazi-Kalita-Mahanta-Saikia Conjecture 10.3" width="880" />
</p>

### 22. Exact Capacity Bound for Vertex-Weighted Spider Burning (`arXiv:2612.02839v1`)

In *Vertex-Weighted Graph Burning: Bounds and Algorithms* (`arXiv:2612.02839v1`, December 1, 2026), Masinan, Ataiy, Mehrabiun, and Rahmani conjecture (Conjecture 3.3) that every connected vertex-weighted graph `G` of order `n` with maximum vertex weight `w_max` satisfies `b_w(G) ≤ ⌈√(n w_max)⌉`, prove it only for graphs with a Hamiltonian path, and pose spiders as an explicit open problem in Section 5. We **resolve the Section 5 open problem affirmatively for all spiders** by proving the strictly stronger **Exact Capacity Bound**: for every spider `T` of order `n ≥ 1` and every positive integer weight function `w` with `W = w_max`, `b_w(T) ≤ min{B ≥ 1 : cap_W(B) ≥ n} ≤ ⌈√(n W)⌉`, where `cap_W(B) = ∑_{r=0}^{B-1} (2⌊r/W⌋ + 1) = W q² + r(2q + 1) ≥ B²/W`. After reducing to uniform weight `W` and peeling legs of length `≥ 2R + 1`, we prove an elementary **Single-Active-Layer Theorem**: in the transposed Young diagram of remaining leg tails, at most one layer `h = 2(⌊d/W⌋ + 1)` can ever exceed its ball-capacity supply `u_h = M - W⌊h/2⌋`, bounding the total deficit `D ≤ M - t` unconditionally for all `W ≥ 2` and isolating the unique `W = 1` exception (`R` legs of length `R + 2`), which burns in `R + 1` rounds by shifting the first source one step off-center.

<p align="center">
  <img src="assets/vertex_weighted_spider_burning.svg" alt="Single-Active-Layer Proof of the Exact Capacity Bound for Vertex-Weighted Spider Burning" width="880" />
</p>

### 23. Unconditional Proof of Alghafri–Dossou-Olory Conjecture 51 (`arXiv:2612.00029v1`)

In *Graphs with a given number of cut vertices and the fewest connected induced subgraphs* (`arXiv:2612.00029v1`, November 22, 2026), Ahmed Alghafri and Audace A. V. Dossou-Olory conjecture (Conjecture 51 / Open Problem (3)) that every 2-connected graph `B` of order `k ≥ 3` and every nonempty subset `S ⊆ V(B)` of size `ℓ` satisfy `N(B)_S ≥ 1 + μ_ℓ(k - ℓ)`, where `N(B)_S` counts connected vertex subsets containing `S` and `μ_ℓ(m)` is the minimum sum of `ℓ` triangular numbers summing to `m`. Previously verified only for `ℓ ≥ k/2`, `S` on a common cycle, or `k ≤ 9`, we **prove Conjecture 51 unconditionally for all `k ≥ 3` and all `S`** by establishing a strictly stronger, self-closing **Pair-Hitting Generalization (Theorem 51+)**: for any multiset `P = {P_1, …, P_q}` of `2`-element subsets of `V(B)`, the count `N(B)_{S; P}` of connected vertex subsets containing `S` and intersecting every `P_i` satisfies `N(B)_{S; P} ≥ 1 + μ_{ℓ+q}(k - ℓ)`. Inducting on the cyclomatic number `β(B) = |E(B)| - |V(B)| + 1` via Whitney ear decomposition, each ear removal closes cleanly in five algebraic subcases by encoding ear-endpoint connectivity as a single pair-hitting constraint `{x, y}`; setting `q = 0` yields Conjecture 51.

<p align="center">
  <img src="assets/connected_sets_block_bound.svg" alt="Pair-Hitting Ear-Induction Proof of Alghafri-Dossou-Olory Conjecture 51" width="880" />
</p>

### 24. Unconditional Proof of Sarmah–Kalita Conjecture 6.12 & Modulo 32 Periodicity (`arXiv:2612.14686v1`)

In *Higher 2-adic Congruences for the parity bias of missing integers in overpartitions* (`arXiv:2612.14686v1`, December 9, 2026), Bipul Kumar Sarmah and Gitartha Kalita establish a modulo 32 expansion for the parity bias `M̄(n)` of missing integers in overpartitions (`∑ M̄(n) q^n = (-3q; q)_∞ / (-q; q)_∞`), verify computationally up to `n ≤ 30` that `c(2^n) = ∑_{1 ≤ k < 2^{n/2}} (-1)^k d(2^n - k^2)` is periodic of period 4 modulo 4, and conjecture (Conjecture 6.12) that `c(2^n) ≡ 0, 1, 2, 1 (mod 4)` for `n ≡ 0, 1, 2, 3 (mod 4)` (`n ≥ 2`). We **prove Conjecture 6.12 unconditionally for every `n ≥ 2`** by splitting `c(2^n) = s_even(n) - s_odd(n)` and establishing two completely elementary results: (1) an explicit piecewise bijection `Φ : B_gt(M) ≃ A(M) ⊔ B_lt(M)` (whose second branch is a self-inverse involution) yielding the exact universal integer identity `S_odd(M) = 1_{M=s²}·s + |B_eq(M)| + 2|B_gt(M)|` for **all** `M ≥ 1`, which forces `s_odd(n) ≡ 2 (mod 4)` for every `n ≥ 2`; and (2) combining `d(4m) = d(m) + 2 d(odd(m))` with infinite descent for `j² + y² = 2^m` and `j² + 2y² = 2^m` to obtain `s_even(n) ≡ s_even(n-2) + s_odd(n-2) + 2·1_{n odd} (mod 4)`. As an immediate corollary, this resolves Question 1 for `k = 3`: `M̄(2^{n+8}) ≡ M̄(2^n) (mod 32)` for all `n ≥ 2`.

<p align="center">
  <img src="assets/overpartition_missing_congruence.svg" alt="Bijective Proof of Sarmah-Kalita Conjecture 6.12 and Modulo 32 Periodicity" width="880" />
</p>

### 25. Exact Least Period of the Andrews–El Bachraoui Two-Color Partition Function `G_k(q)` (`arXiv:2612.08279v1`)

In *Periodicity of two-color partitions and their limits* (`arXiv:2612.08279v1`, December 4, 2026), George E. Andrews and Mohamed El Bachraoui prove (Theorem 2) that the two-color partition generating function `G_k(q) = q S_k(q²)` (`S_2(x) = 1/(1-x)`, `(1 - x^{2k-1}) S_{k+1}(x) = (1 - x^{k-1}) S_k(x) + x^{k-1}`) is purely periodic with period `2 N_k = 2 lcm(1, 3, …, 2k - 3)`, note in **Section 6, Remark 1** that `G_5(q)` has smaller period `70 < 210 = 2 N_5`, and leave the least-period problem open. We **resolve Remark 1 unconditionally for every `k ≥ 2`** by proving the exact closed-form least period `P_min(G_k) = 2 · lcm({1} ∪ {d ≥ 3 odd : ⌊(2k - 3)/d⌋ is odd})`, which divides every positive period of `G_k(q)`. Writing `S_k(x) = P_k(x)/Q_k(x)`, at every primitive odd `d`-th root of unity `ζ` (`d = 2m + 1 ≥ 3`) the recurrence drives an alternating phase-switching cycle: in the even phase `⌊(2k-3)/d⌋ = 2a`, `v_ζ(Q_k) = a ≤ v_ζ(P_k)` (pole cleared), whereas in the odd phase `⌊(2k-3)/d⌋ = 2a + 1`, `v_ζ(Q_k) = a + 1` and `v_ζ(P_k) = a` (simple pole with residue proportional to `u_a N_0(ζ) ≠ 0`), where `N_0(ζ) = ω_1(ζ)(-ζ^{-m})^m ≠ 0` via a specialized finite `q`-Chu–Vandermonde identity and `u_0 = 1, u_{a+1} = 1 + ((a+1)/(2a+1)) u_a > 0` via `ω_1 ω_2 = 1`. In particular, `P_min(G_k)` is non-monotonic (`P_min(G_9) = 12,870 < 18,018 = P_min(G_8)` as `d = 7` clears).

<p align="center">
  <img src="assets/andrews_el_bachraoui_exact_least_period.svg" alt="Cyclotomic Phase-Switching Proof of the Exact Least Period of G_k(q)" width="880" />
</p>

### 26. Exact Moment–SOS Relaxation Values for the Cuspidal Disk Problem (`arXiv:2612.07255v1`)

In *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming* (`arXiv:2612.07255v1`, December 4, 2026), Lorenzo Baldi and Michal Kočvara study the Putinar–Lasserre moment–SOS hierarchy for `min x` over the cuspidal disk `{x³ - y² ≥ 0, 1 - x² - y² ≥ 0}` (Section 3.1, Problem 1) and conjecture from high-precision SDP computations that `f_ω = -1/((2ω - 3)(2ω - 1))` for all `ω ≥ 2`. We **prove this conjecture unconditionally with strong duality for every `ω ≥ 2`**. Setting `m = ω - 1 ≥ 1`, Chebyshev-type integer polynomials `C_k, S_k ∈ ℤ[x]` satisfy exact Pell and cross identities yielding integer polynomials `R_m, P_m ∈ ℤ[x]` (`deg R_m ≤ m, deg P_m ≤ m - 1`) with `(4m² - 1)x + 1 = x³ P_m(x)² + (1 - x) R_m(x)²`, which lifts to an explicit order-`ω` Putinar SOS certificate. Conversely, strict argument monotonicity of `Φ_m(θ) = cos θ R_m(sin² θ) + i sin³ θ P_m(sin² θ)` on `(0, π/2]` plus `R_m(0) = 1 > 0 > R_m(-1)` yields `m + 1` simple roots `r_0 ∈ (-1, 0) < r_1 < … < r_m = 1` of `(1 - x) R_m(x)` supporting a positive discrete probability measure on `[-1, 1] × {0}` whose moment and localizing matrices are PSD by Lagrange interpolation and Cauchy–Schwarz and which achieves `L(x) = -1/(4m² - 1)`.

<p align="center">
  <img src="assets/baldi_kocvara_cusp_moment_sos.svg" alt="Cuspidal Disk Moment-SOS Hierarchy: Exact Optimal Value and Dual Support" width="880" />
</p>

---

## Repository Structure

```text
conjectures/
├── .github/workflows/verify.yml   # Automated CI: Python verifiers + Lean 4 kernel & axiom audit
├── assets/                        # Diagrams and visual summaries
├── lean-toolchain                 # Pinned Lean 4 toolchain (leanprover/lean4:v4.36.0)
├── results/
│   └── <slug>/                        # 26 self-contained results (one per conjecture)
│       ├── README.md                  # Problem summary, proof overview & diagram
│       ├── proof.md                   # Complete human-readable mathematical proof
│       ├── audit.md                   # Statement fidelity, Lean axiom & Python audit
│       ├── *.lean                     # Pure Lean 4 core formalization (zero sorry)
│       ├── verify.py                  # Standalone zero-dependency Python verifier
│       ├── paper.tex                  # LaTeX manuscript source
│       └── paper.pdf                  # Compiled PDF manuscript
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
