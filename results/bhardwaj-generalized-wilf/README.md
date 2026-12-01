# Unconditional Generalized Wilf's Conjecture for All Symmetric-Graded $S_T^d$ (`arXiv:2611.20086v1`)

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Target Paper:** Om Prakash Bhardwaj, Carmelo Cisto, and Priyavrat Deshpande, *Structure of gaps and generalized Wilf's conjecture*, [arXiv:2611.20086v1](https://arxiv.org/abs/2611.20086) (Nov 15, 2026), Section 5.1 (Theorems 5.5 & 5.6).  
**Domain:** Semigroups / Commutative Algebra  
**Status:** Proved unconditionally for **all** $d \ge 1$ and **all** symmetric numerical semigroups $T \subsetneq \mathbb{N}$ (removing every dimension, multiplicity, and asymptotic restriction of Theorems 5.5 & 5.6; formally verified in pure Lean 4 core).

![Unconditional Generalized Wilf's Conjecture for Symmetric-Graded Semigroups](../../assets/generalized_wilf_graded.svg)

---

## 1. Problem Statement & Prior Bounds

For a proper numerical semigroup $T \subsetneq \mathbb{N}$ with Frobenius number $F(T) = \max(\mathbb{N} \setminus T)$ and gap set $\mathcal{H}(T) = \mathbb{N} \setminus T$, the **$T$-graded generalized numerical semigroup** in $\mathbb{N}^d$ is

$$
S_T^d := \bigl\{ \mathbf{x} = (x_1, \dots, x_d) \in \mathbb{N}^d \mid x_1 + \dots + x_d \in T \bigr\}.
$$

Its invariants are:
- **Genus:** $g(S_T^d) = \sum_{h \in \mathcal{H}(T)} \binom{h + d - 1}{d - 1}$
- **Non-gaps below gaps:** $n(S_T^d) = \sum_{s \in T \cap [0, F(T)]} \binom{s + d - 1}{d - 1}$
- **Embedding dimension:** $e(S_T^d) = \sum_{a \in \operatorname{Msg}(T)} \binom{a + d - 1}{d - 1}$

The **Generalized Wilf's Conjecture** (Cisto et al., 2020; Conjecture 5.1 of `arXiv:2611.20086v1`) states that

$$
\bigl(e(S_T^d) - d\bigr)\, n(S_T^d) \;\ge\; d\, g(S_T^d).
$$

In Section 5.1 of `arXiv:2611.20086v1`, Bhardwaj, Cisto, and Deshpande proved this for two-generated $T = \langle a, b \rangle$ in two restricted regimes:
- **Theorem 5.5:** $d = 2$ only (via exact closed-form cubic polynomial analysis in $a, b$).
- **Theorem 5.6:** $d \ge 3$ only under $a \ge 3$ and the exponential asymptotic threshold $\binom{b + d - 1}{d - 1} \ge d\bigl(2^{d - 2}(a - 1)(b - 1) + 1\bigr)$ (which excludes $a = 2$ and all small/medium $b$).

---

## 2. Main Results

We completely eliminate all restrictions on $d$, $a$, $b$, and the embedding dimension of $T$, proving Generalized Wilf's Conjecture (and hence Extended Wilf's Conjecture, Conjecture 5.2) for **every** symmetric numerical semigroup $T \subsetneq \mathbb{N}$ and **every** dimension $d \ge 1$:

### Theorem 1 (Universal Gap-Nongap Shift Lemma)
For **any** proper numerical semigroup $T \subsetneq \mathbb{N}$ (symmetric or not), write $T \cap [0, F(T)] = \{s_1 < s_2 < \dots < s_n\}$ and $\mathcal{H}(T) = \{h_1 < h_2 < \dots < h_g\}$. Then for every $1 \le i \le n$,

$$
h_i \;\le\; s_i + 1.
$$

### Theorem 2 (Sharp Binomial Ratio Bound)
For **every** symmetric numerical semigroup $T \subsetneq \mathbb{N}$ and **every** dimension $d \ge 1$,

$$
g(S_T^d) \;\le\; d \cdot n(S_T^d),
$$

with equality if and only if $d = 1$ or $T = \langle 2, 3 \rangle$.

### Theorem 3 (Unconditional Generalized Wilf for All Symmetric-Graded $S_T^d$)
For **every** symmetric numerical semigroup $T \subsetneq \mathbb{N}$ and **every** dimension $d \ge 1$,

$$
\bigl(e(S_T^d) - d\bigr)\, n(S_T^d) \;\ge\; d^2\, n(S_T^d) \;\ge\; d\, g(S_T^d).
$$

In particular, $S_{\langle a, b \rangle}^d$ satisfies both the Generalized and Extended Wilf's conjectures for **all** $d \ge 1$ and **all** coprime $2 \le a < b$.

---

## 3. Proof Architecture

1. **Pairing Involution (`gap_nongap_count_le`):** For any gap $h \in \mathcal{H}(T)$, the involution $x \mapsto h - x$ maps $T \cap [0, h]$ injectively into $\mathcal{H}(T) \cap [0, h]$ (since $x, h - x \in T \implies h = x + (h - x) \in T$, contradiction). Hence $|T \cap [0, h]| \le |\mathcal{H}(T) \cap [0, h]|$ for every gap $h$.
2. **Shift Lemma (`universal_shift_lemma`):** Suppose for contradiction that $h_i \ge s_i + 2$. Then $i \le |T \cap [0, h_i - 1]| \le |T \cap [0, h_i]| \le |\mathcal{H}(T) \cap [0, h_i]| = i$, forcing $T \cap [0, h_i] = \{s_1, \dots, s_i\} \subseteq [0, h_i - 2]$. Hence $h_i - 1 \notin T$ is also a gap with $|\mathcal{H}(T) \cap [0, h_i - 1]| = i - 1$. Applying Step 1 to $h_i - 1$ gives $|T \cap [0, h_i - 1]| \le i - 1$, contradicting $|T \cap [0, h_i - 1]| = i$.
3. **Binomial Ratio Bound (`symmetric_binomial_ratio_bound`):** For symmetric $T$, $n = g$. Combining $h_i \le s_i + 1$ with $(m + 1)\binom{m + d}{d - 1} = (m + d)\binom{m + d - 1}{d - 1} \le d(m + 1)\binom{m + d - 1}{d - 1}$ gives $\binom{h_i + d - 1}{d - 1} \le d\binom{s_i + d - 1}{d - 1}$ term by term; summing over $i = 1, \dots, g$ yields $g(S_T^d) \le d\, n(S_T^d)$.
4. **Embedding Dimension Closure (`generalized_wilf_symmetric_graded`):** Every proper numerical semigroup $T \subsetneq \mathbb{N}$ has at least two minimal generators $2 \le a_1 < a_2$ (so $a_1 \ge 2, a_2 \ge 3$), giving $e(S_T^d) \ge \binom{d + 1}{2} + \binom{d + 2}{3} = \frac{d(d+1)(d+5)}{6} \ge d^2 + d$ for all $d \ge 1$. Thus $(e(S_T^d) - d)\, n(S_T^d) \ge d^2\, n(S_T^d) \ge d\, g(S_T^d)$.

---

## 4. Verification

### Pure Lean 4 Core (`GeneralizedWilfGraded.lean`)
Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only (`propext`, `Quot.sound` — does not even require `Classical.choice`!):
```bash
lean GeneralizedWilfGraded.lean
```
Key machine-checked theorems:
- `universal_shift_lemma` (Theorem 1)
- `symmetric_binomial_ratio_bound` (Theorem 2)
- `embedding_dim_lower_bound`
- `generalized_wilf_symmetric_graded` (Theorem 3)

### Independent Python 3 Verifier (`verify.py`)
```bash
python3 verify.py
```
Verifies the Shift Lemma on 494 two-generated semigroups $T = \langle a, b \rangle$, enumerates **all 66** symmetric numerical semigroups with $F(T) \le 19$ across $d = 1, \dots, 10$, and checks **547** $(d, a, b)$ instances outside Theorem 5.6 of `arXiv:2611.20086v1`.
