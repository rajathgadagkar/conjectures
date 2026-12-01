# Result #13 — Distance Eigenvalues of Connected Cographs: Left Accumulation at $-2$ and Sharp Dilworth-Number Multiplicity

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Source Preprint:** Pallabi Manna, Santanu Mandal, and Fernando C. Tura, *The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*, [arXiv:2611.06981v1](https://arxiv.org/abs/2611.06981) (`math.HO`, November 4, 2026) — **Open Problem 14.2** & **Section 6**.

![Distance Spectra of Connected Cographs](../../assets/cograph_distance_spectra.svg)

## Summary of Results

1. **Open Problem 14.2(i) — Refuted (No Spectral Gap Below $-2$):**  
   For every $m \ge 1$, the connected cograph $G_m = K_1 \vee (H_m \cup H_m)$ on $4m + 5$ vertices, where $H_m = K_1 \vee (mK_2 \cup K_1)$, has an exact distance eigenvalue $\lambda_m = -2 - \mu_m$, where $\mu_m$ is the unique root of $p_m(\mu) = \mu^3 - \mu^2 - (2m + 1)\mu + 1$ in $\left(\frac{1}{2m+2}, \frac{1}{2m+1}\right)$. Hence

   $$-2 - \frac{1}{2m+1} < \lambda_m < -2 - \frac{1}{2m+2} < -2 \qquad (\forall m \ge 1),$$

   proving that $-2$ is a left accumulation point of connected cograph distance eigenvalues and that no $\varepsilon > 0$ avoids $(-2 - \varepsilon, -2)$.

2. **Open Problem 14.2(ii) — Sharpness Resolved & Lou–Lin Diagnosis:**  
   For every $k \ge 1$, $s \ge 2$, and positive integers $(r, t)$ satisfying the exact Diophantine equation

   $$t(r - 2s + 2) = s(s - 1),$$

   the connected cograph $G_{k,s,r,t} = K_r \vee (K_{s,\dots,s} \cup E_t)$ on $r + ks + t$ vertices has exact Dilworth number $\nabla(G_{k,s,r,t}) = k$ and exact distance eigenvalue multiplicity $m_{G_{k,s,r,t}}(s - 2) = k$ (for $\lambda = s - 2 \ge 0$, hence $\lambda \notin \{-1, -2\}$).
   - Setting $r = 2s - 1, t = s(s - 1)$ repairs Lou–Lin's defective $r = 1$ family, for which we prove $\det(Q_D - (s - 2)I) = 2ks^2(s - 1)^2 > 0$ and thus $m_G(s - 2) = k - 1 < k$ for all $k \ge 2, s \ge 2$.
   - Setting $s = 2, r = 4, t = 1$ (or $r = 3, t = 2$) yields minimal-order families on $2k + 5$ vertices attaining $m_G(0) = \nabla(G) = k$ for every $k \ge 1$.
   - *(Note: A full structural classification of all connected cographs attaining $m_G(\lambda) = \nabla(G)$ remains open.)*

## Files

- [`proof.md`](proof.md) — Complete self-contained mathematical proof
- [`audit.md`](audit.md) — Statement fidelity audit, Lean 4 axiom report, and Python check log
- [`CographDistanceSpectra.lean`](CographDistanceSpectra.lean) — Pure Lean 4 core formalization (zero Mathlib, zero `sorry`, zero `native_decide`)
- [`verify.py`](verify.py) — Standalone Python 3.9+ stdlib-only verifier
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf) — Typeset LaTeX note and compiled PDF

## Verification

```bash
python3 results/manna-cograph-distance-spectra/verify.py
lean results/manna-cograph-distance-spectra/CographDistanceSpectra.lean
```
