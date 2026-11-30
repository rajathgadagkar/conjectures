# Refutation of Question 9.1: Normality of Flag Completions Fails for Every `k ≥ 2`

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Target Paper:** Bruno Benedetti & Giuliamaria Menara, *Diameter bounds for complexes that are close to flag or close to normal*, [arXiv:2611.08071v1](https://arxiv.org/abs/2611.08071) (Nov 5, 2026)  
**Target Statement:** **Question 9.1** — *"In Main Theorem A with $k \ge 2$, does normality of $\widehat{\Delta}$ follow from normality of $\Delta$ together with $(G_k)$ and purity of $\widehat{\Delta}$? (For $k \le 1$ it does, by Proposition 3.5.)"*  
**Status:** **ANSWERED IN THE NEGATIVE FOR EVERY $k \ge 2$** (with $d = k + 2$)

![Counterexample Delta_0 and cone lifting refuting Question 9.1 of arXiv:2611.08071v1](../../assets/flag_completion_normality.svg)

---

## Summary of Results

Benedetti and Menara proved (Proposition 3.5) that for $k \le 1$, any pure normal $(d-1)$-complex $\Delta$ satisfying $(G_k)$ whose flag completion $\widehat{\Delta}$ is pure $(d-1)$-dimensional automatically has a **normal** flag completion $\widehat{\Delta}$. We show that this breaks down immediately at $k = 2$ (and for every $k \ge 2$):

| Parameter | Complex $\Delta_k$ | Properties of $\Delta_k$ | Flag Completion $\widehat{\Delta_k}$ | Dual Graph $G(\widehat{\Delta_k})$ |
| :--- | :--- | :--- | :--- | :--- |
| **$k = 2, d = 4$** | $\Delta_0 = D^2 \times [0,1]$ ($32$ vertices, $81$ facets) | Pure $3$-dim, **normal** (triangulated $3$-ball, $\chi = 1$), $(G_2)$ | **Pure $3$-dim** ($83$ facets = $81$ of $\Delta_0$ + $\{0,1,2,3\}$, $\{13,14,15,16\}$) | **Disconnected** ($3$ components: $81, 1, 1$) |
| **All $k \ge 2, d = k+2$** | $\Delta_k = \Delta_0 * \langle c_1, \dots, c_{k-2} \rangle$ | Pure $(k+1)$-dim, **normal**, satisfies $(G_k)$ | **Pure $(k+1)$-dim** ($83$ facets) | **Disconnected** ($3$ components: $81, 1, 1$) |

---

## Construction & Proof Overview

1. **Base $2$-Disk $D^2$ ($13$ vertices, $21$ triangles):** Take the $3$ bounded faces $(0,1,2)$, $(0,1,3)$, $(0,2,3)$ of a planar $K_4$ on $\{0,1,2,3\}$. Inside each face $(a,b,c)$, place an internal triangle $(u,v,w)$ and triangulate the annulus with $7$ triangles so all $6$ edges of $K_4$ are present, none of the $4$ triangles of $K_4$ is present, and every internal vertex in $\{4,\dots,12\}$ is adjacent to at most $2$ vertices of $\{0,1,2,3\}$.
2. **Subdivided Prism $3$-Ball $\Delta_0 = D^2 \times [0,1]$ ($32$ vertices, $81$ facets):** Thicken $D^2$ to $D^2 \times [0,1]$ with bottom vertices $0..12$, top vertices $13..25$, and $6$ midpoint vertices $26..31$ inserted into the six vertical squares over the $K_4$ edges. Cone each of the $9$ $K_4$-edge prisms from $r' = r + 13$ into $5$ tetrahedra, and triangulate the remaining $12$ prisms with the standard $3$-tetrahedron staircase.
3. **Why $\widehat{\Delta_0}$ is pure yet disconnected:**
   - The $1$-skeleton of $\Delta_0$ has **no $5$-clique**, and **every triangle extends to a $4$-clique**, so $\widehat{\Delta_0}$ is pure $3$-dimensional ($83$ maximal cliques).
   - Every vertex $v \notin \{0,1,2,3\}$ is adjacent to **at most $2$** vertices of $\{0,1,2,3\}$, so no other $4$-clique can share a $3$-vertex ridge with $\{0,1,2,3\}$. Thus $\{0,1,2,3\}$ (and symmetrically $\{13,14,15,16\}$) is an **isolated facet** in $G(\widehat{\Delta_0})$.
4. **All $k \ge 2$ via Cone Lifting:** Taking the $(k-2)$-fold cone $\Delta_k = \Delta_0 * \langle c_1, \dots, c_{k-2} \rangle$ preserves purity and normality of $\Delta_k$, preserves purity of $\widehat{\Delta_k} = \widehat{\Delta_0} * \langle c_1, \dots, c_{k-2} \rangle$, satisfies $(G_k)$ ($d = k + 2$), and preserves the isolated facet $\{0,1,2,3, c_1, \dots, c_{k-2}\}$ in $G(\widehat{\Delta_k})$.

---

## Verification

| File | Description | Verification Command |
| :--- | :--- | :--- |
| `FlagCompletionNormality.lean` | Pure Lean 4 core formalization: spanning-tree normality certificates for $\emptyset$, all $32$ vertices, and all $139$ edges; no-$K_5$ and triangle-extension purity proof; isolated $K_4$ proof; and cone lifting for all $k \ge 2$ | `lean results/benedetti-flag-completion/FlagCompletionNormality.lean` |
| `verify.py` | Zero-dependency Python 3.9+ verifier checking $f$-vector, exhaustive normality of $\Delta_0$, Bron–Kerbosch purity and $3$-component dual graph of $\widehat{\Delta_0}$, and cone lifting for $k = 3, 4$ | `python3 results/benedetti-flag-completion/verify.py` |
| `paper.tex` | Self-contained LaTeX manuscript | `pdflatex results/benedetti-flag-completion/paper.tex` |
