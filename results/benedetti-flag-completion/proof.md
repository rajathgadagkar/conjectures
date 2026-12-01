# Proof: Negative Answer to Question 9.1 on Normality of Pure Flag Completions for All $k \ge 2$

**Author:** Rajath Gadagkar (`rajathgadagkar@gmail.com`)  
**Target Preprint:** Bruno Benedetti and Giuliamaria Menara, *Diameter bounds for complexes that are close to flag or close to normal*, [arXiv:2611.08071v1](https://arxiv.org/abs/2611.08071) (November 5, 2026)  
**Target Statement:** Question 9.1 — *In Main Theorem A with $k \ge 2$, does normality of $\widehat{\Delta}$ follow from normality of $\Delta$ together with $(G_k)$ and purity of $\widehat{\Delta}$? (For $k \le 1$ it does, by Proposition 3.5.)*  
**Outcome:** **Answered in the negative for every $k \ge 2$** (with $d = k + 2$).

---

## 1. Base Counterexample $\Delta_0$ ($k = 2, d = 4$)

We construct a pure normal $3$-dimensional simplicial complex $\Delta_0$ on $32$ vertices ($81$ tetrahedra, triangulated $3$-ball $D^2 \times [0, 1]$ with $\chi(\Delta_0) = 1$) whose flag completion $\widehat{\Delta_0}$ is pure $3$-dimensional ($83$ facets) yet disconnected in its dual graph $G(\widehat{\Delta_0})$.

### Step 1: $13$-Vertex Triangulated $2$-Disk $D^2$
Take the three bounded triangular faces $(0, 1, 2)$, $(0, 1, 3)$, and $(0, 2, 3)$ of a planar $K_4$ on $\{0, 1, 2, 3\}$. Inside each face $(a, b, c)$, insert an internal triangle $(u, v, w)$ (using $(4, 5, 6)$, $(7, 8, 9)$, $(10, 11, 12)$ respectively) and triangulate the annulus into $7$ triangles:

$$
(a, b, u),\ (b, c, v),\ (c, a, w),\ (a, u, w),\ (b, u, v),\ (c, v, w),\ (u, v, w).
$$

This $2$-disk $D^2$ ($13$ vertices, $21$ triangles) contains all $6$ edges of $K_4$, contains none of the $4$ triangles of $K_4$, and every vertex $v \in \{4, \dots, 12\}$ is adjacent to at most $2$ vertices of $\{0, 1, 2, 3\}$.

### Step 2: Subdivided Prism $3$-Ball $\Delta_0 = D^2 \times [0, 1]$
Take bottom vertices $0, \dots, 12$, top vertices $v' = v + 13 \in \{13, \dots, 25\}$, and $6$ midpoint vertices $m_{pq} \in \{26, \dots, 31\}$ placed inside the six vertical squares $\{p, q, p', q'\}$ over the $K_4$ edges $\{p, q\} \in \binom{\{0,1,2,3\}}{2}$:
- Each of the $9$ prisms over a triangle $(p, q, r)$ containing a $K_4$-edge $(p, q)$ is coned from $r'$ into $5$ tetrahedra: $(r', p, q, r)$, $(r', p, q, m_{pq})$, $(r', q, q', m_{pq})$, $(r', q', p', m_{pq})$, $(r', p', p, m_{pq})$.
- Each of the $12$ remaining prisms over $(x < y < z)$ uses the standard $3$-tetrahedron staircase $(x, y, z, z')$, $(x, y, y', z')$, $(x, x', y', z')$, matching the diagonal $(p, r')$ on every shared vertical square.

This yields $9 \cdot 5 + 12 \cdot 3 = 81$ tetrahedra with $f$-vector $(1, 32, 139, 189, 81)$ and $\chi = 1$.

### Step 3: Verification of All Four Properties
1. **$\Delta_0$ is pure $3$-dimensional and normal:** Every facet has size $4$; every $3$-vertex ridge star is a clique; and spanning-tree certificates for $\emptyset$, all $32$ vertices, and all $139$ edges prove every face star in $\Delta_0$ is dual-connected.
2. **$(G_2)$ holds:** For $d = 4, k = 2$, $d - k = 2$, so $(G_2)$ holds.
3. **$\widehat{\Delta_0}$ is pure $3$-dimensional:** The $1$-skeleton of $\Delta_0$ has **no $5$-clique** and **every triangle extends to a $4$-clique**, so all $83$ maximal cliques have size $4$ (the $81$ facets of $\Delta_0$ plus $\{0, 1, 2, 3\}$ and $\{13, 14, 15, 16\}$).
4. **$\widehat{\Delta_0}$ is NOT normal:** Every vertex $v \notin \{0, 1, 2, 3\}$ has at most $2$ neighbors in $\{0, 1, 2, 3\}$, so no other $4$-clique can share a $3$-vertex ridge with $\{0, 1, 2, 3\}$. Thus $\{0, 1, 2, 3\}$ (and symmetrically $\{13, 14, 15, 16\}$) is an isolated vertex in $G(\widehat{\Delta_0})$, giving $3$ connected components (`[81, 1, 1]`).

---

## 2. Extension to Every $k \ge 2$ via Cone Lifting

For any $k \ge 2$, let $d = k + 2$ and define the $(k - 2)$-fold cone $\Delta_k := \Delta_0 * \langle c_1, \dots, c_{k-2} \rangle$. Since $(F \cup \{c\}) \cap (G \cup \{c\}) = (F \cap G) \cup \{c\}$, coning preserves purity, normality, and dual-graph isomorphism for both $\Delta_k$ and $\widehat{\Delta_k} = \widehat{\Delta_0} * \langle c_1, \dots, c_{k-2} \rangle$. Thus $\Delta_k$ is pure normal of dimension $k + 1$, satisfies $(G_k)$ ($d - k = 2$), and has pure $(k + 1)$-dimensional flag completion $\widehat{\Delta_k}$ with $3$ dual-graph components (`[81, 1, 1]`), refuting Question 9.1 for every $k \ge 2$. $\blacksquare$
