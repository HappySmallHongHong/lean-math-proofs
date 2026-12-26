# Abdellaoui et al. (2024): reversed concave-case comparison premises

**Source.** Mohamed Amin Abdellaoui, Houda Mebarki, Zoubir Dahmani and Mehmet Zeki Sarikaya, *New results on symmetrized convex sequences*, Mathematical Inequalities & Applications 27(1) (2024), 173–184, [DOI 10.7153/mia-2024-27-13](https://doi.org/10.7153/mia-2024-27-13), [Theorems 7–8, Eq. (7)–(10), p.177](https://files.ele-math.com/articles/mia-27-13.pdf#page=5). The final publisher PDF was visually checked.

For an indexed sequence of length $N\ge1$, put $r(k)=N+1-k$, $\sigma=\lfloor(N+1)/2\rfloor$, and $q_k=(a_k+a_{r(k)})/2$. Write $X=\sum_k a_k p_k$, $Y=\sum_k a_k p_{r(k)}$, and $P=\sum_k p_k$. The source's class $E_-$ is precisely $q_1\le q_k\le q_\sigma$ for every $k$. The shared weight condition is $p_k+p_{r(k)}\ge0$.

## Theorem 7, concave case

Its printed Eq. (7) requires $X\le Y$, and the final sentence reverses only the Eq. (8) conclusion to $q_1P\le X$. For $N=2$, choose $a=(0,2)$, $p=(1,0)$. The paired averages equal 1, so $a\in E_-$, the paired weights equal 1, and $X=0,Y=2,P=1$. The printed premise holds, but the reversed conclusion would say $1\le0$.

**Sufficient corrected hypothesis:** in the concave case require $Y\le X$ (reverse Eq. (7) as well). Then $q_1P\le X$.

## Theorem 8, concave case

Its printed Eq. (9) requires $Y\le X$, and the reversed Eq. (10) conclusion is $X\le q_\sigma P$. For $N=2$, choose $a=(0,2)$, $p=(0,1)$. Again $q_k=1$, all paired weights equal 1, but $X=2,Y=0,P=1$. The printed premise holds, whereas the reversed conclusion requires $2\le1$.

**Sufficient corrected hypothesis:** in the concave case require $X\le Y$ (reverse Eq. (9) as well). Then $X\le q_\sigma P$.

## Proof of both corrections

Sum the paired-weight inequalities over $k$. Involution of the reversal index means the sum of the paired weights is $2P$, and expansion gives
$$
\sum_k q_k(p_k+p_{r(k)})=X+Y.
$$
Hence $2q_1P\le X+Y\le 2q_\sigma P$. With the corrected Theorem 7 premise $Y\le X$, we get $2q_1P\le 2X$. With the corrected Theorem 8 premise $X\le Y$, we get $2X\le2q_\sigma P$. This is also what results from applying the original convex-case inequalities to $-a$, including reversal of the premise. Neither counterexample contradicts the original convex-case assertions.

**Formal verification:** [AbdellaouiConcavityDirections.lean](AbdellaouiConcavityDirections.lean) defines the exact class and weights on zero-based finite sequences of length $n+1$, proves the two-variable-pair sum identity, both corrected unbounded-length implications, and both counterexamples with every hypothesis. The zero-based center $\lfloor n/2\rfloor$ equals the source center minus one. All six reported declarations strictly compile with only standard Lean dependencies. These are two local source corrections supported by one standalone companion; not counted in the main proof target.

**Status.** On 2026-12-26, source and Eq. (7)–(10) visually confirmed, and public title/DOI/corrigendum queries found no official correction. No authors or publisher were contacted. No mathematical-priority claim.
