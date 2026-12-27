# FGM formula in Table 3 — omitted multiplicative factor (independent local correction)

Source: *Investigating meteorological/groundwater droughts by copula to study anthropogenic impacts*, Scientific Reports 12:8285 (2022), [DOI 10.1038/s41598-022-11768-7](https://doi.org/10.1038/s41598-022-11768-7), [publisher PDF p.13, Table 3](https://www.nature.com/articles/s41598-022-11768-7.pdf#page=13), [PMC Table 3](https://pmc.ncbi.nlm.nih.gov/articles/PMC9117685/#Tab3). The FGM row expresses 1+θ(1−u)(1−v), for the parameter interval [−1,1], omitting the multiplicative uv. Two primary formats agree on that formula. Targeted search by DOI/title + correction/erratum found no official correction as checked on 2026-12-27.

At θ=0, u=v=0, the printed expression equals 1, whereas a bivariate copula must be grounded, so C(0,0)=0. The standard corrected expression is C(u,v)=uv(1+θ(1−u)(1−v)). The companion proves the counterexample and verifies all boundary conditions and rectangle nonnegativity for |θ|≤1. The rectangle increment factors as (y−x)(v−u)(1+θ(1−x−y)(1−u−v)) on the unit square, and every factor is nonnegative. Thus the proposed repair satisfies these copula conditions. The standard FGM family is already formalized in [public Lean work](https://corrram.github.io/copula/handbook/families/); no main novelty is claimed.

The error is limited to the printed table formula. No inference is made about the authors' software, empirical computations, or conclusions. The note is not official author-issued corrigendum. 独立勘误，仅记录表格公式的缺因子问题、明确反例及修正的数学有效性，不评价论文实证结果；不计入主证明。


[Lean companion](FGMTable3Correction.lean).
